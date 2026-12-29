import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
private def _x0 (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2 (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _xL (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def _xR (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _h0:=0xddc96278bb71e4d38b104e583912e0a31648838f892a5d2ee2c1dd960d8cb00
private def _h1:=0x8ca09e2330b22fc47a2e693ccf616061dcf156a5c25e33c91969f3704bd6665928
private def _h2:=0x1e472c88279e495bcfb424596412ec139646278f07225aea82c539171ad8b092a588e0
private def _h3:=0x456bcf03c2278e472c10359fb107292a5c8272c925a1e0e44b50cc58f082e5a6176b5cb60
private def _h4:=0x559cb0a36587e5dc587f04e583912dd19161e10b069c5d4952f360e1d0700
private def _h5:=0x533cb11cbb8b3a2381b32e413960e44b6520589382c281170518b05c2588e0
private def _h6:=0x45ddcf024ae7ea322c904f9e391cb6a25c79176e3c81287e2c092b9f2eecb42ed07848
private def _h7:=0x333e5a12dd3f1fe169148b830ee78ab52dd141605b68f1e105c3d42dcb716533cb44b25828
private def _h8:=0x1e342c28d961774b1fe09cb07225ba322c24a960d38ba92a5c2ee2cb60e0d8cb00
private def _h9:=0x4bb8b44ce5b4f52c8e1960e44b0d6ec1770b29ea5a2202c24a978d24b00
private def _ha:=0x13cc93c10399f2850b1c63acb013d47679e31c79d50e79cb013d2a939e2ddbcf620727a85153c3d0
private def _hb:=0x22852782f82c17819f44a4b437ec7a18fd3c143b1f0cc7cf237ec7a18fb3c100c9ec5e04f43db278a8
private def _hc:=0x1c552c60396faa8bc3284799bd2c08ec9e2d0783aee7919423d5659605bb4fc217e7868
private def _hd:=0x27c7e784e32c47a3c2d0db96c6928f09945910a03c89c16c705cf234947a96b2c0b769e07c4bbf6e5868
private def _he:=0x19ed2d75516180cb82b4c7ae8d2c08ec9e04fd0f8448e7915a63d7cd9605bb4fdcae5868
private def _hf:=0xaab96baa8b0c065bec52c5bb1685ee4f023b278ac82e0ffe1e7b14b5aa0587f3825868
private def _hg:=0x111be3d177161e10bd464586e12c1c8974d38b0a365c4952eb60e1d0700
private def _hh:=0xa6819e04474f34285bcb013c90ab9e23b3cf18e3cea873ce5809e9549cf16ede7e73f73c3d0
private def _hi:=0x8a149ecb000f0301e7c44903d1f749e0d634f0513c7c62073ca2481e8a80cf089927e21673c0b0
private def _hj:=0x8a396e330b099e5b9952c3701684854f156a5829e2e091d1e6654b4e0c587e7da5828
private def _hk:=0x2f7347ab11c3d092a9e462acf0fdee68f07ff87812203c9f3b1e9f6bcf44f967c45a53c1b0
private def _hl:=0xccf97b704b232d07ea282ca8d972ad4b82db478f082d1ea16533cb44b25828
private def _hm:=0x8ee332605c03134c8d27a65b53c3f1dc664c5c681e04242933a0f27a24c264d6d041f358f4f0fa38
private def _hn:=0x28a59feb814a2f4c72829e8e04cf0fd0b48f3a5cc783c12d39411e7810b4a8a0e993c12ed28b9e88a59d390cde78a4493c350
private def _ho:=0x8977fa62ba0f19e44f6cf57e867a80873c598f34c4cf16d687a4ca33c528b9f65dcb511c596f373c350
private def _hp:=0x2977e7810783c8788e2c7f4f62d17e81e88084f11d0d310f05fa07a13283c14a29f4974b8379a78e8
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _q0:=(_p (_s (_n (-1)) (_a (_s (_a (_s (_s (_a (_s (_s (_s (_a (_m 3002 _v1) (_m 1925 _v2)) (_m 751 _v5)) (_m 847 _v3)) (_m 2088 _v7)) (_m 6000 _v8)) (_m 956 _v9)) (_m 5999 _v6)) (_m 1174 _v0)) (_m 9700 _v10)) (_m 914 _v4))))
private abbrev _q1:=(_p (_s (_s _v2 _v5) (_m 2 _v11)))
private abbrev _q2:=(_p (_g (_s (_s _v2 _v5) (_m 2 _v11))))
private abbrev _q3:=(_p (_s (_s (_a (_s (_s (_m 2 _v1) _v3) (_m 4 _v6)) (_m 3 _v8)) _v9) (_m 3 _v10)))
private abbrev _q4:=(_al (_p (_g _v10)) (_p (_g _v6)))
private abbrev _q5:=(_p (_s (_s (_n 1) _v8) _v6))
private abbrev _q6:=(_p (_s (_a (_a (_s _v1 _v2) _v3) _v5) (_m 4 _v13)))
private abbrev _q7:=(_p (_a (_s (_s (_n 1) (_a (_s _v1 _v2) _v3)) _v5) (_m 4 _v13)))
private abbrev _q8:=(_p (_s (_a _v1 _v8) (_m 2 _v10)))
private abbrev _q9:=(_p (_s (_a _v2 _v8) (_m 3 _v10)))
private abbrev _q10:=(_p (_a (_s (_s (_n 1) (_a (_s _v1 _v2) _v3)) _v5) (_m 2 _v12)))
private abbrev _q11:=(_p (_s (_a (_a _v4 (_m 2 (_a (_s _v1 _v2) _v3))) (_m 2 _v5)) (_m 4 _v12)))
private abbrev _q12:=(_p (_s (_a (_s (_s (_m 2 _v1) _v3) (_m 4 _v6)) (_m 3 _v8)) _v9))
private abbrev _q13:=(_p (_a (_s (_n 1) (_a (_s _v1 _v2) _v3)) (_m 2 _v14)))
private abbrev _q14:=(_al (_p (_g _v10)) (_al (_p (_s (_a _v1 _v8) (_n 3))) (_p (_s _v10 (_n 2)))))
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
set_option maxHeartbeats 9000000
set_option maxRecDepth 9000
variable {i b v k r e w g a z u n D c y : ℤ}
theorem uBDd (ft:Frame 5 0 i b v k r e w g a z u n D)
 (tw:(e+u)%4 <= 1) (yl: -2*((e+u)%2) <= y)
 (ny:u=0 -> 0<n -> 0<g -> n-n%2 <= D /\ D-8 <= y /\ (g-2*e <= y \/ 2*D-g+2*e <= y))
 (no:0<g -> i<=e) (ca:4*c<=a) (cn:0<=c) (ck:2*c+c%2<=k+i) (cw:3*c<=2*k-w+3*i-b-4*v)
 (cr:3*c<=r+i) (cv:c=0\/v=0)
 (mid:Middle69 i v k r e w g a)
 (strong:0<g -> r+i<2*g+3*c -> w+r<a+2*g -> u=0 /\ 0<n /\
   (a+2*g-w-r<=n \/ 2*g+3*c-r-i<=2*n)) :
  9700*c <= 3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D+914*y:=by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 .have h0 : 0 <= i := by clear * - ii;omega
  have h1 : 0 <= i-b := by clear * - bi;omega
  have h2 : 0 <= b := by clear * - bn;omega
  have h3 : 0 <= v := by clear * - vn;omega
  have h4 : 0 <= 1-i-v := by clear * - iv;omega
  have h5 : 0 <= e := by clear * - en;omega
  have h6 : 0 <= 1-e := by clear * - eu;omega
  have h11 : 0 <= r-e := by clear * - er rn en eu;omega
  have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
  have h17 : 0 <= D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h18 : 0 <= (k-r+w)-2*((k-r+w)/2) /\ 0 <= 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
  have h19 : 0 <= D+1 := by clear * - lo;omega
  have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h23 : 0 <= k+i-2*c := by clear * - ck;omega
  have h24 : 0 <= -c \/ 0 <= k+i-3 \/ 0 <= c-2 := by clear * - ck;omega
  have h25 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h26 : 0 <= r+i-3*c := by clear * - cr;omega
  have h27 : 0 <= -c \/ 0 <= -v := by clear * - cv;omega
  have h28 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h29 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h30 : 0 <= y+2 := by clear * - yl;omega
  have h31 : 0 <= g /\ 0 <= -(g) := by clear * - g0;omega
  have h32 : 0 <= r+i-w := by clear * - wi;omega
  have h33 : 0 <= w \/ 0 <= w+k := by clear * - zero;omega
  have h34 : 0 <= -v \/ 0 <= r-2 /\ 0 <= -w := by clear * - z3 vn iv ii;omega
  have h35 : 0 <= -v \/ 0 <= w \/ 0 <= k+w-1 := by clear * - z3 vn iv ii;omega
  have h36 : 0 <= D+(k-r+w) \/ 0 <= D-(k-r+w) := by clear * - zl;omega
  by_contra! bad70
  have bad : 0 <= -1-(3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D-9700*c+914*y) := by clear * - bad70;omega
  exact _goL 21 6 [D,k,r,w,y,e,v,g,i,b,c,((r-e)/2),((k-r+w+e)/2),((k-r+w+e)/4),((k-r+w)/2)] [_q0,(_p _v8),(_p (_s _v8 _v9)),(_p (_s _v2 _v5)),_q1,_q2,(_p (_s (_a _v0 (_a (_s _v1 _v2) _v3)) (_m 2 _v14))),(_p (_s (_a (_s _v1 _v2) _v3) (_m 2 _v14))),_q13,(_p (_a _v0 (_n 1))),(_p _v9),_q6,_q7,_q8,_q14,_q3,_q9,_q4,_q10,_q11,(_p _v6),(_p (_a _v4 (_n 2))),(_p (_g _v7)),(_p (_s (_a _v2 _v8) _v3)),(_al (_p _v3) (_p (_a _v3 _v1))),(_al (_p (_g _v6)) (_bo (_p (_s _v2 (_n 2))) (_p (_g _v3)))),(_al (_p (_g _v6)) (_al (_p _v3) (_p (_s (_a _v1 _v3) (_n 1))))),(_al (_p (_a _v0 (_a (_s _v1 _v2) _v3))) (_p (_s _v0 (_a (_s _v1 _v2) _v3)))),_q5,(_p _v5),(_p (_s (_n 1) _v5))] (_C 2 1 (_J 25 (_J 24 (_C 13 (-1) (_W 0x124573c0c8165898b02365a7622c4c116609cb07225d3bb2ceab962454b492a588e0) (_C 12 (-1) (_W 0x10848de605f) (_C 14 (-1) (_W 0x478ecf1c8e59741c5091704578f0c5c598272d1c896c60cb221567b4952c78e9748dcb20) (_J 14 (_E (_a _v1 _v8) 0 (_W 0x1bb92c49596391cb13e4acb104e59683912daee1605130f64405b4952d509166198b00) (_W _h0)) (_J 14 (_W _h1) (_W 0x4407e309477)))))) (_C 13 (-1) (_W 0x5202405f067) (_J 14 (_C 12 (-1) (_W 0x10848de605f) (_E (_a _v1 _v8) 0 (_J 27 (_W 0x1bb92c723975254b7256588272cb41c896d770b028987b2202f509166198b00) (_W 0x94696391cba92a5c8272cb41c896d770b028987b2202f509166198b00)) (_W (_x0 _h0 226 0x1)))) (_J 14 (_W _h1) (_W 0x4407e309477))))) (_Z 25 31)) (_C 11 0 (_W 0x420018e5) (_J 24 (_J 27 (_J 17 (_W 0x2bba586492d1b11606ccb904e583912d8b6d1e5408b828c582e12e17716af24b00) (_C 10 0 (_W 0x22db4785dd2c32496c6ccb904e583912d9b1165408b828c582e12e17716a198b00) (_J 14 (_Z 14 33) (_J 14 (_C 3 1 (_W 0x7f24b6bba5a92b2e08279e1c8cb65dba7818353ce5a160648b15dddcb1d23808) (_E (_s (_s (_a (_s (_m 2 _v1) _v3) (_m 3 _v8)) _v9) (_m 4 _v6)) 3 (_C 11 1 (_C 13 0 (_W 0x14808302b95149842) (_C 12 1 (_W 0x108492e605f) (_W 0x12ad73d5bf97078e0fc30ee7818773d55a964ab20f027047812603eee0979148b02bc5828))) (_W 0x12d1d3c0dfb1f7704bc30ee78ab52d8f4c1e4978cf1ea65cdc12e0b471e4518b02fda7828)) (_C 10 1 (_C 14 0 (_W 0xf84960978cf0860588662d977161fc13960e44b6d545aadc2dba0e1254b0f08587e0) (_W 0x26ce58cae2c28116868cb2438587f04e583912d9b1162198ba28c582e12d0d996744760)) (_C 12 (-1) (_W 0x111073d267971650b292a5c8272c1c896a20cb0d54583962c218165d14b4e8389e0) (_E (_a _v1 _v8) 4 (_C 11 2 (_C 12 0 (_W 0x18512c13996a1f4b0ff107092a5c8272c1c89690a0b0f725892b2c1dd964f50b0fc4e4b80) (_W _h2)) (_W _h3)) (_C 10 2 (_W _h4) (_W _h5))))))) (_C 12 (-1) (_W 0x18512e09c965254b904e583912d2141621f8b0fe2583bb2c267960f50b17dd0700) (_E (_a _v1 _v8) 4 (_C 11 2 (_C 12 0 (_W 0x18512c139961fe20e1254b904e583912d214161ee4b1256583bb2c43e960f50b0fc4e4b80) (_W (_x0 _h2 54 0x5844df5f006050cf9817221218ceb489f4262bb5e3a27))) (_W (_x0 _h3 47 0x4e4779bcb7c5b9f9d926211da6e82f9f56393b5ec627))) (_C 10 2 (_W (_x0 _h4 193 0x2a9bc4e111a63)) (_W (_x0 _h5 219 0xa73590d))))))))) (_J 17 (_W _h6) (_C 10 0 (_W (_x0 _h6 138 0x465900029001ac5d7d955a21c4ede6fb489)) (_C 13 (-1) (_W 0x23c2678991da4a9710d4b304e583912d8bb71ec4cf8f0f085a4952f1dd961d0700) (_C 12 (-1) (_W 0x10848fe605f) (_C 3 0 (_W 0x2bb858e472d38e965a0cb492a5c8272d1c89645db8f0d065a92b2c4738e2c9dd96100cb00) (_C 14 (-1) (_W 0x45094f099e58e472e509169254b904e5a3912c8a831e6647224147ca122e990961d0700) (_C 13 0 (_J 14 (_Z 14 33) (_J 14 (_C 10 1 (_W 0x4978cf1776594352c474952e413960e44b62edc7a133e3c97716279dd961d0700) (_C 11 2 (_W 0x23a658c5d2cd02979b1cb48505c104f3c39196c43f4f0219a787772cbd4979408b1d23c08) (_W _h7))) (_C 11 2 (_W 0x23a659a052f3639690a0b8209e787232d887e9e04334f0eee58c5d2c3d4979408b1d23c08) (_W (_x0 _h7 272 0x3))))) (_W 0x296ee7d99f2c8b6d1eb704b830ee78ab52dd141605b68f1e105b12dd3c1ea17533cb44b25828))))))))) (_E (_a _v1 _v8) 0 (_W 0x165943c17779e092bcfc28ca79413f3c0e479f4bb74f2a2847a10fd3c12579f05ddcf4866e78c8) (_J 27 (_C 10 0 (_W 0x22db4795dd2c324968d88b03665c8272c1c8975408b828c582e12e17716af24b00) (_C 13 (-1) (_W 0x6eecb09505d3622c24a96838c13960e44b9256585022d177164518b11ca74b00) (_J 14 (_Z 14 34) (_J 14 (_C 10 1 (_J 17 (_Z 17 34) (_C 11 1 (_C 3 1 (_W 0xbf2164648ba5dc5a4952e413960e44b62edc78c1a2cb91962f9dd961d0700) (_E (_a _v1 _v8) 3 (_C 14 0 (_W 0x3fe6594aa2c748e0978cfa6c6587f04e583912d8bb71e84eccf892a587f92d3a0e8eecb20) (_C 13 0 (_W 0x14808ae10e403f) (_C 12 1 (_W 0x108496e605f) (_W 0x255ae7ab9b2f5d11e1c3f09549e061dcf556a5913903c0c9a1e32b8b82f458dc12e25328)))) (_W 0x1bb92d0ca09f4bb8bc69c588272c1c896c5db8f086a5e4952f1dd961d0700))) (_W 0x3e12581bf63f24a97a09cb07225ba322c9a716146cb892a5c7842cb60e1fe4b00))) (_C 12 (-1) (_W 0x109490e605f) (_C 11 2 (_C 0 (-1) (_C 12 0 (_W 0x210009287e030420ae5) (_E (_a _v1 _v8) 4 (_W (_x0 _h2 231 0x1e87be9e0811)) (_W 0x2a365a154f3c8d479f7658b34645d8272c1c897048b0f069c5d4952dd53969b0720))) (_W 0x14282c08f39e47eacfb7c45987e2c360f209cb07225c10e53c1dd964f50b0fe3ccb80)) (_E (_a _v1 _v8) 4 (_W (_x0 _h3 250 0xbbe0005df)) (_C 10 2 (_J 17 (_Z 17 36) (_W _h8)) (_J 17 (_Z 17 40) (_W (_x0 _h5 221 0x1)))))))) (_C 12 (-1) (_W 0x108490e605f) (_C 11 2 (_C 0 (-1) (_C 12 0 (_W 0x2100088e030421288e5) (_E (_a _v1 _v8) 4 (_W 0x88279e391cb11e848b2c825d8272c8c4f1e0e44b5d5058a722c12b79edad8b092a588e0) (_W 0x2a365a154f3f6cb1668c8bb04e583912e09161e0d38b0351e7c4952dd53969b0720))) (_W 0x14282c08f39faf88b30fc586c1e413960e44b821ca783bb2c0fd59e0f50b0fe3ccb80)) (_E (_a _v1 _v8) 4 (_W 0x47844f02b5e78e472f620e5254b904e5924b43c1c896a198b1e1058206b3dda6176b5cb60) (_C 10 2 (_J 17 (_Z 14 17) (_W (_x0 _h8 193 0x1))) (_J 17 (_Z 17 39) (_W _h5)))))))))) (_C 10 0 (_J 26 (_W 0x125e33c784161774b028c5b34e2c0bb71ee09cb072258be28c5c2ee2c9dd9612a8b00) (_J 26 (_W (_x0 _h6 101 0x8c6a001055d1b61041f199e8de2d92ddff46e6668a37)) (_W 0x22db4795dd2c24a968d88b23665b8272c1c8975408b828c584952e17716af24b00))) (_J 14 (_Z 14 34) (_J 14 (_C 10 1 (_J 17 (_Z 17 34) (_W 0x119413e177168d38b904e583912d8bb71e10d4b3e105c1462f1dd961d0700)) (_C 12 (-1) (_J 17 (_Z 17 35) (_W 0x15dd2c267961faf8f209cb07225a2ee2c0bb71e10d4b5e105b4352f1dd961d0700)) (_C 11 2 (_W 0x123cf3c0a059e0fd5cf843967910fd3c495970413cf0440595022d10e59e1ddcb2f52587e23ce7c08) (_J 17 (_Z 17 35) (_W 0x333e5825bb3e8b6d1eb704b830ee781462ccb71668a0b02db478f082e1ea17533cb44b25828))))) (_C 12 (-1) (_J 17 (_Z 14 17) (_W 0x15dd2c3f5f1e413960e44b45dc58176e3c21a96533cb1e105b4352f1dd961d0700)) (_C 11 2 (_W 0x123cf3c0a059f0872cf221fa7892b2e08279e0880b2a045a21cb3c3bb960fd5cf0f52587e23ce7c08) (_J 17 (_Z 14 17) (_W 0x333e5825bb3e0b6d1eb704b830ee781462ccb71668a0b02db478f082e1ea17533cb44b25828)))))))))))) 31 ⟨bad,h0,h1,h11,h12.1,h12.2,h17,h18.1,h18.2,h19,h2,h20.1,h20.2,h23,h24,h25,h26,h27,h28.2,h29,h3,h30,h31.2,h32,h33,h34,h35,h36,h4,h5,h6⟩ (by decide +kernel)
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 .have large:=mid.large
  have ne : 2*g+3*c<=r+i \/ a+2*g<=w+r \/ (u=0 /\ D-8<=y /\ (a+2*g-w-r<=D+1 \/ 2*g+3*c-r-i<=2*D+2)):=by
   by_cases h:2*g+3*c<=r+i
   .exact .inl h
   right
   by_cases p:a+2*g<=w+r
   .exact .inl p
   right
   have gp:0<g:=by omega
   obtain ⟨un,np,cv⟩:=strong gp (by omega) (by omega)
   have lo1:=ny un np gp
   clear * - lo1 un cv
   omega
  have h0 : 0 <= i := by clear * - ii;omega
  have h1 : 0 <= i-b := by clear * - bi;omega
  have h2 : 0 <= b := by clear * - bn;omega
  have h3 : 0 <= v := by clear * - vn;omega
  have h4 : 0 <= 1-i-v := by clear * - iv;omega
  have h6 : 0 <= 1-e := by clear * - eu;omega
  have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 <= a := by clear * - an;omega
  have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 <= g-32*(g/32) /\ 0 <= -(g-32*(g/32)) := by clear * - gd;omega
  have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
  have h19 : 0 <= D+1 := by clear * - lo;omega
  have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h22 : 0 <= a-4*c := by clear * - ca;omega
  have h23 : 0 <= k+i-2*c := by clear * - ck;omega
  have h25 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h26 : 0 <= r+i-3*c := by clear * - cr;omega
  have h27 : 0 <= -c \/ 0 <= -v := by clear * - cv;omega
  have h28 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h29 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h30 : 0 <= y+2 := by clear * - yl;omega
  have h31 : 0 <= g-32 := by clear * - gd ge;omega
  have h32 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
  have h34 : 0 <= r+i-2*g-3*c \/ 0 <= w+r-a-2*g \/ 0 <= (k-r+w) /\ 0 <= -(k-r+w) := by clear * - ne ord zz;omega
  have h35 : 0 <= r+i-2*g-3*c \/ 0 <= w+r-a-2*g \/ 0 <= D+1-a-2*g+w+r \/ 0 <= 2*D+2-2*g+r+i-3*c := by clear * - ne;omega
  have h36 : 0 <= r+i-2*g-3*c \/ 0 <= w+r-a-2*g \/ 0 <= y-D+8 := by clear * - ne;omega
  have h38 : 0 <= r-g := by clear * - gr;omega
  have h39 : 0 <= r+i-w \/ 0 <= r+2*g+2*i-2*w-e \/ 0 <= 8*r+8*g+10*i+4-10*w-4*e := by clear * - large;omega
  have h40 : 0 <= w+r-2*g \/ 0 <= r+i-2*g := by clear * - far;omega
  by_contra! bad70
  have bad : 0 <= -1-(3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D-9700*c+914*y) := by clear * - bad70;omega
  exact _goL 23 6 [D,k,r,w,y,e,v,g,i,b,c,((r-e)/2),((k-r+w+e)/2),((k-r+w+e)/4),(0:ℤ),(g/32),a] [_q0,(_p _v8),(_p (_s _v8 _v9)),(_p _v16),_q1,_q2,(_p (_s _v7 (_m 32 _v15))),(_p (_g (_s _v7 (_m 32 _v15)))),(_p (_a _v0 (_n 1))),(_p _v9),_q6,_q7,(_p (_s _v16 (_m 4 _v10))),_q8,_q3,_q9,_q4,_q10,_q11,(_p _v6),(_p (_a _v4 (_n 2))),(_p (_s _v7 (_n 32))),(_al (_p (_g _v6)) (_p (_s _v5 (_n 1)))),(_al (_p (_s (_s (_a _v2 _v8) (_m 2 _v7)) (_m 3 _v10))) (_al (_p (_s (_s (_a _v3 _v2) _v16) (_m 2 _v7))) (_bo (_p (_a (_s _v1 _v2) _v3)) (_p (_g (_a (_s _v1 _v2) _v3)))))),(_al (_p (_s (_s (_a _v2 _v8) (_m 2 _v7)) (_m 3 _v10))) (_al (_p (_s (_s (_a _v3 _v2) _v16) (_m 2 _v7))) (_al (_p (_a (_a (_s (_s (_a _v0 (_n 1)) _v16) (_m 2 _v7)) _v3) _v2)) (_p (_s (_a (_a (_s (_a (_m 2 _v0) (_n 2)) (_m 2 _v7)) _v2) _v8) (_m 3 _v10)))))),(_al (_p (_s (_s (_a _v2 _v8) (_m 2 _v7)) (_m 3 _v10))) (_al (_p (_s (_s (_a _v3 _v2) _v16) (_m 2 _v7))) (_p (_a (_s _v4 _v0) (_n 8))))),(_p (_s _v2 _v7)),(_al (_p (_s (_a _v2 _v8) _v3)) (_al (_p (_s (_s (_a (_a _v2 (_m 2 _v7)) (_m 2 _v8)) (_m 2 _v3)) _v5)) (_p (_s (_s (_a (_a (_a (_m 8 _v2) (_m 8 _v7)) (_m 10 _v8)) (_n 4)) (_m 10 _v3)) (_m 4 _v5))))),_q5,(_al (_p (_s (_a _v3 _v2) (_m 2 _v7))) (_p (_s (_a _v2 _v8) (_m 2 _v7)))),(_p (_s (_n 1) _v5)),_q12] (_C 11 15 (_W 0x848c80fe5) (_J 22 (_J 29 (_J 23 (_W 0x12ee2c099975940b0ac4586e12c1c8975208b05665bc61c24a97b84700) (_J 23 (_J 27 (_W _h9) (_J 27 (_W 0xd4296607cb5428584352d144c9e8723cf0f50bb9cf251327a11073c12579ed508b4353a78c8) (_C 5 0 (_W _ha) (_E (_a _v1 _v8) 33 (_W _hb) (_E (_a (_s _v1 _v2) _v3) 52 (_W _hc) (_C 12 26 (_W 0x210107f08f) (_C 4 (-2) (_C 13 13 (_W 0x1c80248f3045f) (_C 12 27 (_W 0x108494e6057) (_C 15 1 (_W _hd) (_W (_x2 _ha 234 0x240e7a6bba6a469cdde3824ff1 37 0x2000003))))) (_W 0x192613d081c9ed2508f578058425ac54781fa63c3fe8473ceb151e93cacf1780a7e82533c3f0)))))))) (_J 24 (_W 0x533cb1198592752d8dd51e146cb0f64581edd3c55a9768e0b87a858dc12c3f28) (_J 24 (_W _he) (_J 24 (_W (_x0 (_xR _he 4 201 0x57e00034b) 1 0xa051fe0b25ef7)) (_J 25 (_W 0x533cb1198592752d0a649e1b80b0a36587b22c0f6e9e2ad4bb4705c3d42c4728) (_J 25 (_W _hf) (_W 0x18cc2c1cd9604955a9630ecb05665854a2c39b9765a8b020787c5082c4728)))))))) (_C 10 11 (_W _hg) (_J 23 (_W (_x0 _hg 166 0x415c4400000600003)) (_J 23 (_J 27 (_W _h9) (_J 27 (_W 0x7588b12f059a142d944c9e7aecb0391e787a85dce7928993d08839e092bcfc224878c8) (_W _hh))) (_J 24 (_W 0xa67968bb8b3a23b9382c0d9960a40b1492583912ea81170518b092a587e0) (_J 24 (_W _hi) (_J 24 (_W (_xR _hi 14 0 0x7d0689fb997f)) (_J 25 (_W 0xa67968bb8b3a23a6ed2c1251606ccb052058a492c1c8975408b828c588e0) (_J 25 (_W _hj) (_W 0x6330b099e582752d55a9630ecb0a36587b22c4cf976a78b1e105c3d42c4728)))))))))) (_J 29 (_J 23 (_W 0x12ee2c099961588b8ca0596e12c1c8975208b05665bc61c24a979910b00) (_J 23 (_E (_a _v1 _v8) 33 (_W (_x0 _hb 208 0x81fff1509c2593b321c23)) (_J 16 (_W 0x9ea968bb8b2f4c596e12d510e8e44b62f02793f12cd10eac824a97bda8b00) (_J 27 (_W _h9) (_J 27 (_W 0x13812d36a169f54b06225a1ab03d08ec9edba8b2371e791ab03d4719605bb4fdea25868) (_E (_a (_s _v1 _v2) _v3) 52 (_W (_x0 _hc 238 0x1)) (_C 12 26 (_W 0x2100be408f) (_C 4 (-2) (_C 13 13 (_W 0x1c8024873045f) (_C 12 27 (_W 0x108493e6057) (_C 15 1 (_W (_x2 _hd 283 0xf 147 0x9700bd0330205f201)) (_W (_x2 _ha 234 0x240e7a6baa6a469cdde3824ff1 37 0x2000003))))) (_W 0x324c27a10393d24a11eaf00b084b58a8fc3f4c79e8473ceb151e93cacf1780a7e82533c3f0)))))))) (_J 24 (_W 0xa67962330b34505b1baa3c28d9647b74f156a5da382e1ea163704bcf645828) (_J 24 (_W _he) (_J 24 (_W (_x0 (_xR _he 4 201 0x57e00034b) 1 0xa051fe0b25ef7)) (_J 25 (_W 0x533cb119859a282d0a649e1b80b0a36591edd3c55a9768e0b87a8587ef645828) (_J 25 (_W _hf) (_W 0x6330b0736585582d55a9630ecb0566597372ecb516040f0f8a10587ea945828)))))))) (_C 10 11 (_W (_x0 (_xL _hg 4 149 0x600003) 8 0x379bb)) (_J 23 (_W 0x14cf2d1771668c8b8f08596e12c1c8974d38b0a365c4952eb60e2a9cb00) (_J 23 (_J 27 (_W _h9) (_J 27 (_W 0x7588b12f059a142d944c9e7aecb0391e787a85dce7928993d08839e092bcfc224878c8) (_W _hh))) (_J 24 (_W 0x14cf2d177164d88b7270581b32cd24960e44baa045c1462c24a978a40b00) (_J 24 (_W _hi) (_J 24 (_W (_xR _hi 14 0 0x7d0689fb997f)) (_J 25 (_W 0xa67968bb8b26c45a6ed2c1251606ccb3492583912ea81170518b0fca40b00) (_J 25 (_W _hj) (_W 0x6330b099e58a282d55a9630ecb0a365999f2ed4f163c20b87a8587ef645828)))))))))))) 32 ⟨bad,h0,h1,h10,h12.1,h12.2,h13.1,h13.2,h19,h2,h20.1,h20.2,h22,h23,h25,h26,h27,h28.2,h29,h3,h30,h31,h32,h34,h35,h36,h38,h39,h4,h40,h6,h9⟩ (by decide +kernel)
 .have near:=ny un np (by omega)
  have ch : a+2*g-w-r<=n \/ 2*g+3*c-r-i<=2*n:=by
   by_cases h:2*g+3*c<=r+i
   .right;omega
   by_cases p:a+2*g<=w+r
   .left;omega
   exact (strong (by omega) (by omega) (by omega)).2.2
  have h0 : 0 <= i := by clear * - ii;omega
  have h1 : 0 <= i-b := by clear * - bi;omega
  have h2 : 0 <= b := by clear * - bn;omega
  have h3 : 0 <= v := by clear * - vn;omega
  have h4 : 0 <= 1-i-v := by clear * - iv;omega
  have h5 : 0 <= e := by clear * - en;omega
  have h6 : 0 <= 1-e := by clear * - eu;omega
  have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h11 : 0 <= r-e := by clear * - er rn en eu;omega
  have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h23 : 0 <= k+i-2*c := by clear * - ck;omega
  have h24 : 0 <= -c \/ 0 <= k+i-3 \/ 0 <= c-2 := by clear * - ck;omega
  have h25 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h26 : 0 <= r+i-3*c := by clear * - cr;omega
  have h27 : 0 <= -c \/ 0 <= -v := by clear * - cv;omega
  have h30 : 0 <= y+2 := by clear * - yl;omega
  have h33 : 0 <= y-D+8 := by clear * - near;omega
  have h34 : 0 <= y-g+2*e \/ 0 <= y-2*D+g-2*e := by clear * - near;omega
  have h35 : 0 <= g-32 := by clear * - gd ge;omega
  have h36 : 0 <= -v \/ 0 <= e-1 := by clear * - ve vn iv ii;omega
  have h37 : 0 <= e-i := by clear * - no ge;omega
  have h42 : 0 <= k-r+w /\ 0 <= -(k-r+w) := by clear * - kn;omega
  have h44 : 0 <= -v \/ 0 <= r-2 := by clear * - vr vn iv ii;omega
  have h46 : 0 <= r+i-g+D := by clear * - lg;omega
  have h47 : 0 <= 2*r-3*w+3*i-4*v := by clear * - kn so bn;omega
  have h52 : 0 <= k+i-e := by clear * - kn so bn vn ki er eu en rn;omega
  have h53 : 0 <= 3*k-r+3*i-4*v-b := by clear * - kn so;omega
  have h54 : 0 <= k+i-3*v := by clear * - kn so bn vn ki er eu en rn vr ii iv ve;omega
  have h61 : 0 <= D+1-2*g+w+r-4*c \/ 0 <= 2*D+2-2*g+r+i-3*c := by clear * - ch ca near;omega
  have h62 : 0 <= D+1-2*g+w+r-4*c \/ 0 <= r+i-3*c-2 \/ 0 <= D-g := by clear * - ch ca near gd;omega
  have h63 : 0 <= D+1-2*g+w+r-4*c \/ 0 <= r+i-3*c-6 \/ 0 <= D-g+2 := by clear * - ch ca near gd;omega
  by_contra! bad70
  have bad : 0 <= -1-(3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D-9700*c+914*y) := by clear * - bad70;omega
  exact _goL 26 6 [D,k,r,w,y,e,v,g,i,b,c,((r-e)/2)] [_q0,(_p _v8),(_p (_s _v8 _v9)),(_p (_s _v2 _v5)),_q1,_q2,(_p _v9),_q8,_q14,_q3,_q9,_q4,(_p _v6),(_p (_a _v4 (_n 2))),(_p (_a (_s _v4 _v0) (_n 8))),(_al (_p (_a (_s _v4 _v7) (_m 2 _v5))) (_p (_s (_a (_s _v4 (_m 2 _v0)) _v7) (_m 2 _v5)))),(_p (_s _v7 (_n 32))),(_al (_p (_g _v6)) (_p (_s _v5 (_n 1)))),(_p (_s _v5 _v8)),_q5,(_p (_a (_s _v1 _v2) _v3)),(_p (_g (_a (_s _v1 _v2) _v3))),(_al (_p (_g _v6)) (_p (_s _v2 (_n 2)))),(_p (_a (_s (_a _v2 _v8) _v7) _v0)),(_p (_s (_a (_s (_m 2 _v2) (_m 3 _v3)) (_m 3 _v8)) (_m 4 _v6))),(_p _v5),(_p (_s (_a _v1 _v8) _v5)),(_p (_s (_s (_a (_s (_m 3 _v1) _v2) (_m 3 _v8)) (_m 4 _v6)) _v9)),(_p (_s (_a _v1 _v8) (_m 3 _v6))),(_p (_s (_n 1) _v5)),(_al (_p (_s (_a (_a (_s (_a _v0 (_n 1)) (_m 2 _v7)) _v3) _v2) (_m 4 _v10))) (_p (_s (_a (_a (_s (_a (_m 2 _v0) (_n 2)) (_m 2 _v7)) _v2) _v8) (_m 3 _v10)))),(_al (_p (_s (_a (_a (_s (_a _v0 (_n 1)) (_m 2 _v7)) _v3) _v2) (_m 4 _v10))) (_al (_p (_s (_s (_a _v2 _v8) (_m 3 _v10)) (_n 2))) (_p (_s _v0 _v7)))),(_al (_p (_s (_a (_a (_s (_a _v0 (_n 1)) (_m 2 _v7)) _v3) _v2) (_m 4 _v10))) (_al (_p (_s (_s (_a _v2 _v8) (_m 3 _v10)) (_n 6))) (_p (_a (_s _v0 _v7) (_n 2))))),_q12] (_J 30 (_W 0x3f2047884023c892a9e8d764f0fe0bf4f255487876043c59ce1ebb15cf4ad427c81173c470) (_J 15 (_E (_a _v1 _v8) 0 (_W 0x2f614787e86827a24af3d0a329f0723cf83d0e782edd3c91bb1e043f4f5aaa5ac8) (_J 32 (_W _hk) (_J 32 (_W 0x296e8791b833c3c719e05c60f07b25e8e22c11216cab5cfa612c7a7a02e850) (_J 22 (_E (_s (_a _v1 _v8) (_m 2 _v10)) 0 (_J 31 (_W (_x0 _hk 268 0x3)) (_J 31 (_W 0x12b057019a846) (_C 10 0 (_W 0x2100117) (_J 8 (_Z 8 36) (_J 8 (_C 10 1 (_W 0x1090d7047) (_C 11 2 (_W 0x1e91c317175254b350e5e87e2cb60f0e44b90cc583bb2c9ea165d0780) (_W _hl))) (_C 11 2 (_W 0x1e91ea4a966a1cbd0fc596c1e1c8972198b07765862e2c1ea165d0780) (_W (_x0 _hl 226 0x3)))))))) (_W 0x4b468f8dc05819683f23261e27b0bb56a5cf01f267962cccb0c5c5828)) (_C 11 0 (_W 0x434c10e5) (_C 10 0 (_W 0x5f1bcf0aae67a16ed3d3d21628a0b0fd480b823b27d15ab3d17f964aae4f454047868) (_J 31 (_W (_x0 _hk 268 0x3)) (_J 31 (_W 0x533cb8dda5824a2c50916238d9960d88b67225d5022d0a3170a40b00) (_J 8 (_Z 8 36) (_J 8 (_J 11 (_Z 11 36) (_E (_s (_a _v1 _v8) (_m 2 _v10)) 0 (_C 10 1 (_W 0x1080e7047) (_C 11 2 (_W 0xf48e18b8bc92a59a872c476c1e1c896e1f8b10cc583bb2c9ea165d0780) (_W (_x0 _hl 119 0x667d290d86abb56b5d873e6605fae0384e81)))) (_W 0x7280ba92a59a122c3f34e2e9c896c5db8f086a592672e9dd961d0700))) (_C 11 2 (_W 0x88f39f5254b2260c788ed83887e2d9c89704394f0776581fab3c1ea1663ccb80) (_J 11 (_Z 8 11) (_W (_x0 _hl 119 0xcd608586abb56b5d873e6605fae0384e81)))))))))))))) (_J 31 (_W _hm) (_J 31 (_E (_s (_a _v1 _v8) (_m 2 _v10)) 0 (_W 0x12a057019a846) (_J 17 (_J 32 (_W (_x0 _hm 290 0x1)) (_J 32 (_W 0x684cb2232c7a4cf2cd141712c724ea58a282cd5a9768e0b47a85d28) (_W 0x25a3479eb92cbe8973278b299e599ec2da3261e6ad4b19ecccb02bc5828))) (_J 22 (_W 0x11e3b3c1b81684658fa2bc5932783c11c96f278b356a5d6ecf3a5928) (_J 32 (_W (_x0 _hm 290 0x1)) (_J 32 (_W 0x2413879465b3c8b8c1e0f64bd1c4582242c993d9e4ab5cfa612c7a7a02e850) (_C 11 0 (_W 0x434c10e5) (_J 11 (_W 0x555ccf475427ba282c3f5202d1fe11e44764f6f8de7915ab3d17f964aae4f454047868) (_W 0x667cb05a347913893cbe89623cf616c45b8f356a5b464c3f267966cccb0c5c5828)))))))) (_W 0x48b3cf4d545ac9e2cae8e8a94b956a5c18d63c649166d8702bc5d28))))) 34 ⟨bad,h0,h1,h11,h12.1,h12.2,h2,h23,h24,h25,h26,h27,h3,h30,h33,h34,h35,h36,h37,h4,h42.1,h42.2,h44,h46,h47,h5,h52,h53,h54,h6,h61,h62,h63,h9⟩ (by decide +kernel)
 .have h0 : 0 <= i := by clear * - ii;omega
  have h1 : 0 <= i-b := by clear * - bi;omega
  have h2 : 0 <= b := by clear * - bn;omega
  have h3 : 0 <= v := by clear * - vn;omega
  have h4 : 0 <= 1-i-v := by clear * - iv;omega
  have h5 : 0 <= e := by clear * - en;omega
  have h6 : 0 <= 1-e := by clear * - eu;omega
  have h9 : 0 <= 2*k-w-4*v+3*i-b := by clear * - so;omega
  have h10 : 0 <= a := by clear * - an;omega
  have h12 : 0 <= r-e-2*((r-e)/2) /\ 0 <= -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have h13 : 0 <= g-32*(g/32) /\ 0 <= -(g-32*(g/32)) := by clear * - gd;omega
  have h14 : 0 <= a-2*(a/2) /\ 0 <= 1+2*(a/2)-a := by clear * - an;omega
  have h16 : 0 <= (k-r+w)-k+r-w /\ 0 <= -((k-r+w)-k+r-w) := by clear * - ii;omega
  have h17 : 0 <= D+(k-r+w)-2*((k-r+w)/2) := by clear * - lo ord zd;omega
  have h18 : 0 <= (k-r+w)-2*((k-r+w)/2) /\ 0 <= 1-(k-r+w)+2*((k-r+w)/2) := by clear * - ii;omega
  have h19 : 0 <= D+1 := by clear * - lo;omega
  have h20 : 0 <= (k-r+w)+e-4*((k-r+w+e)/4) /\ 0 <= 1-(k-r+w)-e+4*((k-r+w+e)/4) := by clear * - tw ord zd;omega
  have h22 : 0 <= a-4*c := by clear * - ca;omega
  have h25 : 0 <= 2*k-w-4*v+3*i-b-3*c := by clear * - cw;omega
  have h27 : 0 <= -c \/ 0 <= -v := by clear * - cv;omega
  have h28 : 0 <= (k-r+w)+e-2*((k-r+w+e)/2) /\ 0 <= 1-(k-r+w)-e+2*((k-r+w+e)/2) := by clear * - ii;omega
  have h29 : 0 <= y+2*(k-r+w)+2*e-4*((k-r+w+e)/2) := by clear * - yl ord zd;omega
  have h30 : 0 <= y+2 := by clear * - yl;omega
  have h31 : 0 <= g-32 := by clear * - gd ge;omega
  have h33 : 0 <= e-i := by clear * - no ge;omega
  have h38 : 0 <= w-2*g-a+r /\ 0 <= -(w-2*g-a+r) := by clear * - wm;omega
  have h39 : 0 <= 2*r+i-4*v-w := by clear * - wv;omega
  have h40 : 0 <= 4*g+4*r-2*e+5*i+2-5*w := by clear * - wp;omega
  by_contra! bad70
  have bad : 0 <= -1-(3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*D-9700*c+914*y) := by clear * - bad70;omega
  exact _goL 26 7 [D,k,r,w,y,e,v,g,i,b,c,((r-e)/2),((k-r+w+e)/2),((k-r+w+e)/4),((k-r+w)/2),(g/32),a,(a/2)] [_q0,(_p _v8),(_p (_s _v8 _v9)),(_p _v16),_q1,_q2,(_p (_s _v7 (_m 32 _v15))),(_p (_g (_s _v7 (_m 32 _v15)))),(_p (_s _v16 (_m 2 _v17))),(_p (_s (_a (_n 1) (_m 2 _v17)) _v16)),(_p (_s (_a _v0 (_a (_s _v1 _v2) _v3)) (_m 2 _v14))),_q13,(_p (_a _v0 (_n 1))),(_p _v9),_q6,_q7,(_p (_s _v16 (_m 4 _v10))),_q3,_q4,(_p (_s (_a (_a (_s _v1 _v2) _v3) _v5) (_m 2 _v12))),_q10,_q11,(_p _v6),(_p (_a _v4 (_n 2))),(_p (_s _v7 (_n 32))),(_p (_s _v5 _v8)),(_p (_a (_s (_s _v3 (_m 2 _v7)) _v16) _v2)),(_p (_s (_s (_a (_m 2 _v2) _v8) (_m 4 _v6)) _v3)),_q5,(_p (_s (_a (_a (_s (_a (_m 4 _v7) (_m 4 _v2)) (_m 2 _v5)) (_m 5 _v8)) (_n 2)) (_m 5 _v3))),(_p _v5),(_p (_s (_n 1) _v5)),_q12] (_E (_a _v1 _v8) 20 (_W 0x19ed2c977171e10b2dc2583912c09f01f2b4cb02b25a7172c24a9623b1516784700) (_C 3 41 (_W 0x14f833c3d12eef3e3c279e5b87cf0723e7d5dbb3c28a11e887ecf092be788e4e18795da33c0d0) (_C 12 20 (_W 0x2bba5818d2c0d0179254b2206583912c150164bb8b4d06584952d163961254b15c908b00) (_C 13 10 (_W 0x3804e7847673ce03964950b83284799bd2cda0e04764f63aee7819423c18049e6b2cb02dda78ae217e7868) (_C 12 21 (_W 0x10848fe5077) (_E (_a _v1 _v8) 21 (_W 0x170013c392f9f0d818f061ae79cf82d19349edb704f02ad679e572cc47960c9a4f4505c781b833c5f88) (_C 4 (-1) (_E (_a (_s _v1 _v2) _v3) 43 (_W 0x1080a6844f0af) (_C 14 21 (_W 0x1080e705f) (_J 18 (_C 15 1 (_W _hn) (_W _ho)) (_C 10 0 (_C 15 1 (_W (_x0 _hn 136 0x40f280078d3e4ed90dbfba092f744d963fa13cb055f1711dabc5b606c5)) (_W 0xf19f9e2bc47160c5a8f3dc85a8f723d30329e218792b7e788f723d1cbd1e1ef44fae325c53693c230)) (_E (_a _v1 _v8) 23 (_W 0x120db3c23439e24acb13cbb8b476659c1a2c88069e0e44b078887c13ff3c60d168410cf492a589e0) (_C 3 44 (_W 0x113ff3c391962a1cb1256589e5dc5cc1a2c88069e0e44b82edc79c1a2ea4a961f9dd96323cb00) (_C 10 1 (_C 17 1 (_W 0x10b499e604f) (_C 15 1 (_C 12 22 (_W 0x13c273c209ffa654508f0508c781e1d3c67bac2e35516791cb43c267a176e3dc3f160495cf8413e7e48) (_W 0x3a62678114b3f5ce2539f45288f0fcfd80f2448e7a24163e1a621eb4b98f2482c7b29453e452c9f0866cf0bd658e8)) (_W (_x2 _ho 300 0x112eff449ff1381 36 0x187e4063f205)))) (_C 11 12 (_W 0x2440a86fa9034b4c4b6b457ed) (_C 12 22 (_W 0x11d553c8c079ee5e4b1dc6ea8f3d1a5811d93c09fa1e7aa8b4448e781baa3d7cd96048c0f2978588fcae5868) (_C 13 11 (_W 0xe4243f08f2847f) (_C 12 23 (_W 0x10849be5077) (_C 14 23 (_W 0x290913c0fc227827845f) (_C 0 (-1) (_E (_a _v1 _v8) 27 (_W 0x850880a83c3f8820282a1405154457) (_C 11 13 (_W 0x1adad3c291d1e6884b25d44d8f22eb07a67c93d18fd9f2b944f04cde7867c93d9d911e5440b8adac7add72c890) (_E (_a _v1 _v8) 28 (_W 0x985961b84b0fe5071de04768265a3912c30e171d88b08265a3a62c24a961f9b8169148b00) (_C 2 28 (_W 0xa5021e0ea84f03482797f98e5a2f5c3c0c029e0b44b023b27c752a3c97ae1ec5bb4f0ff480b225567968) (_C 3 48 (_W 0x118813c4e296dc8cb02ee6792e5dc5c9782cd64960e44b82edc799782eddc961f9dd9604eccf00) (_C 12 24 (_W 0x88cc9e20dcb030a58d21cdfc3b2d55a9604008f31985a15933c61d96a97cb1b8258ae9805828) (_C 13 12 (_W 0xe4248f08f2847f) (_C 12 25 (_W 0x1084a5e5077) (_E (_a (_s _v1 _v2) _v3) 51 (_W 0x42124f81f844f0af) (_C 14 25 (_W 0x10818705f) (_C 5 0 (_C 15 1 (_W (_x0 _hd 51 0x65200c1754a52d800800000975efda8d4210f95e4ed9cfacc84450593f849c11)) (_W _hp)) (_C 12 26 (_W 0x1080044f0f704f057) (_C 13 13 (_W 0xe424bf08f2847f) (_C 12 27 (_W 0x1084abe5077) (_C 15 1 (_W (_x2 _hd 121 0xa400000cb60020000025c02f40cc08d7c806000001 52 0x1)) (_W (_x0 _hp 237 0xafb4fc853576e03))))))))))))))))) (_W 0x292a5cc91c130de30a59811d28b968e44b0d8bb8585172d1101623b20e8d38b00)))))))))))))) (_W 0x13bcd74c22b39f87e4453319207921643c2b516a6460dcfcc014e9856a2d4d10beba613341d315cd86953021658)))))))) 33 ⟨bad,h0,h1,h10,h12.1,h12.2,h13.1,h13.2,h14.1,h14.2,h17,h18.2,h19,h2,h20.1,h20.2,h22,h25,h27,h28.1,h28.2,h29,h3,h30,h31,h33,h38.1,h39,h4,h40,h5,h6,h9⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.T60
