import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _q {a b c:Prop}(x:a)(y:b)(z:c):=And.intro x (And.intro y z)
private abbrev _4 {a b c d:Prop}(x:a)(y:b)(z:c)(w:d):=And.intro (And.intro x y) (And.intro z w)
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8:Prop}(x1:a1)(x2:a2)(x3:a3)(x4:a4)(x5:a5)(x6:a6)(x7:a7)(x8:a8)(y1:b1)(y2:b2)(y3:b3)(y4:b4)(y5:b5)(y6:b6)(y7:b7)(y8:b8):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 y1 y2 y3 y4 y5 y6 y7 y8)
private def _x0(a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def _x2(a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def _xL(a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def _xR(a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def _h0:=0x2af80aa89c402a306f30a8816882a117700a7c1f4029603e80a500c2c28e09c40a2855f02890abe0a180fa028301fd0a0828902810100
private def _h1:=0x4ff02ad27100ab065902ab2ee00aa49c402a313880a881f4029c32540a642a6029007d00a30271028a0cb20a1c5dc02840100
private def _h2:=0x1f40a98c7d02ad3e800aa5d4c02a313880a889c4029f17700a70151028f17700a30753028afa061f400a101d202820300
private def _h3:=0x36b02a613880ab01f402a927100a8c4e2029f07d00a706f3028f07d00a30271028a06d60a180fa028408f00a0876b02810100
private def _h4:=0x7ef403a775300a8c4e202a246500a7dfbd029c17700a587d0029405440a3c5dc028c1d4c0a28fde828607480a08c7d02810300
private def _h5:=0x445c0a989c402a317700a7c6f3029e07d00a585dc029213880aa01f4028c09c40a2888b828608f00a08e5e02810100
private def _h6:=0x177002aa3a980aa5d4c02a313880a89194029f05440a785dc02961f400a385dc028c1d4c0a2080e828607480a08dce02810300
private def _h7:=0x5dc02ab13880aa84e202a91dac0aa00fa02a527100a8c5dc029f07d00a746f3028f07d00a30271028806d60a1823c02820100
private def _h8:=0x19640aa89c402a317700a7c271029b07d00a5836b02931bcc0a3c1f4028c09c40a2832c828708f00a0828902810100
private def _h9:=0x27100a80196429f01f40a741f4029b7d1309c40a4409a028f01f40a28271028902970a0841f42810100
private def _ha:=0x6d6003a798580a99d4c02a317700a805dc029907d00a584e2029505440a44985829036b00a38bb802891d4c0a2098582871ad00a0879b02810300
private def _hb:=0x16760aa919402a927100aa019642a20d2f0a801f402997d267d1402680a44232828e09c40a2c2cec28402970a0843e82810100
private def _hc:=0x8ca0a941b582a427100a8c2af82a2045c0a803cb029d07d00a640fa029301ce0a48271028b03e80a0c19882810100
private def _hd:=0x7d00a989c402ac17700aa81f402a208440a800dd029d05dc0a6c1f4029903e80a4c0bb828f09c40a2c0bb828603e80a100fa028301200a0838302810100
private def _he:=0x201202b00312d80ebc04e4403ad269c0a88cc402a1470c0a75391029b17700a641d4c298393c0a4c2f3029227220a3d896c28d1d4c0a2c9c8828640240a14e4f02830300
private def _hf:=0x7d002b575300acc4c2c2a20d140a8096d029d17700a642cec29509c40a4c0fa028e1d4c0a2c271028307c50a089ecc2810300
private def _hg:=0x1d4c02ab02d8400ea900902af4e440ab89a702a20d140a811c3029d17700a64e4f0297393c0a4c2f3029227220a3d6c2028d1d4c0a2c9c882860300
private def _hh:=0x177002af015f900eb8e4842a23a160a81194029930260a5c25b4296056a0a54c0982930bb80a395f9028b174f0a0990fc2810900
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cqc43_0:_F:=(_p (_s _v3 _v9))
private abbrev _cqc43_1:_F:=(_p (_s (_a (_n 15) (_m 16 _v10)) _v7))
private abbrev _cqc43_2:_F:=(_p (_s (_a (_s (_s (_m 2 _v8) _v0) (_m 4 _v2)) (_m 3 _v3)) _v9))
private abbrev _cqc43_3:_F:=(_p (_s (_s _v1 _v6) (_m 2 _v11)))
private abbrev _cqc43_4:_F:=(_p (_g (_s (_s _v1 _v6) (_m 2 _v11))))
private abbrev _cqc43_5:_F:=(_p (_s (_n 1) _v6))
private abbrev _cqc43_6:_F:=(_p (_a _v4 (_n 1)))
private abbrev _cqc43_7:_F:=(_p (_s (_s (_n 1) _v3) _v2))
private abbrev _cqc43_8:_F:=(_p (_s _v7 (_n 8)))
private abbrev _cqc43_9:_F:=(_p (_s _v7 (_m 8 _v14)))
private abbrev _cqc43_10:_F:=(_p (_g (_s _v7 (_m 8 _v14))))
private abbrev _cqc43_11:_F:=(_p (_s (_a (_s (_s (_m 2 _v13) _v16) _v8) _v1) _v0))
private abbrev _cqc43_12:_F:=(_p (_g (_s (_a (_s (_s (_m 2 _v13) _v16) _v8) _v1) _v0)))
private abbrev _cqc43_13:_F:=(_p (_s (_a _v4 _v13) (_m 2 _v15)))
private abbrev _cqc43_14:_F:=(_p (_a (_s (_n 1) _v13) (_m 2 _v15)))
private abbrev _cqc43_17:_F:=(_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_s (_a (_s (_s (_s (_a (_m 3250 _v8) (_m 2750 _v1)) (_m 6000 _v6)) (_m 1750 _v0)) (_m 2000 _v7)) (_m 9884 _v3)) (_m 2288 _v9)) (_m 7116 _v2)) (_m 1250 (_m 2 _v4))) (_m 7116 _v6)) (_m 625 (_m 16 _v10))) (_m 2000 _v5))))
private abbrev _cqc43_18:_F:=(_p (_a (_s (_n 3) _v13) (_m 4 _v18)))
private abbrev _cqc43_19:_F:=(_p (_g (_s (_a (_s (_m 2 (_s _v13 _v19)) _v8) _v1) _v0)))
private abbrev _cqc43_20:_F:=(_al (_p (_g _v2)) (_bo (_p (_s _v1 (_n 2))) (_p (_g _v0))))
private abbrev _cqc43_21:_F:=(_al (_p (_a (_s (_a (_m 2 _v4) _v8) _v1) _v0)) (_p (_s (_a (_s (_m 2 _v4) _v8) _v1) _v0)))
private abbrev _cqc43_22:_F:=(_al (_p (_g _v1)) (_al (_p (_s _v1 (_n 2))) (_al (_p (_g _v0)) (_p (_s _v0 (_n 2))))))
private abbrev _cqc43_23:_F:=(_al (_p (_a (_s (_s _v8 _v12) (_m 2 _v7)) (_m 2 _v0))) (_p (_a (_s (_m 2 _v8) _v1) (_m 2 _v0))))
private abbrev _cqc43_24:_F:=(_al (_p (_s (_a _v0 _v1) (_m 2 _v7))) (_p (_s (_a _v1 _v3) (_m 2 _v7))))
private abbrev _cqc43_25:_F:=(_al (_p (_s (_s _v13 (_m 4 _v18)) (_n 1))) (_p (_a _v5 (_n 1))))
private abbrev _cqc43_26:_F:=(_al (_p _v5) (_al (_p (_s _v7 (_n 9))) (_al (_p (_g _v13)) (_al (_p (_s (_s _v13 (_m 4 _v18)) (_n 2))) (_p (_s (_m 4 _v18) _v13))))))
private abbrev _cqc43_27:_F:=(_al (_p (_a (_a (_s (_s (_m 2 _v21) _v12) (_m 2 _v7)) _v0) _v1)) (_p (_a (_a (_s (_m 4 _v21) (_m 2 _v7)) _v1) _v3)))
private abbrev _cqc43_28:_F:=(_p (_s (_a (_a (_s (_a (_m 4 _v7) (_m 4 _v1)) (_m 2 _v6)) (_m 5 _v3)) (_n 2)) (_m 5 _v0)))
private abbrev _cqc43_29:_F:=(_al (_p (_g _v2)) (_bo (_p (_s _v12 (_n 1))) (_p (_s (_n 1) _v12))))
section ProofsTU3lo70
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 9000000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E:ℤ}{j:ℕ}
theorem uCHK(spill:2*w<=r+2*i\/w+e<=r+g+i)(mid:Middle69 i v k r e w g a)
 (ft:Frame 3 1 i b v k r e w g a z u n D)(hp:HPass g u n y)
 (adj:g=0->u%4=3 -> -1<=y) :
  0<=3250*k+2750*r-6000*e-1750*w-2000*g+9884*i-2288*b-7116*v+1250*(2*D)+7116*(if 0<g then e else 0)+625*(g-g%16)+2000*y:=by
 obtain⟨st,an,zn,gd0,zd4,ord,lo,cs⟩:=ft
 obtain⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 obtain⟨ms,mtr,mz,ml⟩:=mid
 obtain⟨hl,h0z,hu1,hs,hnu⟩:=hp
 norm_num at ord cs gd0 zd4
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have mt:=mtr g0
  have avoid:¬(r=1/\w=1):=fun p=>mz g0 p.1 p.2
  have hu0:=h0z g0
  have hu3:=adj g0
  rw[if_neg (by omega:¬0<g)]
  have h0:0<=i:=by clear*-ii;omega
  have h1:0<=i-b:=by clear*-bi;omega
  have h2:0<=b:=by clear*-bn;omega
  have h3:0<=v:=by clear*-vn;omega
  have h4:0<=1-i-v:=by clear*-iv;omega
  have h6:0<=1-e:=by clear*-eu;omega
  have h7:0<=r:=by clear*-rn;omega
  have h8:0<=k+i:=by clear*-ki;omega
  have h9:0<=2*k-w-4*v+3*i-b:=by clear*-so;omega
  have h10:0<=a:=by clear*-an;omega
  have h11:0<=r-e-2*((r-e)/2)/\0<=-(r-e-2*((r-e)/2)):=by clear*-er;omega
  have h12:0<=2*(u-z/2)-k+r-w/\0<=-(2*(u-z/2)-k+r-w):=by clear*-ord zd4;omega
  have h13:0<=D+(u-z/2)-2*((u-z/2)/2):=by clear*-lo zd4;omega
  have h14:0<=(u-z/2)-2*((u-z/2)/2)/\0<=1-(u-z/2)+2*((u-z/2)/2):=by clear*-ii;omega
  have h15:0<=D+1:=by clear*-lo;omega
  have h16:0<=g/\0<=-(g):=by clear*-g0;omega
  have h17:0<=r+i-w:=by clear*-wi;omega
  have h18:0<=w\/0<=k+w:=by clear*-zero;omega
  have h19:0<=-v\/0<=r-2/\0<=-w:=by clear*-z3 iv ii;omega
  have h21:0<=2*D+k-r+w\/0<=2*D-k+r-w:=by clear*-zl;omega
  have h22:0<=-v\/0<=k-1+2*w/\0<=1-2*w-k\/0<=2*k-2-r+2*w:=by clear*-mt iv ii;omega
  have h23:0<=-r\/0<=r-2\/0<=-w\/0<=w-2:=by clear*-avoid;omega
  have h24:0<=k-a-2*g+2*w\/0<=2*k-r+2*w:=by clear*-ms;omega
  have h26:0<=g-16*(g/16)/\0<=15+16*(g/16)-g:=by clear*-ii;omega
  have h27:0<=y+2:=by clear*-hl;omega
  have h28:0<=(u-z/2)-4*((u-z/2)/4)/\0<=3-(u-z/2)+4*((u-z/2)/4):=by clear*-ii;omega
  have h30:0<=(u-z/2)-4*((u-z/2)/4)-1\/0<=y:=by clear*-hu0 zd4;omega
  have h31:0<=r+2*i-2*w\/0<=r+i-w-e:=by clear*-spill g0;omega
  have h32:0<=4*((u-z/2)/4)-(u-z/2)+2\/0<=y+1:=by clear*-hu3 zd4;omega
  have h33:0<=k-r+w-1\/0<=-1-k+r-w\/0<=y:=by clear*-hu0 zd4 ord;omega
  by_contra! bad64
  have bad:0<=-1-(3250*k+2750*r-6000*e-1750*w-2000*g+9884*i-2288*b-7116*v+1250*(2*D)+7116*0+625*(16*(g/16))+2000*y):=by clear*-bad64;omega
  exact _go 21 (_B 11 (_B 5 (_B 2 (_B 1 (_L w) (_L r)) (_B 3 (_L v) (_B 4 (_L i) (_L D)))) (_B 8 (_B 6 (_L y) (_B 7 (_L e) (_L g))) (_B 9 (_L k) (_B 10 (_L b) (_L (g/16)))))) (_B 17 (_B 14 (_B 12 (_L ((r-e)/2)) (_B 13 (_L a) (_L u))) (_B 15 (_L (0:ℤ)) (_B 16 (_L (0:ℤ)) (_L (0:ℤ))))) (_B 20 (_B 18 (_L (0:ℤ)) (_B 19 (_L (0:ℤ)) (_L (z/2)))) (_B 21 (_L ((u-z/2)/2)) (_B 22 (_L (0:ℤ)) (_L ((u-z/2)/4))))))) (_B 23 (_B 11 (_B 5 (_B 2 (_B 1 (_L (_p (_s (_n (-1)) (_a (_a (_a (_a (_s (_s (_a (_s (_s (_s (_a (_m 3250 _v8) (_m 2750 _v1)) (_m 6000 _v6)) (_m 1750 _v0)) (_m 2000 _v7)) (_m 9884 _v3)) (_m 2288 _v9)) (_m 7116 _v2)) (_m 1250 (_m 2 _v4))) (_m 7116 (_n 0))) (_m 625 (_m 16 _v10))) (_m 2000 _v5))))) (_L (_p _v3))) (_B 3 (_L _cqc43_0) (_B 4 (_L (_p _v12)) (_L _cqc43_3)))) (_B 8 (_B 6 (_L _cqc43_4) (_B 7 (_L (_p (_s (_a (_s (_m 2 (_s _v13 _v19)) _v8) _v1) _v0))) (_L _cqc43_19))) (_B 9 (_L (_p (_s (_a _v4 (_s _v13 _v19)) (_m 2 _v20)))) (_B 10 (_L (_p (_a (_s (_n 1) (_s _v13 _v19)) (_m 2 _v20)))) (_L _cqc43_6))))) (_B 17 (_B 14 (_B 12 (_L (_p _v7)) (_B 13 (_L (_p (_g _v7))) (_L (_p (_s (_a _v1 _v3) _v0))))) (_B 15 (_L (_al (_p _v0) (_p (_a _v8 _v0)))) (_B 16 (_L _cqc43_20) (_L (_p _v9))))) (_B 20 (_B 18 (_L _cqc43_21) (_B 19 (_L (_al (_p (_g _v2)) (_al (_bo (_p (_a (_s _v8 (_n 1)) (_m 2 _v0))) (_p (_s (_s (_n 1) (_m 2 _v0)) _v8))) (_p (_a (_s (_s (_m 2 _v8) (_n 2)) _v1) (_m 2 _v0)))))) (_L _cqc43_22))) (_B 21 (_L _cqc43_23) (_B 22 (_L _cqc43_1) (_L (_p (_a _v5 (_n 2))))))))) (_B 34 (_B 28 (_B 25 (_B 24 (_L (_p (_s (_s _v13 _v19) (_m 4 _v22)))) (_L (_p (_a (_s (_n 3) (_s _v13 _v19)) (_m 4 _v22))))) (_B 26 (_L (_p _v2)) (_B 27 (_L (_al (_p (_s (_s (_s _v13 _v19) (_m 4 _v22)) (_n 1))) (_p _v5))) (_L (_al (_p (_s (_a _v1 (_m 2 _v3)) (_m 2 _v0))) (_p (_s (_s (_a _v1 _v3) _v0) _v6))))))) (_B 31 (_B 29 (_L (_al (_p (_a (_s (_m 4 _v22) (_s _v13 _v19)) (_n 2))) (_p (_a _v5 (_n 1))))) (_B 30 (_L (_al (_p (_s (_a (_s _v8 _v1) _v0) (_n 1))) (_al (_p (_s (_a (_s (_n (-1)) _v8) _v1) _v0)) (_p _v5)))) (_L _cqc43_7))) (_B 32 (_L _cqc43_5) (_B 33 (_L (_p _v1)) (_L (_p (_a _v8 _v3))))))) (_B 40 (_B 37 (_B 35 (_L _cqc43_2) (_B 36 (_L _0) (_L _0))) (_B 38 (_L _0) (_B 39 (_L _0) (_L _0)))) (_B 43 (_B 41 (_L _0) (_B 42 (_L _0) (_L _0))) (_B 44 (_L _0) (_B 45 (_L _0) (_L _0))))))) (_C 10 (-1) (_V 3 0x10230115010b) (_C 11 (-1) (_V 4 0x2240120011f0105) (_C 1 0 (_J 17 (_J 26 (_C 22 (-1) (_J 14 (_V 15 0x18d400e98e5e02a52ee00a909c402a339780a846f3029e63500a601f4029604e20a4497c028e07d00a30c6a028617700a1023c02820100) (_V 5 0x82601250218010e0106)) (_J 15 (_V 15 0x3e800a984e202a52ee00a909c402a30fa00a681f4029604e20a446f3028f13880a341f4028c07d00a1c5dc028408f00a0828902810100) (_Z 15 37))) (_J 15 (_V 13 0xfa00a94bb802a427100a8c0fa02a207d00a6813882910c2c0a3c1f4028d07d00a305dc028405080a0838302810100) (_Z 15 37))) (_J 26 (_C 22 (-1) (_J 14 (_V 8 0x82601250121011e01190218010e0106) (_V 5 0x82601250218010e0106)) (_J 15 (_V 15 0x8ca00a984e202a52ee00a909c402a323280a681f4029604e20a446f3028f13880a341f4028c11940a1c5dc028408f00a0828902810100) (_Z 15 37))) (_J 15 (_V 13 0x11940a94bb802a427100a8c07d02a20dac0a841f4029a04e20a444ff028f07d00a305dc028406fc0a0830602810100) (_Z 15 37)))) (_E (_s _v13 _v19) (-1) (_J 14 (_C 22 (-1) (_J 15 (_J 20 (_C 1 1 (_V 9 0x22804260121011e01190114020b02060103) (_C 11 0 (_V 4 0x1280229011f0105) (_C 20 (-2) (_V 15 _h0) (_E (_s _v13 _v19) (-2) (_V 15 (_x0 _h0 136 0x35b80004d26000921e300040d4400312d200f8428000904380008038c01a0acf001072e0001)) (_C 8 0 (_C 3 0 (_J 28 (_V 3 0x427012b011c) (_V 14 _h1)) (_J 28 (_V 3 0x427012b011c) (_V 14 _h2))) (_J 28 (_V 3 0x427012b011c) (_V 14 _h3))))))) (_J 28 (_V 14 _h4) (_V 13 (_x0 _h4 227 0xfde8074e1788002b35c0002abb001e9c5200060000005)))) (_C 11 0 (_V 4 0x229011f010f0105) (_C 20 (-2) (_V 14 (_x0 (_x0 (_xR _h0 30 303 0x185) 167 0x499803409b6001) 2 0x85400107c1000c2c9)) (_E (_s _v13 _v19) (-2) (_V 14 0x4e202aa1f400aac9c402a306f30a8826282a117700a7c1f402960adb0a381f4028c09c40a202af828601fd0a0818f02810100) (_C 2 0 (_J 28 (_V 3 0x427012b011c) (_V 13 (_x2 _h3 196 0x36b02a63d68001470700053e740020d26003c000000002110027 93 0x5320002293))) (_J 18 (_Z 18 44) (_J 18 (_V 6 0x72c0122031e022d0110050e) (_V 13 _h5)))))))) (_V 3 0x42701260117)) (_C 22 (-1) (_C 11 0 (_V 6 0x2280226011f010e01060105) (_C 20 (-2) (_V 14 (_x0 (_x0 (_x0 (_x0 _h4 377 0x2f670087) 257 0xf760001) 96 0x1a1234000c28f00065d38000c7d) 32 0x1b3)) (_E (_s _v13 _v19) (-2) (_V 14 _h6) (_C 2 0 (_C 8 0 (_C 3 0 (_J 28 (_V 3 0x12a0427011c) (_V 14 (_x0 _h1 286 0xa98001c27c00040a98001827c0005))) (_J 28 (_V 3 0x12a0427011c) (_V 14 (_x0 _h2 152 0x3f740038c00000b0f740011c1d000866b80004d26003d3060000c48d0013)))) (_J 28 (_V 3 0x12a0427011c) (_V 14 (_x0 _h3 196 0x29f000e1e24002851600053cdc0020d26003c1458000c7070013)))) (_J 18 (_Z 18 43) (_J 18 (_C 1 3 (_V 8 0xa26052d072b0122031e031201100506) (_V 13 (_x2 _h5 168 0x428003037a000e306000f032f00011c1c002042800040000001 76 0x850001))) (_V 13 (_x0 (_x0 (_x0 _h6 346 0x5dc00aa911b000f) 168 0x7) 96 0x87d)))))))) (_V 3 0x42701260117))) (_J 15 (_C 8 0 (_C 3 0 (_V 8 0x3280327022601250122041901100107) (_C 8 (-1) (_V 8 0x329022601250122031e071901100107) (_C 20 (-1) (_V 3 0x22a01260109) (_E (_s _v13 _v19) 0 (_J 29 (_V 3 0x22b011d0106) (_J 29 (_V 3 0x226011d0107) (_V 14 _h7))) (_V 6 0x22b0127011e0119010d0107))))) (_C 20 (-1) (_V 3 0x22801260109) (_C 0 0 (_J 26 (_C 22 (-1) (_V 3 0x42a01260118) (_V 15 (_x0 _h3 76 0x3e800aa8789000f00000010428000c0000000013e00000870001870700191c1c000c38500060f1200383d68003))) (_V 14 (_x0 _h3 76 0x185000f00000010000000e28b00018d26003c10a0000c70700151c1c000c38500060f1200381c28003))) (_J 27 (_J 29 (_J 19 (_Z 19 37) (_J 19 (_E (_s _v13 _v19) 0 (_V 3 0x22a011d0106) (_V 13 _h8)) (_J 19 (_Z 19 41) (_V 14 (_x2 _h7 152 0x13e000314580034d26000a0adc00dc09f003b28b000e042800091458003807d 46 0x8d0001))))) (_J 29 (_V 3 0x226011d0107) (_V 14 (_x2 _h7 167 0xbb826be32588910c940af22e66446927c000c60c001e08500004120c003 46 0x8d0001)))) (_J 26 (_C 22 (-1) (_V 3 0x126042a0118) (_V 14 0xfa02a913880aa0fa002aa27100a8c5dc029b0fa00a681f402961bcc0a3c1f4028c09c40a2032c828708f00a0818f02810100)) (_V 14 (_x0 (_x0 (_x0 _h8 196 0xfa02a90aec00088300004306000f038500040870003429f0009) 94 0x2085) 33 0x85))))))) (_C 11 0 (_V 4 0x228011f010f0105) (_J 17 (_V 13 (_x2 _h5 288 0x6abc0038a2c0005306000f 77 0x27240018000001e0000000070a001a6abc001)) (_V 13 (_x2 _h5 288 0x6abc003810e0005306000f 77 0x27240018000001e00000000c28001a6abc001))))))))) 35 (_6 (_2 bad h0) (_q h1 h10 h11.1) (_q h11.2 h12.1 h12.2) (_q h13 h14.2 h15) (_q h16.1 h16.2 h17) (_q h18 h19 h2) (_q h21 h22 h23) (_q h24 h26.2 h27) (_2 h28.1 h28.2) (_q h3 h30 h31) (_q h32 h33 h4) (_q h6 h7 h8) (_q h9 _r0 _r0) (_q _r0 _r0 _r0) (_q _r0 _r0 _r0) (_q _r0 _r0 _r0)) (by decide+kernel)
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·rw[if_pos (show 0<g by omega)]
  have h0:0<=i:=by clear*-ii;omega
  have h1:0<=i-b:=by clear*-bi;omega
  have h2:0<=b:=by clear*-bn;omega
  have h3:0<=v:=by clear*-vn;omega
  have h4:0<=1-i-v:=by clear*-iv;omega
  have h5:0<=e:=by clear*-en;omega
  have h6:0<=1-e:=by clear*-eu;omega
  have h9:0<=2*k-w-4*v+3*i-b:=by clear*-so;omega
  have h11:0<=r-e-2*((r-e)/2)/\0<=-(r-e-2*((r-e)/2)):=by clear*-er;omega
  have h12:0<=2*u-z-k+r-w/\0<=-(2*u-z-k+r-w):=by clear*-ord zd4;omega
  have h13:0<=D+u-2*(u/2):=by clear*-lo;omega
  have h14:0<=u-2*(u/2)/\0<=1-u+2*(u/2):=by clear*-ii;omega
  have h15:0<=D+1:=by clear*-lo;omega
  have h16:0<=g-8:=by clear*-ge gd0;omega
  have h17:0<=g-8*(g/8)/\0<=-(g-8*(g/8)):=by clear*-gd0;omega
  have h18:0<=z/\0<=-(z):=by clear*-zz;omega
  have h19:0<=e-v:=by clear*-ve iv ii en;omega
  have h20:0<=r-g:=by clear*-gr;omega
  have h21:0<=w+r-2*g\/0<=r+i-2*g:=by clear*-far;omega
  have h24:0<=2*r+i-w:=by clear*-wc;omega
  have h26:0<=r+i-w\/0<=r+2*g+2*i-2*w-e\/0<=8*r+8*g+10*i+4-10*w-4*e:=by clear*-ml;omega
  have h27:0<=g-16*(g/16)/\0<=15+16*(g/16)-g:=by clear*-ii;omega
  have h28:0<=y+2:=by clear*-hl;omega
  have h29:0<=u-4*(u/4)/\0<=3-u+4*(u/4):=by clear*-ii;omega
  have h30:0<=u-4*(u/4)-1\/0<=y+1:=by clear*-hu1;omega
  have h31:0<=y\/0<=g-9\/0<=-u\/0<=u-4*(u/4)-2\/0<=4*(u/4)-u:=by clear*-hs ge gd0;omega
  by_contra! bad64
  have bad:0<=-1-(3250*k+2750*r-6000*e-1750*w-2000*g+9884*i-2288*b-7116*v+1250*(2*D)+7116*e+625*(16*(g/16))+2000*y):=by clear*-bad64;omega
  exact _go 21 (_B 9 (_B 4 (_B 2 (_B 1 (_L w) (_L r)) (_B 3 (_L v) (_L i))) (_B 6 (_B 5 (_L D) (_L y)) (_B 7 (_L e) (_B 8 (_L g) (_L k))))) (_B 14 (_B 11 (_B 10 (_L b) (_L (g/16))) (_B 12 (_L ((r-e)/2)) (_B 13 (_L (0:ℤ)) (_L u)))) (_B 16 (_B 15 (_L (g/8)) (_L (u/2))) (_B 17 (_L z) (_B 18 (_L (0:ℤ)) (_L (u/4))))))) (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L _cqc43_17) (_L (_p _v3))) (_B 3 (_L _cqc43_0) (_B 4 (_L _cqc43_3) (_L _cqc43_4)))) (_B 7 (_B 6 (_L _cqc43_11) (_L _cqc43_12)) (_B 8 (_L _cqc43_13) (_B 9 (_L _cqc43_14) (_L _cqc43_6))))) (_B 15 (_B 12 (_B 11 (_L _cqc43_8) (_L _cqc43_9)) (_B 13 (_L _cqc43_10) (_B 14 (_L (_p _v16)) (_L (_p (_g _v16)))))) (_B 18 (_B 16 (_L (_p (_s _v6 _v2))) (_B 17 (_L (_p _v9)) (_L (_p (_s _v1 _v7))))) (_B 19 (_L _cqc43_24) (_B 20 (_L (_p (_s (_a (_m 2 _v1) _v3) _v0))) (_L (_al (_p (_s (_a _v1 _v3) _v0)) (_al (_p (_s (_s (_a (_a _v1 (_m 2 _v7)) (_m 2 _v3)) (_m 2 _v0)) _v6)) (_p (_s (_s (_a (_a (_a (_m 8 _v1) (_m 8 _v7)) (_m 10 _v3)) (_n 4)) (_m 10 _v0)) (_m 4 _v6))))))))))) (_B 32 (_B 26 (_B 23 (_B 22 (_L _cqc43_1) (_L (_p (_a _v5 (_n 2))))) (_B 24 (_L (_p (_s _v13 (_m 4 _v18)))) (_B 25 (_L _cqc43_18) (_L (_p _v2))))) (_B 29 (_B 27 (_L _cqc43_25) (_B 28 (_L _cqc43_26) (_L _cqc43_7))) (_B 30 (_L (_p _v6)) (_B 31 (_L _cqc43_5) (_L _cqc43_2))))) (_B 37 (_B 34 (_B 33 (_L _0) (_L _0)) (_B 35 (_L _0) (_B 36 (_L _0) (_L _0)))) (_B 40 (_B 38 (_L _0) (_B 39 (_L _0) (_L _0))) (_B 41 (_L _0) (_B 42 (_L _0) (_L _0))))))) (_J 18 (_C 10 (-1) (_V 3 0x10200115010a) (_C 14 1 (_C 15 0 (_V 15 0x47e02a227100a80226029f045c0a741a5029907d00a581900292047e0a3412c028a09c40a2423f0288047e0a15600831f02810100) (_C 11 3 (_V 5 0x223011e0111010a0104) (_C 4 (-1) (_C 8 4 (_V 15 0x393c0a941ba02a448680a89d4c02a0269c0a7c345029d470c0a645dc029632540a442f30290121a0a386b9028a24340a1c48682860300) (_C 1 8 (_C 13 3 (_V 15 (_x0 _h3 76 0xdac0a9c5bd000000000024a4c000a0000000c51600090000003400000000106000400000030000000c5260007)) (_C 15 1 (_V 3 0x12702280108) (_C 18 0 (_V 5 0x1240429022801180107) (_J 27 (_V 12 _h9) (_J 27 (_V 3 0x126011b0111) (_J 27 (_Z 27 39) (_J 27 (_J 20 (_V 16 0x6d602a62ee00a8d96402a927100a80659029b07d00a585dc029403e80a486f3028f0cb20a3827102890cb20a185dc028308f00a0818f02810100) (_J 20 (_V 16 (_x0 _h8 78 0x1b580a986d602a365900aa4f9d000a3e7400e042800090000003c7220007166000705df80010e14001415d800c011e001)) (_C 15 2 (_V 4 0x22a0429011b0108) (_V 16 (_x0 _h8 78 0x1f400a983e802a41f400a8caeb00000000000c42800090830003c4280007166000705df80011eb4002c15d800c0312001))))) (_J 26 (_Z 26 27) (_C 18 1 (_V 5 0x124042a0228011b0107) (_J 20 (_V 15 0x2ee0a9b2c802aa2ee00a703e8029a32c80a5c13882952c6f0a50157c29208b80a3c659028e13880a24659028611e00a08f7242810200) (_J 20 (_V 16 (_x0 _h8 78 0x1b580a986d602a365900aa8f9d000a20c000e438500080000003c7220007166000705df80010e14001415d800c011e001)) (_V 16 (_x0 _h8 78 0x1f400a987d002a365900aa8f9d000a20c000e438500080830003c4280007166000705df80010e14001415d800c0312001))))))))))))) (_V 13 (_x0 _h9 107 0x4e2054c332000090a4807e0f5a0010312000cf586073bfc1000000000c48003)))) (_V 12 (_x0 _h9 76 0x2ed40010852403f07ad000818900067ac3039dfe082eb001e039c001420c0003))))) (_V 13 (_x2 _h9 213 0x465015090a4807e0f5a001031200160b42007 106 0x1644001)))) (_V 12 (_x2 _h9 120 0x214900fc1eb40020624002c168400e00000000000c00000000fdd 32 0x5b1))) 32 (_6 (_2 bad h0) (_q h1 h11.1 h11.2) (_2 h12.1 h12.2) (_q h13 h14.2 h15) (_2 h16 h17.1) (_q h17.2 h18.1 h18.2) (_q h19 h2 h20) (_q h21 h24 h26) (_2 h27.2 h28) (_q h29.1 h29.2 h3) (_q h30 h31 h4) (_q h5 h6 h9) (_2 _r0 _r0) (_q _r0 _r0 _r0) (_q _r0 _r0 _r0) (_q _r0 _r0 _r0)) (by decide+kernel)
 ·rw[if_pos (show 0<g by omega)]
  have near:=hnu un np
  have h0:0<=i:=by clear*-ii;omega
  have h1:0<=i-b:=by clear*-bi;omega
  have h3:0<=v:=by clear*-vn;omega
  have h5:0<=e:=by clear*-en;omega
  have h7:0<=r:=by clear*-rn;omega
  have h9:0<=2*k-w-4*v+3*i-b:=by clear*-so;omega
  have h10:0<=a:=by clear*-an;omega
  have h16:0<=g-8:=by clear*-ge gd0;omega
  have h17:0<=g-8*(g/8)/\0<=-(g-8*(g/8)):=by clear*-gd0;omega
  have h19:0<=e-v:=by clear*-ve iv ii en;omega
  have h20:0<=k-r+w/\0<=-(k-r+w):=by clear*-kn;omega
  have h22:0<=n-1:=by clear*-np;omega
  have h24:0<=2*n-a-2*g+w+r\/0<=4*n-2*g+r+i:=by clear*-nv0;omega
  have h25:0<=r+i-g+2*D:=by clear*-lg;omega
  have h29:0<=g-16*(g/16)/\0<=15+16*(g/16)-g:=by clear*-ii;omega
  have h34:0<=y-n+2:=by clear*-near;omega
  have h35:0<=3-n\/0<=y-3:=by clear*-near;omega
  by_contra! bad64
  have bad:0<=-1-(3250*k+2750*r-6000*e-1750*w-2000*g+9884*i-2288*b-7116*v+1250*(2*D)+7116*e+625*(16*(g/16))+2000*y):=by clear*-bad64;omega
  exact _go 20 (_B 11 (_B 5 (_B 2 (_B 1 (_L w) (_L r)) (_B 3 (_L v) (_B 4 (_L i) (_L D)))) (_B 8 (_B 6 (_L y) (_B 7 (_L e) (_L g))) (_B 9 (_L k) (_B 10 (_L b) (_L (g/16)))))) (_B 16 (_B 13 (_B 12 (_L (0:ℤ)) (_L a)) (_B 14 (_L (0:ℤ)) (_B 15 (_L (g/8)) (_L (0:ℤ))))) (_B 19 (_B 17 (_L (0:ℤ)) (_B 18 (_L (0:ℤ)) (_L (0:ℤ)))) (_B 20 (_L (0:ℤ)) (_B 21 (_L (0:ℤ)) (_L n)))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L _cqc43_17) (_L (_p _v3))) (_B 3 (_L _cqc43_0) (_B 4 (_L (_p _v12)) (_L _cqc43_8)))) (_B 7 (_B 6 (_L _cqc43_9) (_L _cqc43_10)) (_B 8 (_L (_p (_s _v6 _v2))) (_B 9 (_L (_p (_g (_a (_s _v8 _v1) _v0)))) (_L (_p (_s _v21 (_n 1)))))))) (_B 15 (_B 12 (_B 11 (_L _cqc43_27) (_L (_p (_a (_s (_a _v1 _v3) _v7) (_m 2 _v4))))) (_B 13 (_L _cqc43_1) (_B 14 (_L (_p _v2)) (_L (_p (_a (_s _v5 _v21) (_n 2))))))) (_B 18 (_B 16 (_L (_al (_p (_s (_n 3) _v21)) (_p (_s _v5 (_n 3))))) (_B 17 (_L (_p _v6)) (_L (_p _v1)))) (_B 19 (_L _cqc43_2) (_B 20 (_L _0) (_L _0)))))) (_J 10 (_C 10 (-1) (_V 3 0x1013010c0104) (_V 14 0x9c40293079e0a48117029007d00a380ab028d04e20a2c0d4828a012c0a240a2828803b60a100d4828301520a0826382810100)) (_J 15 (_C 10 (-1) (_V 3 0x1013010c0104) (_V 13 0x1d4c029313880a481f402902af80a3c5dc028e0ea60a2c426828afa0805440a1c61a828407480a084ad02810300)) (_C 10 (-1) (_V 3 0x1013010c0104) (_C 14 1 (_V 13 0x1194029475300a4c4e20292109a0a441f4029017700a3c3a9828bfa0805440a1c232828607480a088d382810300) (_V 14 0x52080a504e202920abe0a441f4029017700a381d4c28c0ea60a2c177028afa0805440a1c290428507480a0875c82810300))))) 19 (_6 bad h0 h1 (_2 h10 h16) h17.1 h17.2 h19 (_2 h20.2 h22) h24 h25 h29.2 (_2 h3 h34) h35 (_2 h5 h7) h9 (_2 _r0 _r0)) (by decide+kernel)
 ·rw[if_pos (show 0<g by omega)]
  have h0:0<=i:=by clear*-ii;omega
  have h1:0<=i-b:=by clear*-bi;omega
  have h2:0<=b:=by clear*-bn;omega
  have h3:0<=v:=by clear*-vn;omega
  have h4:0<=1-i-v:=by clear*-iv;omega
  have h5:0<=e:=by clear*-en;omega
  have h6:0<=1-e:=by clear*-eu;omega
  have h9:0<=2*k-w-4*v+3*i-b:=by clear*-so;omega
  have h10:0<=a:=by clear*-an;omega
  have h11:0<=r-e-2*((r-e)/2)/\0<=-(r-e-2*((r-e)/2)):=by clear*-er;omega
  have h12:0<=2*u-z-k+r-w/\0<=-(2*u-z-k+r-w):=by clear*-ord zd4;omega
  have h13:0<=D+u-2*(u/2):=by clear*-lo;omega
  have h14:0<=u-2*(u/2)/\0<=1-u+2*(u/2):=by clear*-ii;omega
  have h15:0<=D+1:=by clear*-lo;omega
  have h16:0<=g-8:=by clear*-ge gd0;omega
  have h17:0<=g-8*(g/8)/\0<=-(g-8*(g/8)):=by clear*-gd0;omega
  have h18:0<=z/\0<=-(z):=by clear*-zz;omega
  have h19:0<=e-v:=by clear*-ve iv ii en;omega
  have h20:0<=w-2*g-a+r/\0<=-(w-2*g-a+r):=by clear*-wm;omega
  have h21:0<=2*r+i-4*v-w:=by clear*-wv;omega
  have h22:0<=4*g+4*r-2*e+5*i+2-5*w:=by clear*-wp;omega
  have h23:0<=-v\/0<=a-1/\0<=1-a:=by clear*-va iv ii;omega
  have h26:0<=g-16*(g/16)/\0<=15+16*(g/16)-g:=by clear*-ii;omega
  have h27:0<=y+2:=by clear*-hl;omega
  have h28:0<=u-4*(u/4)/\0<=3-u+4*(u/4):=by clear*-ii;omega
  have h29:0<=u-4*(u/4)-1\/0<=y+1:=by clear*-hu1;omega
  have h30:0<=y\/0<=g-9\/0<=-u\/0<=u-4*(u/4)-2\/0<=4*(u/4)-u:=by clear*-hs ge gd0;omega
  by_contra! bad64
  have bad:0<=-1-(3250*k+2750*r-6000*e-1750*w-2000*g+9884*i-2288*b-7116*v+1250*(2*D)+7116*e+625*(16*(g/16))+2000*y):=by clear*-bad64;omega
  exact _go 23 (_B 9 (_B 4 (_B 2 (_B 1 (_L w) (_L r)) (_B 3 (_L v) (_L i))) (_B 6 (_B 5 (_L D) (_L y)) (_B 7 (_L e) (_B 8 (_L g) (_L k))))) (_B 14 (_B 11 (_B 10 (_L b) (_L (g/16))) (_B 12 (_L ((r-e)/2)) (_B 13 (_L a) (_L u)))) (_B 16 (_B 15 (_L (g/8)) (_L (u/2))) (_B 17 (_L z) (_B 18 (_L (0:ℤ)) (_L (u/4))))))) (_B 27 (_B 13 (_B 6 (_B 3 (_B 1 (_L _cqc43_17) (_B 2 (_L (_p _v3)) (_L _cqc43_0))) (_B 4 (_L (_p _v12)) (_B 5 (_L _cqc43_3) (_L _cqc43_4)))) (_B 9 (_B 7 (_L _cqc43_11) (_B 8 (_L _cqc43_12) (_L _cqc43_13))) (_B 11 (_B 10 (_L (_p (_s _v13 (_m 2 _v15)))) (_L _cqc43_14)) (_B 12 (_L _cqc43_6) (_L _cqc43_8))))) (_B 20 (_B 16 (_B 14 (_L _cqc43_9) (_B 15 (_L _cqc43_10) (_L (_p _v16)))) (_B 18 (_B 17 (_L (_p (_g _v16))) (_L (_p (_s _v6 _v2)))) (_B 19 (_L (_p _v9)) (_L (_p (_a (_s (_s _v0 (_m 2 _v7)) _v12) _v1)))))) (_B 23 (_B 21 (_L (_p (_g (_a (_s (_s _v0 (_m 2 _v7)) _v12) _v1)))) (_B 22 (_L (_p (_s (_s (_a (_m 2 _v1) _v3) (_m 4 _v2)) _v0))) (_L _cqc43_28))) (_B 25 (_B 24 (_L _cqc43_29) (_L _cqc43_1)) (_B 26 (_L (_p (_a _v5 (_n 2)))) (_L (_p (_s _v13 (_m 4 _v18))))))))) (_B 40 (_B 33 (_B 30 (_B 28 (_L _cqc43_18) (_B 29 (_L _cqc43_25) (_L (_p _v2)))) (_B 31 (_L _cqc43_26) (_B 32 (_L _cqc43_7) (_L (_p _v6))))) (_B 36 (_B 34 (_L _cqc43_5) (_B 35 (_L _cqc43_2) (_L _0))) (_B 38 (_B 37 (_L _0) (_L _0)) (_B 39 (_L _0) (_L _0))))) (_B 47 (_B 43 (_B 41 (_L _0) (_B 42 (_L _0) (_L _0))) (_B 45 (_B 44 (_L _0) (_L _0)) (_B 46 (_L _0) (_L _0)))) (_B 50 (_B 48 (_L _0) (_B 49 (_L _0) (_L _0))) (_B 52 (_B 51 (_L _0) (_L _0)) (_B 53 (_L _0) (_L _0))))))) (_C 10 (-1) (_V 3 0x10230118010c) (_C 1 12 (_C 8 8 (_C 14 1 (_C 8 4 (_C 15 1 (_C 15 0 (_V 16 0x11f80aa49c402a308980a8811702a006940a741f4029906400a4c11f828f04b00a30271028b08fc0a2811f828606400a0d600831f02810100) (_C 3 0 (_V 16 0xadb02aa13880aa4bb802a727100a8c6d602a2045c0a81465029d07d00a643e8029312680a48138829017700a30271028804e20a1c3e802830100) (_C 0 9 (_V 16 0x5dc02ab1dac0aa84e202a927100a8c0fa02a207d00a7c1f402990fa00a4c117029104e20a405dc028c09c40a2013882870fa00a0c14202820100) (_V 16 0x3e802ab03740aa8abe02a83e800a989c402a30bb80a8811702a013140a741f4029902c80a482af828f07d00a38271028b157c0a282af82860100)))) (_C 18 0 (_V 4 0x4290228011b0109) (_C 8 3 (_V 12 0x52a04280222061f0e1d011302120110020c020901070103) (_C 3 0 (_V 12 0x62b042805270222081d011302120110020c020901070103) (_C 15 2 (_C 11 2 (_J 30 (_V 14 0x59902ab0f8a0a9c68a02ad75300a8c6b402a217700a792f7029d0d000a544d382930f2c0a30753028b0d140a144d382830300) (_J 30 (_V 14 0xa2d082c01220521031f061e071d03130112020f040a020605050303) (_J 30 (_V 3 0x228011e0109) (_J 30 (_V 4 0x429022c011e010a) (_C 18 1 (_V 11 0x12a082e042d0221021e0113010f020c010602050103) (_V 4 0x42e022c011a010a)))))) (_J 28 (_V 12 0x8290327022d01220120031f071d021c0112011001070104) (_V 17 0x3740aac4e202a80fa00a9cfa002a61f400ab49c402a30bb80a884ff02a013140a741f4029c02c80a48138829007d00a38271028804e20a1c3e802840100))) (_V 10 0x427082c0122041f0c1d01150112021004090207)))))) (_J 23 (_C 13 4 (_C 1 6 (_V 8 0x229022801270113010f020c01060103) (_C 11 3 (_C 15 1 (_V 11 0x42a0127042b02210113010f020c020a010602050103) (_C 18 0 (_V 4 0x42c022b011b0109) (_J 28 (_V 3 0x128042c011c) (_V 17 (_x0 _h4 76 0x1a280aa8b1502a961b409059b3020efe7a080f9290204cc3508144ab0239829408cbed7857fc7521fc0176fe230c9b8003))))) (_C 15 1 (_V 17 (_x0 _h3 153 0x3e8055427101539f40054c2de80069a4c001e00000181a4c00683798007008300263838000870a000e08d)) (_V 17 (_x0 _h4 77 0x1f4005543e8015462ba049fcfa8101d8e904170438102fc56840e255811e414a0469f6bc2bfe3a90fe00bb7f1184074001))))) (_C 18 0 (_V 3 0x4290128011b) (_C 1 5 (_C 15 2 (_V 9 0x22a0127042b0113010f020c020a01060103) (_V 16 0xb8302aa32c80aac9c402a3045c0a816b9029d07d00a6476b02950a240a4c32c82900c780a303e8028909c40a2032c82870a240a0c23c02820100)) (_C 3 0 (_C 8 5 (_V 9 0x12a0228032c032b0122041d011201100107) (_C 5 (-1) (_J 30 (_Z 30 45) (_J 30 (_V 3 0x826011e010e) (_J 30 (_Z 30 40) (_J 30 (_C 15 2 (_V 4 0x429022e011e010a) (_C 8 6 (_V 11 0x12a2026052f142e052b022001160510040e0a090507) (_C 13 6 (_V 16 (_x0 _h3 77 0x7d01551f40054c35b800b0000000628b00038000000028b0003085000163f2000f008300061c280020789001c0a7c001)) (_V 10 0x12a202605250a30052b022001160510040e0507)))) (_C 18 1 (_V 3 0x128042e011e) (_V 12 0x20260625302e062b0220041d0c1a011601150610040e0607)))))) (_C 15 2 (_V 17 (_x0 _h3 76 0x1f400a988ca02ae07d00ab4634000a3498003c428003e26e400c05f5000e0f1a004c60900010e14001c61400000e1c00000870007)) (_V 16 (_x0 _h8 107 0x3e8055577001531964055c3d680038000000031a00040516001a17f8003808f000619780008438000a0000001))))) (_J 30 (_V 13 0x29682aa41a00a9841f42ab27100a8c19642a202260a801f4029e191602680a4420d028e09c40a2c0a5c2820100) (_J 30 (_V 3 0x826011e010e) (_J 30 (_Z 30 40) (_J 30 (_C 15 2 (_V 4 0x429022c011e010a) (_C 8 5 (_V 12 0x12a2026052d142c0220051f051d01160510040e0a090507) (_V 16 0x19002aa89800a981f402ad13880ab047d02ab27100a8c1f4029912c00a5c0960296090c0a44138829011300a38271028804e20a1c23c02820100))) (_C 18 1 (_V 3 0x128042c011e) (_V 16 0x6d6003a60130b00eb079b02ab75300a8c5dc02a04c2c0a685dc029907d00a584e2029505440a44985829036b00a38753028b26160a1c6b402820300)))))))))) (_C 18 0 (_C 2 0 (_V 17 (_x0 _h3 77 0xbb805548ca01548abe054e25d80001a4c001e2c880191060007424f80040312001e3f2000f078d000614580020789001a1644001)) (_V 16 0xaf00aa88fc02a927100a8c22602a208fc0a6c1f4029906400a5c1900293045c0a4411f828f04b00a30271028b047e0a19600831f02810100)) (_C 18 1 (_C 15 1 (_V 4 0x22b0429011a010a) (_C 11 3 (_C 1 5 (_V 7 0x32d011f051d011701150113020c) (_C 8 5 (_C 3 0 (_J 28 (_V 12 0x829062f052e0222081d021c0117011302120110020c0107) (_V 17 0x8b80ab04e202ab38800abcde602ae27100a8c7ed02a263040a741f4029c13fc0a5c4ff029316c40a48138829020280a30271028804e20a1c11702850100)) (_J 30 (_V 14 0x32c82a7abe00a98d4702af11940ab49c402a317700a7c1f4029e06d60aa01b58294045c0a4455f028e09c40a2c23c02820100) (_J 30 (_V 3 0x826011e010e) (_J 30 (_V 3 0x22b011e0109) (_J 30 (_V 10 0x8291026012e022d021e012801140110020e0107) (_V 18 0x8b80ab04e202ab7ed00aa85ea82a739780abc9c402a31bcc0a7c7ed029e07d00a64108829704220a4c2be028f740c09c40a202be0286045c0a1423c02820100)))))) (_C 11 2 (_V 4 0x22f012d01210105) (_C 15 2 (_C 1 6 (_V 9 0x2310430012e01170113010f020c020a0106) (_J 30 (_V 18 (_x2 _h0 407 0x45c055852e0153064a85625c5000d 31 0x139007e2c420040340800a05b800d8312800000000008b8a0006171400003da000c000000002f1)) (_J 30 (_V 3 0x826011e010e) (_J 30 (_V 3 0x22b011e0109) (_J 30 (_V 4 0x4290230011e010a) (_V 11 0x42c082a012e0221021e01170113010f020c01060205)))))) (_V 18 (_x0 _h3 93 0x2ee001d3196405605dc015789c4055a55780028a2c006a28b00009a4c006e108800705b100186a580008438000a000000105320002293)))))) (_V 18 (_x0 _h3 94 0x55f00ab0cb202ab0177000e989c402a31e240018516003514580004d260037084400382d8800c352c000421c0005000000082990001291)))) (_V 16 0x890403aa0257c00e9879b02a575300a8c9b602a00f040a76241029a17700a643388296189a0a5512082904af80a38753028b44820a1c6b402820300))))) (_V 10 0x1026022501240122031f071d01130112020d0103)) (_J 23 (_C 15 3 (_C 14 1 (_V 16 (_x2 _h5 96 0xfa002a70bb80a983e802a5634c0014830003a10a00020609000b038c001c567801d1458009838500070c18000083 32 0x82f)) (_V 10 0x10270426012502240113010f020d020a01060103)) (_C 14 1 (_V 16 _ha) (_C 1 10 (_V 8 0x3281027011f051d01150113020d0103) (_C 10 0 (_V 4 0x102908270118010d) (_C 8 10 (_V 14 0x1d4c02a90e200aa198802a727220aa89a702a20d140a811c3029d17700a6448682930bcc0a48331028d1d4c0a2c48682830300) (_C 11 5 (_C 7 16 (_V 13 0x27100aa431782a80d480ab038c02ab0cb20aa81f402991bcc0a5c057829609c40a2c1c6028508f00a085b582810100) (_V 14 0x9c402a925dc0ab23b802ab0cb20aa90c502a15ae40a741f402991dac0a545b5829309c40a2d1dc028516d60a0c23c02820100)) (_C 14 2 (_V 14 (_x0 _h9 76 0x27100aa506802ac33a4002c000003d0d7400f4000000264050bac00002970001083000040e7800d)) (_V 8 0x102c0324011f051d01150113020d0103)))))))) (_C 14 1 (_V 13 0x4e200a9c32c82a527100a8c1f40299fa2605dc0a57e850117029109c40a38271028b08f00a085f402810100) (_C 10 0 (_V 4 0x102808270118010d) (_C 14 2 (_C 11 5 (_V 15 0x742c0aa80445c03a8ece00a9cb1bc2a236b00a6516e02970dc90a5810d829545b80a4c767028d445c0a2ce85828512210a08b6cc2810700) (_V 15 _hb)) (_V 8 0x10290324011f051d011701150113020d)))))) (_C 8 7 (_V 13 _hc) (_J 23 (_C 11 6 (_C 7 16 (_C 14 1 (_V 14 (_x0 _h9 78 0x106802a8044c0a98ae40004214900f01eb403f0000000990142eb00000a5c000420c00010be2003)) (_C 10 0 (_V 4 0x102908280118010d) (_V 13 (_x0 _h9 78 0x27100aa4bc900070f4500e43c70039018900e5eb0c0e800f908346e6420c00010d4a003)))) (_C 14 2 (_V 3 0x8280127010e) (_V 10 0x102806260321011f051d01150113020d03050103))) (_C 8 10 (_C 10 0 (_C 14 1 (_V 14 (_x0 _h9 76 0x41a00aa452d02a60000000c000003d0d7400f4000000264050bac00002970001083000040e7800d)) (_V 4 0x82910280118010d)) (_V 14 (_x0 _hc 76 0x9c402a8000000082de80022dae000406300020b7000f423f0004043800280898001080a00643c4800f))) (_C 0 21 (_C 10 0 (_V 13 (_x0 _h3 91 0x6d6054c8cf0002808300025744002037a007200000028e0e002e16c400d836f00361e2400684ab)) (_V 14 0x138802a90d2f0aa023282a71b580a9821342a20fa00a641f4029316640a444e2028b0dac0a101f4028309930a08aaf82810200)) (_C 8 11 (_C 14 1 (_V 13 0x19e10aa00407403aa0cb20a883a982a00fa00a641388298055f0a581340291203a0a384e2028b052e0a081c642810200) (_C 10 0 (_V 4 0x102b082a0118010d) (_V 14 (_x0 (_xL _hc 30 271 0x1816f400100000010000000007b7) 8 0x14f8007058a00081d8828101)))) (_C 18 2 (_C 14 1 (_V 13 0xea60aa4b1bc2a80203a00eac48442a21f400a6427102980abe0a589bb029140740a389c4028b11af0a0873602810400) (_C 10 0 (_V 4 0x102c082b0118010d) (_V 17 _hd))) (_C 10 0 (_V 16 (_x0 _h8 76 0x3e802a6014ff00ead96402aa000000c0830003a0000001c385000c043800007940002177e007c3850007057600342d88003)) (_C 14 2 (_V 14 (_x0 _h9 76 0x14b40a9906802ac0000002c000003d0d7400f4000000264050bac00002970001083000040e7800d)) (_C 18 4 (_C 7 28 (_C 14 3 (_C 13 16 (_C 15 7 (_C 0 31 (_C 8 15 (_V 14 0x9c882b30e200ac80520803ac75300aac9a702a20d140a811c3029d17700a6480e82930bcc0a48a41028d1d4c0a2c80e82830300) (_V 16 0x4e202b303e80ac86d602b127100aac1f4029917700a5c0fa0293045c0a441b5828f09c40a2c36b028a06d60a180fa028308f00a0876b02810100)) (_V 16 0x3e802b22af80ac4fa002af27100aac2ee02a2045c0a804c5029d07d00a640b202920abe0a3c1f4028e09c40a2c55f028a0abe0a180dd02810100)) (_C 18 3 (_V 4 0x4320231011b0109) (_J 28 (_V 3 0x4320130011c) (_V 16 0x4e202b10bb80ac09c402ab06d60a8811702a00b440a741f4029c02ee0a540fa0293fa0f09c40a23e8180fa0283021a0a0834482810100)))) (_V 15 (_x0 _ha 106 0x1b5800faed14b2a7c0b00431890000b000000e4428000f1458000c5b3000423520004429801e1850001c0000003))) (_V 3 0x82f012e010d)) (_C 14 3 (_V 3 0x82f012e010e) (_C 11 11 (_V 18 _he) (_V 17 0x474a0ac196402ad2c6f0a88f7342a00af40a74659029b2ee00a643a98298101d0a4c32c828f3a980a2c32c828623a50a10407428309310a0964a82810600)))) (_C 11 9 (_V 17 0x36b00ab996402ad27100aac43002a11c8c0a74659029a07d00a640c782960e160a5428902930cb20a40271028b0cb20a1c6d602850a240a0c23c02820100) (_C 14 3 (_V 17 (_x0 _h8 76 0xbb800abc3e802ae65900ab49c402ab000000c0830003a10a0002028b000d142c001c04780030cbc00043850007057600342d88003)) (_C 4 (-1) (_C 18 5 (_C 15 10 (_C 10 1 (_V 4 0x1033082f0118010d) (_V 16 0x9c402b303e80ac81b582a2045c0a802d1029d07d00a640bb829503e80a4fe83c271028b01f40a2be8180fa0283021a0a0834482810100)) (_C 14 4 (_V 16 (_x2 _ha 376 0x33da0014000000516f40013 125 0x41801c28b00018b66000846a40008853003c037a003a8b)) (_V 17 0xe4202b323f00ac422602a2045c0a801a5029d08fc0a6c1f4029902710a601900293047e0a3c1c8428d09c40a2c11f828606400a0d600831f02810100))) (_C 15 11 (_V 4 0x2320431011a010a) (_C 10 1 (_V 15 (_x0 _ha 125 0x36b001d2b6c4022bdad00089cc80020000001c8850001e4a70006814a000e6b3c00299fa003e11ec00ca8b)) (_C 15 15 (_C 14 5 (_V 14 _hf) (_V 17 0xe4202b511f80ad022602a2045c0a801a5029d07d00a6409c429806400a4c11f828f07210a34271028b08fc0a2811f828606400a0d600831f02810100)) (_C 14 6 (_V 16 (_x2 _ha 376 0x33da0012000000496f40013 125 0x41801c28b00018b66000846a40008853003c037a003a8b)) (_V 14 (_x2 _hf 226 0x418000198ec0111e1f0008a28003d32c40010408c001 136 0x20c003))))))) (_C 10 1 (_V 4 0x1031082f0118010d) (_V 13 (_x0 _hf 109 0x3e8015aa1c000041c8e0090f0f8004514001e9962000838960060516001611a600d8a44003)))))))))))))) (_C 15 2 (_V 16 0x4e202a705dc0a9407d02a427100a8c17702a207d00a640fa029703e80a4c117029104e20a3c271028b09c40a28138828603140a0847d02810100) (_C 11 6 (_C 18 1 (_C 14 1 (_V 17 0xa7f80aa84e202a717700a900fa02a207d00a7c1f4029902710a601f402a607d00a50117029104e20a4053fc28e09c40a20138828705080a0876b02810100) (_V 18 (_x2 _he 436 0x20d6b4b3a913e11eb2a2e560105 17 0x865e00009677003a8af20013f8b800c74dc006b3830006f230003))) (_C 0 20 (_C 15 3 (_V 4 0x22b0429011a010a) (_C 10 0 (_V 16 0x53fc03ac13880aac5dc02a403e80a881f4029f07d00a645dc029807d00a981f40294045c0a44138829009c40a20138828705080a0876b02810100) (_V 14 (_x0 _hb 76 0x1fb208051d25203a7ea080811ae20b0cb94822189023f3ddc7f83018000082a8801f000000002b3c001)))) (_C 13 12 (_C 14 2 (_V 6 0x102c012a012401260114020e) (_V 14 0x302c042b0a2801220521031f071d031703130112020f060d02060505)) (_C 14 2 (_V 16 0x416e03ac19640aac65902a407d00a6409c42980dac0a9817702950dac0a5011702910cb20a4082dc28e09c40a2c32c828708f00a085f402810100) (_V 10 0x302c12280721051f051d051701160513060d0905))))) (_C 18 1 (_C 10 0 (_V 17 0x14ff00ea8bb802a813880a9c0fa02a20fa00a801f4029917700a601f402a607d00a5030b029104e20a40271028804e20a1c5dc028405080a0857702810100) (_V 17 (_x2 _hd 407 0x41800061830000a2140001 76 0x10041801c0b2a00102ca800d010600080000007))) (_C 14 2 (_V 18 0x58de03aa65900aa557c02a813880a80659029a07d00a6409c429813880a984e202941bcc0a4432c82902c6f0a38271028b0cb20a1cabe028408f00a0876b02810100) (_C 10 0 (_V 4 0x102b082a0118010d) (_C 11 10 (_C 14 3 (_C 13 16 (_C 1 16 (_V 16 _hg) (_J 28 (_C 18 3 (_C 1 17 (_V 17 (_x0 _hg 257 0x3a980556055ae0080a17e256556f26808fb46c00185710001250c007a1290003)) (_V 14 (_x0 (_xR _hb 30 242 0x3166000535ac0186140001400000000cdb) 1 0x4d6000c24da00188fd))) (_V 3 0x430012e011c)) (_V 14 (_x0 (_xR _hb 30 198 0x3166000535ac0066140001400000000cdb00000000005) 1 0x4d6000c24da00188fd)))) (_V 15 (_x0 _ha 106 0x1b5800f4aa14a9ea593ab28a8bc010d000000e4428000f1458000c5b3000423520004429801e1850001c0000003))) (_V 10 0x122c302d0721051f051d051701160513060d0905)) (_C 14 3 (_V 15 (_x0 _hb 318 0x6614000098500005)) (_C 10 1 (_V 4 0x102e082d0118010d) (_C 14 5 (_V 14 _hh) (_C 1 32 (_V 14 0x9ecc2b0dcd80abc19642a2045c0a81060029d07d00a6409c4298107d0a5c43e8295107d0a4c6e6c28d09c40a2c0a5c2820100) (_C 8 32 (_V 13 0xcb20ac440742b0130b0a8822e02a014940a743e8029904e20a60157c297055f0a4c04ac29213880a2c505c2810200) (_C 7 48 (_V 13 0x1d4c2b2fa310bb80ac017702a207d00a6409c4298fa26fa14045c0a44271028b03140a0847d02810100) (_C 14 6 (_V 3 0x8330132010e) (_V 14 (_x2 _hh 256 0x176480adb266b104300cdc0027c4600e54ea4001 106 0x7e4003))))))))))))))))))) 35 (_6 (_q bad h0 h1) (_q h10 h11.1 h11.2) (_q h12.1 h12.2 h13) (_4 h14.1 h14.2 h15 h16) (_q h17.1 h17.2 h18.1) (_4 h18.2 h19 h2 h20.1) (_q h20.2 h21 h22) (_4 h23 h26.2 h27 h28.1) (_q h28.2 h29 h3) (_q h30 h4 h5) (_q h6 h9 _r0) (_4 _r0 _r0 _r0 _r0) (_q _r0 _r0 _r0) (_4 _r0 _r0 _r0 _r0) (_q _r0 _r0 _r0) (_4 _r0 _r0 _r0 _r0)) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTU3lo70
section ProofsTZ3high70
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 9500000
set_option maxRecDepth 7000
variable {i b v k r e w g a z u n D y c H E:ℤ}{j:ℕ}
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTZ3high70
