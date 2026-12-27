import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
namespace _IS166_0
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 24 (b 12 (b 6 (b 3 (b 1 (l (L z0 v7)) (b 2 (l (L z0 (a (g v7) v15))) (l (L z0 v11)))) (b 4 (l (L z0 (d (d z1 v7) v11))) (b 5 (l (L z0 v3)) (l (L z0 (d v3 v6)))))) (b 9 (b 7 (l (L z0 v6)) (b 8 (l (L z0 (d z1 v6))) (l (L z0 (d (a v0 (m 2 v7)) v16))))) (b 10 (l (L z0 (a v0 (m 2 v7)))) (b 11 (l (L z0 (a (m (-2) v4) v5))) (l (L z0 (d (a z1 (m 2 v4)) v5))))))) (b 18 (b 15 (b 13 (l (L z0 v21)) (b 14 (l (L z0 v14)) (l (L z0 v22)))) (b 16 (l (L z0 v9)) (b 17 (l (L z0 (a (g v4) v23))) (l (L z0 (a v4 v23)))))) (b 21 (b 19 (l (L z0 (a (a v0 (m 3 v7)) v12))) (b 20 (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v16)))) (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v16))))) (b 22 (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v10) v22)) (L z0 (d (d (g v2) v12) v21))))) (b 23 (l (A (L z0 (a (d (a (d (a v3 v4) v5) v10) v14) (m 2 v21))) (L z0 (a (d (d (a (a (d (a (a (n 2) (m 2 v3)) (m 4 v4)) (m 2 v5)) (m 2 v7)) (m 4 v10)) (m 2 v15)) v16) (m 8 v21))))) (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v17))))))))) (b 36 (b 30 (b 27 (b 25 (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v18)))) (b 26 (l (L z0 (a (d (d (a (d v3 v5) (m 2 v10)) v12) (m 2 v14)) v19))) (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v14) v20))))) (b 28 (l (A (L z0 (d v17 v18)) (L z0 v17))) (b 29 (l (A (L z0 (d v18 v19)) (L z0 (d v18 v20)))) (l (L z0 (a z1 v13)))))) (b 33 (b 31 (l (L z0 (a (d (a (d (d (a (a (d (d (m 6 v0) (m 4 v1)) (m 2 v2)) v3) (m 11 v4)) (m 4 v5)) v6) (m 28 v7)) (m 6 v8)) (m 3 v23)))) (b 32 (l (L z0 (d z1 v24))) (l (L z0 (d z1 v25))))) (b 34 (l (L z0 (a (a v13 v18) v25))) (b 35 (l (A (L z0 (a (g v3) v6)) (L z0 (d (a (g (n 2)) v3) v6)))) (l (A (L z0 (g v2)) (L z0 (a (g z1) v2)))))))) (b 42 (b 39 (b 37 (l (L z0 (a (a (a (d (g (n 4)) v0) (m 2 v5)) (m 2 v10)) (m 2 v24)))) (b 38 (l (A (L z0 (d (g v0) (m 2 v7))) (L z0 (a (a (g (n 2)) v0) (m 2 v7))))) (l (A (L z0 (a (a (a (d (g (n 4)) v0) (m 2 v3)) (m 4 v21)) (m 2 v25))) (L z0 (d (d (d v0 (m 2 v3)) (m 4 v21)) (m 2 v25))))))) (b 40 (l (L z0 (a (a (d (a (a (a (d (d (d (m 7 v0) (m 3 v1)) (m 6 v2)) v4) (m 2 v5)) (m 24 v7)) (m 3 v23)) (m 2 v10)) (m 2 v11)) (m 2 v13)))) (b 41 (l (L z0 (a (a (d (a (d (a (d (a (a (d (d (m 12 v0) (m 4 v1)) (m 10 v2)) v3) (m 4 v4)) v6) (m 49 v7)) (m 8 v8)) (m 4 v23)) (m 2 v10)) v12) (m 2 v13)))) (l (L z0 (d z1 v7)))))) (b 45 (b 43 (l (L z0 (d z1 v8))) (b 44 (l (A (L z0 (g v8)) (L z0 (d v7 z1)))) (l (A (L z0 (d (d v23 v4) (m 2 v14))) (L z0 (d (d v23 v4) (m 2 v21))))))) (b 46 (l (L z0 (d z0 (d v10 v12)))) (b 47 (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (d v3 (n 2))) (A (L z0 (g v3)) (A (L z0 (a v0 z1)) (A (L z0 (d (g v0) (n 3))) (L z0 v10)))))))) (l (T (a (a (d (a (d (a (d (a (a (d (d (m 21 v0) (m 8 v1)) (m 22 v2)) (m 8 v3)) (m 5 v5)) (m 8 v6)) (m 70 v7)) (m 13 v8)) (m 10 v23)) (m 12 v10)) (m 33 v11)) (m 13 v13)) z0))))))))
def c:=u 18 21 0x20038b0119a43a6b0490c2e25022043209178c42881069a43e840d9040a31041043069152705681168a42029088d448
def e:=u 18 20 0x800e204348107ac046690e9ac12430b8940809178c428690fa103641028c410410c1a4549c158a42029088d448
def f:=u 20 22 0x500384e43a0243c8041c2fc2e504320645e8002a2fc285041a4e43e5f0362e40a2fc100840428430420561645a264203a4241042227448
def h:=u 21 20 0x4801c2410d12083c99400900232d90e9238240a43c39e1719d0201c8bc404285b21f39c0d8cc81440410242181e8158dc8405b448
def i:=u 18 22 0x800e2043481079a43ab1060ec2e0917ac02a3b0a1a43e740d9040a3b0408404410c0405649169a05c29081a42429088d448
def j:=u 18 22 0x800e20434810784046690eb0418330b8245ec00a8cc28690f9903641028cc1041011043068159245a29081e42429088d448
def k:=u 18 22 0x800e1a43ab1070ec2e810c8245eb00a8ec2881069a43e740d9040a3b0408404410c0405619169a05c29081a42429088d448
def o:=u 18 22 0x800e1a43ab1060ec2e810c8245eb00a8ec2881069a43e740d9040a3b0408404410c04056c9169a05c29081a42429088d448
def q:=u 18 21 0x20038810d2041e690e8fc12b10710c2e0917ac02a5d0a1a43e840d8340a5d040d40e410c1105668170a42029088d448
def r:=u 18 21 0x20038690e9ac12430b89408810c8245eb00a8c42881069a43e840d9040a31041043069152705681168a42029088d448
def t:=u 17 21 0xd0386a1a35079408cc43a2a0975071085c145ee815310a1e87d0036260b31041081c6c3006273415918407c48
def w:=u 13 3 0x304a8a485c
def x:=u 12 2 0xc5485c
def y:=u 12 5 0x846c1882ac5a85c
def z:=u 12 4 0x846c1c82a85c
def D:=u 14 9 0x2046213144080a8c283042452916a05c
def E:=u 12 3 0x844c0e85c
def G:=u 12 2 0x84682a
def _p:IntSum67.Proof:=(s 27 (s 28 (s 21 (u 18 21 0x25038290e95412311010c2e31022543209179802ae906a743e840d8e40a210c0a4548d168a42009140c442090893c48) (s 21 (u 25 20 0x56181c12290e8bba82401a43c2ae20e0f870b958686406645e2ae015098101a50c834ba943e3e181b0b11028300860202454538a2d09990800a48a05d4c48) (u 25 20 0x56181c12290e8bba82401a43c2ae20c0f870b958686406645e2ae015098101a50c834ba943e3e181b0b110283008602024547e6a2d09990800a48a05d4c48))) (s 21 (u 21 21 0x1100388821a441079328004f43a88e0919d1001487873c2e33a0403917a400548041a9b21f39c0d8cc814484303d22a1b9080ce8849b448) (s 21 (u 21 22 0x20a0710543482a0f2090e9a48240843c6620e14b0b8148bccc02a0721429506a4287ca5036162050390403881c304300320a1491509884090c48) (u 24 21 0xac3038ac3434ac341e48a43a5dd41201a43c55c4183e1c2e06645e55c02a2604067c341aba943e7c30362c440a18043020245450a45a2664200524505d4c48)))) (s 38 (s 43 (s 28 (s 21 (u 21 21 0x9003828a002d90e84b8240a43c39e172bd021208640e45e900150710a120834b643e7381b19902838820484303d02b1b9081208485b448) (s 21 f (u 18 23 0x20038690e8104c091028418370ba04320917ac02a330a2041a690f9b03641028cc103101104306815ae45a29081e42429088d448))) (s 35 h (s 21 G (s 21 t j)))) (s 28 (s 21 r (s 21 (s 35 c (s 46 x (s 46 k (s 46 (u 16 22 0x80386c3ab41c442e84320c5eb02a3428841a943e80362c163410440e0c04443014526c54605c542084244c48) (s 46 (u 19 21 0x10038c208c350ebba0e10432028bddc0a8de141041a1a87c21028de082140410860a11486a2a1045a6e0b8150802a1106c48) (s 46 (u 17 21 0x8038361d2d07108640c5e5815050a10834943e12050b0582820240e8602110c0d8a9f056422d38170a8404c48) (s 46 w z))))))) (s 35 c (s 46 x (s 46 o (s 46 (u 19 21 0x2803841874dd0605a1728432058bcdc0a9420d2d43e2c06c33058a20726c042886045149062a1f45a540b865082021216c48) (s 46 D (s 46 (u 17 21 0x8038361d2d06108640c5e5815050a10834943e12050b0582820240e8602110c0d8a9f0569a2d38170a8404c48) (s 46 w y))))))))) (s 35 e (s 21 G (s 21 (s 34 (s 46 x (s 46 q (s 46 E (s 46 (u 19 20 0x20070410d0820f610461a875dd0700a2f7702a37850350f842051bc1042808210c142290d4546e0b8150802a1106c48) (s 46 (u 17 20 0x401c210d1083c6c3a5a0e03179605414284a1f09028582c141012074301088606c54f82b38170a8404c48) (s 46 w z)))))) (u 20 21 0x1d0381d4341d41e79c3a0643c8c41c38c2e0cc5e8c02a38c283c43e710365e04438c1091c040ec3014c4e0b4527ec542dc201e448)) (s 46 x (s 46 i (s 46 (u 21 21 0xb00385821a2c1079938740943ca1a0c0e30b81f8bd4302a6c21f1c40d81d82c7340e8ee021610c1108a493c547202e201082868486c448) (s 46 D (s 46 (u 17 21 0x8038421a21078d874b418062f2c0a82850943e12050b0582820240e8602110c0d8a9f0565a2d38170a8404c48) (s 46 w y))))))))))) (s 43 (s 35 (s 28 (u 22 23 0x900385e9002400463710e84804c0510f12041835b0b9a64082410c81c45e24f0a0dc43e6b40d8cc40a24f040424042410c0f4056371080904242411086e448) h) (s 21 G (s 21 (s 28 f t) (s 28 (u 19 22 0x601c1b0460f87418132a20c0c432038bcf00a862140b43e188140f058620831c04188604e159aa2d0b4202684831108221105c48) j)))) (s 21 (s 28 r (u 18 20 0x800e2043481079a43a6b0490c2e25020245eb00a8c428690fa103641028c410410c1a4549c158a42029088d448)) (s 21 (s 22 (u 18 21 0xd04cb1070e42e35020245eb00a9a02c530a1443e700d9040a65040a404350c0341469152b056510801c2669108a448) (s 35 (s 28 c e) (s 44 (u 19 23 0x3500938230d04ca68381f0b8122f5302a0d0586d0a03a1f0f036208146504122020d4300682869150f02b0d0580e84007098d22103c48) (s 46 x (s 46 (s 28 k q) (s 46 (s 34 E (u 18 18 0x29009a43a1504ac41c430b8245eb00a8502c2f0a1443e840d900447b041a45438159405821098a448)) (s 46 (u 19 18 0x2a014c0461a875890700a2f6202a05058430a0521f0840a3482085010fa290d454140b098170221305448) (s 46 (u 18 18 0x15008a046350ea041c0517a002a0a0b0a43e0d0289c101503a140435152305628161085c110985448) (s 46 w z))))))))) (s 22 (u 22 22 0x1bf048d004c0310f10842e1d50202045eaa00aaf402c3cf0a15441a7190fa100363d1028f3c103410c12e414561152c3056aa11691c420681108e3448) (s 35 (s 28 c e) (s 34 (s 37 (s 46 x (s 46 (s 28 o i) (s 46 E (s 46 (u 15 9 0x1402808d00a84160c282828514a22d205c) (s 46 (u 13 3 0x212a0ac85c) (s 46 w y)))))) (u 18 19 0xb40258118d43a0517ac02a160b0a43e4e12830441b040b40e850106414351502056b1168a420110985448)) (u 20 20 0x374028243a3840c37c2e0a45edc02a1b82c6443e6f036880445cc106c4040541482454130566c45a64420704242842632448)))))))))
end _IS166_0
set_option maxHeartbeats 14000000 in
private theorem tree70NqEighthFlat_part0 {k l s a d o z i b yy R H T w g e m xr yr uu zz g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (a5:0≤ g₁)
 (c8:0≤ g)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (L5:0≤ -s∨0≤ -1+s)
 (x1:0≤ -4-k+2*o+2*R+2*rA)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut1:0≤ (0)-(R-T))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (bad62:21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 4 (.leaf a) (.branch 5 (.leaf d) (.leaf o)))) (.branch 9 (.branch 7 (.leaf z) (.branch 8 (.leaf i) (.leaf b))) (.branch 11 (.branch 10 (.leaf yy) (.leaf R)) (.branch 12 (.leaf H) (.leaf T))))) (.branch 19 (.branch 16 (.branch 14 (.leaf w) (.branch 15 (.leaf g) (.leaf e))) (.branch 17 (.leaf m) (.branch 18 (.leaf xr) (.leaf yr)))) (.branch 22 (.branch 20 (.leaf uu) (.branch 21 (.leaf zz) (.leaf g₁))) (.branch 24 (.branch 23 (.leaf zd) (.leaf P)) (.branch 25 (.leaf rA) (.leaf rB))))))
  _IS166_0._t
  _IS166_0._p
  ⟨⟨⟨⟨⟨L,⟨F,j⟩⟩,⟨c3,⟨b2,d9⟩⟩⟩,⟨⟨a0,⟨h3,h⟩⟩,⟨Q,⟨p,e7⟩⟩⟩⟩,⟨⟨⟨a5,⟨c8,a1⟩⟩,⟨G,⟨q,x⟩⟩⟩,⟨⟨r,⟨t,c1⟩⟩,⟨c,⟨c0,a7⟩⟩⟩⟩⟩,⟨⟨⟨⟨n,⟨b3,E⟩⟩,⟨d8,⟨C,M⟩⟩⟩,⟨⟨Xh,⟨d2,W⟩⟩,⟨v,⟨g4,L5⟩⟩⟩⟩,⟨⟨⟨x1,⟨d7,U4⟩⟩,⟨old62,⟨score62,plusaug20⟩⟩⟩,⟨⟨plusaug23,⟨plusaug24,pluscross67⟩⟩,⟨pluscut1,⟨plusone62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
namespace _IS166_1
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 25 (b 12 (b 6 (b 3 (b 1 (l (L z0 v7)) (b 2 (l (L z0 (a (g v7) v15))) (l (L z0 v11)))) (b 4 (l (L z0 (d (d z1 v7) v11))) (b 5 (l (L z0 v3)) (l (L z0 (d v3 v6)))))) (b 9 (b 7 (l (L z0 v6)) (b 8 (l (L z0 (d z1 v6))) (l (L z0 v16)))) (b 10 (l (L z0 (d (a (m 2 v5) (m 4 v14)) v16))) (b 11 (l (L z0 (d (a v0 (m 2 v7)) v16))) (l (L z0 (a v0 (m 2 v7)))))))) (b 18 (b 15 (b 13 (l (L z0 (a (m (-2) v4) v5))) (b 14 (l (L z0 (d (a z1 (m 2 v4)) v5))) (l (L z0 (d z1 v22))))) (b 16 (l (L z0 v23)) (b 17 (l (L z0 (a (a (a (g v3) (m 2 v5)) v7) v22))) (l (L z0 v14))))) (b 21 (b 19 (l (L z0 v24)) (b 20 (l (L z0 v9)) (l (L z0 (a (g v4) v25))))) (b 23 (b 22 (l (L z0 (a v4 v25))) (l (L z0 (a (a v0 (m 3 v7)) v12)))) (b 24 (l (L z0 (a (d (a z1 (m 4 v10)) v15) v17))) (l (A (L z0 (d (a (a v3 (m 3 v7)) (m 2 v16)) v17)) (L z0 (d (a (d (m 4 v7) v15) (m 4 v16)) v17))))))))) (b 38 (b 31 (b 28 (b 26 (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v16))) (b 27 (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v10) v24)) (L z0 (d (d (g v2) v12) v23))))) (l (A (L z0 (a (d (a (d (a v3 v4) v5) v10) v14) (m 2 v23))) (L z0 (a (d (d (a (a (d (a (a (n 2) (m 2 v3)) (m 4 v4)) (m 2 v5)) (m 2 v7)) (m 4 v10)) (m 2 v15)) v16) (m 8 v23))))))) (b 29 (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v18)))) (b 30 (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19)))) (l (L z0 (a (d (d (a (d v3 v5) (m 2 v10)) v12) (m 2 v14)) v20)))))) (b 34 (b 32 (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v14) v21))) (b 33 (l (A (L z0 (d v18 v19)) (L z0 v18))) (l (A (L z0 (d v19 v20)) (L z0 (d v19 v21)))))) (b 36 (b 35 (l (L z0 (a z1 v13))) (l (L z0 (a (d (a (d (d (a (a (d (d (m 6 v0) (m 4 v1)) (m 2 v2)) v3) (m 11 v4)) (m 4 v5)) v6) (m 28 v7)) (m 6 v8)) (m 3 v25))))) (b 37 (l (L z0 (d z1 v26))) (l (L z0 (d z1 v27))))))) (b 44 (b 41 (b 39 (l (L z0 (a (d (a v13 v19) v21) v27))) (b 40 (l (A (L z0 (a (g v3) v6)) (L z0 (d (a (g (n 2)) v3) v6)))) (l (A (L z0 (g v2)) (L z0 (a (g z1) v2)))))) (b 42 (l (L z0 (a (a (a (d (g (n 4)) v0) (m 2 v5)) (m 2 v10)) (m 2 v26)))) (b 43 (l (A (L z0 (d (g v0) (m 2 v7))) (L z0 (a (a (g (n 2)) v0) (m 2 v7))))) (l (L z0 (d (a v9 v14) v27)))))) (b 47 (b 45 (l (L z0 (a (a (d (a (d (a (d (a (a (d (d (m 12 v0) (m 4 v1)) (m 10 v2)) v3) (m 4 v4)) v6) (m 49 v7)) (m 8 v8)) (m 4 v25)) (m 2 v10)) v12) (m 2 v13)))) (b 46 (l (L z0 (d z1 v7))) (l (L z0 (d z1 v8))))) (b 49 (b 48 (l (A (L z0 (g v8)) (L z0 (d v7 z1)))) (l (L z0 (d z0 (d v10 v12))))) (b 50 (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (d v3 (n 2))) (A (L z0 (g v3)) (A (L z0 (a v0 z1)) (A (L z0 (d (g v0) (n 3))) (L z0 v10)))))))) (l (T (a (a (d (a (d (a (d (a (a (d (d (m 21 v0) (m 8 v1)) (m 22 v2)) (m 8 v3)) (m 5 v5)) (m 8 v6)) (m 70 v7)) (m 13 v8)) (m 10 v25)) (m 12 v10)) (m 33 v11)) (m 13 v13)) z0))))))))
def c:=u 18 20 0x8010a043e8109ac05069111ac16430e0940809190c43269122104041028c414410e9a45c9c178a428290a8d452
def e:=u 21 21 0x9043e48213265002400a02644448e0b2411281488c73c3833a0403919080864b644873820199028808284843a3d02f1b90a1208985b452
def f:=u 21 21 0x9043e482132650004c88891c1648225029118e787067408072324800d080864b644873820199028808284843a3d02f1b90a1208985b452
def h:=u 18 21 0x6042810fa04266b059a44a430e0940809192c034310c9a44884101040a31051043a69172705e290a1a44c290a8d452
def i:=u 14 9 0x1402814242420c203430ba054905145a
def j:=u 13 3 0x305a8b4862
def k:=u 12 2 0xc5c862
def _p:IntSum67.Proof:=(s 33 (s 32 (s 26 (u 19 22 0x228213e43e1c82cc70e0d6094543c0c8c8d00d21a2463040508146b041f22b1043a3283039171ea3005428108b0f9130ba1521c52) (s 26 (u 24 22 0x63904248a43e5dd41601a44655c4243e1c3863943c06646455c034260406972422ba94487c30402c440a48a45618043a20245c5e746026642805245848a44c5d4c52) (u 24 22 0x63904248a43e5dd41601a44655c41e3e1c3863943c06646455c034260406972422ba94487c30402c440a48a45618043a20245cb4346026642805245848a44c5d4c52))) (s 39 (s 47 (s 26 f (s 26 (u 18 23 0x10042410f8440029110b416b10910c38410f02464b00d10c3291122104041028a41a430510456410e9a05e510a1042c411312452) (u 18 24 0x40109043e29112c41e2f0e04408410f02464b00d09c32691217040410289c14510110456410e9a05e69180a428890b1044c290a8d452))) (s 26 (u 18 23 0x10042410f8a4446b0590c3825021043c09192c034310c9a44884101040a310510456410e9a45c9c1790460290a1044c290a8d452) (s 26 (s 49 k (s 49 (u 18 24 0x40109043e291103c16b10910c38410f02464b00d134326912210402d0293414150390456410e8905e68188a428410b1044c290a8d452) (s 49 (u 12 3 0x84ec0e862) (s 49 (u 18 24 0x40109043e29110fc16b10910c38410f02464b00d1743269122104041029741441159043a69171105e41180d062290a1044c290a8d452) (s 49 (u 17 23 0x10108887c2c445a12110f018c8b0340a192512048142c1a0a0a0903a18084456221d1b173e0bc44607031150a088984c52) (s 49 j (u 20 23 0x80420843e05444164241bc38374080843c01464160344d4060d448370400840a084560843a0d45c9305e084607b062054280844c0542a06c52))))))) (s 27 (u 18 24 0x18109a43e430590c38190f02464b00d16036170c82422bd1221040410285c1469159043a05061a45c101797460510a1b42c691317c52) (u 18 25 0x10042410f8b402291116416430e1043c09192c034160d8b432911221040410285c1441159043a05061a45c3c17ac460510a1042c411312452))))) (s 26 (u 24 23 0x26404226443e4b844402e44652640c511c3826443c09e4648a603427ec32632448a2304097304e27ec1401840426445626443a34a45c3ce4281ef42c07545826444c319452) (s 26 (u 20 24 0x480424843e36444234160440cc842452c384843c0a464c803450c32a4448a50402a41a5204e50c14484564843a7245c5c4284642c024584844c52452) (u 19 23 0x50108a21f0cc442c818dd0785a1c1443c058c8dc0d16a241604019834a81393602144562887445169062e0b46032851010b0a22616c52))))) (s 32 (s 26 (u 20 23 0x4c204e0428243e4e42604c1c5bc005c4162143803c1204c08044645803452448420402040a03c10344562043a144183445c3444c2842a29452) (s 26 (u 21 23 0x20c10a0a87c834266920b0211199884852c38052323300d01c8642342290a24294100588140e4140e20720915860874064182922e1310a10489890c52) (u 24 22 0x639042ac343e6394265dd41601a44655c41e3e1c3806646455c034260406339422ba94487c30402c440a48a45618043a20245c50a46026642805245848a44c5d4c52))) (s 24 (s 47 (s 40 e (s 26 (u 12 2 0x850834) (s 26 (u 19 24 0xc084810f8220120426300a035058d2254442421870100c01232440342d86491120221721040148347b05082071043a340bc510a0d22612452) (u 18 23 0x6042810fa042610141a44ac1078cc38091930034330c9a44864101040a330510404410e9a05e49180a428790b1a44c290a8d452)))) (s 26 h (s 26 (s 40 c (s 49 k (s 49 (u 18 22 0x1810a043e81098fc166912ac424430e02464b00d174326912210400d029741435039043a44179a062290a1a44c290a8d452) (s 49 (u 18 24 0x12109843e4100984264f12a1424350e100300719210340b019b448410b9a0401f06a041431038c43a4f170b85e58188f4284f130dc52) (s 49 (u 19 21 0x30422087c4109b08280d44aee84805193b81a1bc321a89021028de0a2140410874a11686a2e370620a850351302a1506c52) (s 49 (u 17 21 0x1842421f21098d894b42406322c0d02864944812050b0682828240e8602110e8d8b9f05e7031150a0d8984c52) (s 49 j (u 12 4 0x850c24834862)))))))) (s 40 c (s 49 k (s 49 (u 18 23 0x6042810fa04266912ac41e3b0e02464b00d0ec3269121d04041028ec1421011043a10179246068188a428690b1a44c290a8d452) (s 49 (u 17 25 0x3042821f0700a084cd44ab20f150e030601464b01a49120385ca0402a0d0d051081cd404421d15169a8b908625214590b1a8989452) (s 49 (u 19 22 0x18211043e2084d841406a257741e028c9dc0d0de190d448108146f0510a020843a508b435173ba30370620a850351302a1506c52) (s 49 (u 17 22 0x3084843e42131b129683c0c64581a050c92890240a160d05050481d0c04221d1b173e0bcb4607031150a0d8984c52) (s 49 j (u 12 5 0x850c1e834c60862))))))))))) (s 42 (s 47 (s 26 f (s 26 (s 40 e i) (u 20 23 0x20425043e504264e44a024468041e2fc3806464800342fc324e4485f0402e40a2fc14084042843a4205e46460264283a42c4e44c1042a27452))) (s 26 h (s 26 (s 40 c i) (s 40 c (u 14 10 0x500a050907883080d0c2e8152414516a460))))) (s 26 (u 17 20 0x1821410fa084d14006a250f0e0e8101464b01a4912350a8704042051506a6808843a6a2e290a1a8989452) (s 26 (u 21 21 0x9043e482130250004c8889044a052234810901c8c9200340a6192d9122610a83d40a0a60a0a503b9c8084843a3d22e1b90a1208985b452) (u 24 22 0x48043e48042614544448044a04d4468ee41e0734648ee0340984325b344897685421240a09841413040eed340424043a3c145c8e546037342800945848044c2d9c52)))))))
end _IS166_1
set_option maxHeartbeats 14000000 in
private theorem tree70NqEighthFlat_part1 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rC:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (L5:0≤ -s∨0≤ -1+s)
 (x1:0≤ -4-k+2*o+2*R+2*rA)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (m7:0≤ yy+g-rC)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (pluscut1:0≤ (0)-(R-T))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (bad62:21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf w))))) (.branch 21 (.branch 17 (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m))) (.branch 19 (.branch 18 (.leaf π₀) (.leaf xr)) (.branch 20 (.leaf yr) (.leaf uu)))) (.branch 24 (.branch 22 (.leaf zz) (.branch 23 (.leaf y) (.leaf g₁))) (.branch 26 (.branch 25 (.leaf zd) (.leaf P)) (.branch 27 (.leaf rA) (.leaf rC))))))
  _IS166_1._t
  _IS166_1._p
  ⟨⟨⟨⟨⟨L,⟨F,j⟩⟩,⟨c3,⟨b2,d9⟩⟩⟩,⟨⟨a0,⟨h3,e2⟩⟩,⟨a9,⟨h,Q⟩⟩⟩⟩,⟨⟨⟨p,⟨e7,I⟩⟩,⟨a5,⟨A,c8⟩⟩⟩,⟨⟨a1,⟨G,q⟩⟩,⟨⟨x,r⟩,⟨d3,a8⟩⟩⟩⟩⟩,⟨⟨⟨⟨c1,⟨c,c0⟩⟩,⟨a7,⟨n,b3⟩⟩⟩,⟨⟨E,⟨d8,C⟩⟩,⟨⟨M,Xh⟩,⟨d2,U⟩⟩⟩⟩,⟨⟨⟨v,⟨g4,L5⟩⟩,⟨x1,⟨d7,m7⟩⟩⟩,⟨⟨score62,⟨plusaug20,plusaug23⟩⟩,⟨⟨plusaug24,pluscut1⟩,⟨plusone62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem tree70NqEighthFlat_part2 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (L5:0≤ -s∨0≤ -1+s)
 (x1:0≤ -4-k+2*o+2*R+2*rA)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (m7:0≤ yy+g-rC)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut1:0≤ (0)-(R-T))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (bad62:21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w<0) : False:=by
 rcases v with v|v
 ·exact tree70NqEighthFlat_part0 L F j c3 b2 d9 a0 h3 h Q p e7 a5 c8 a1 G q x r t c1 c c0 a7 n b3 E d8 C M Xh d2 W v g4 L5 x1 d7 U4 old62 score62 plusaug20 plusaug23 plusaug24 pluscross67 pluscut1 plusone62 bad62
 ·exact tree70NqEighthFlat_part1 L F j c3 b2 d9 a0 h3 e2 a9 h Q p e7 I a5 A c8 a1 G q x r d3 a8 c1 c c0 a7 n b3 E d8 C M Xh d2 U v g4 L5 x1 d7 m7 score62 plusaug20 plusaug23 plusaug24 pluscut1 plusone62 bad62
namespace _IS166_2
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def c:=d (a v0 (m 2 v7)) v16
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 30 (b 15 (b 7 (b 3 (b 1 (l (L z0 v7)) (b 2 (l (L z0 (a (g v7) v15))) (l (L z0 (d z1 v15))))) (b 5 (b 4 (l (L z0 v11)) (l (L z0 (d (d z1 v7) v11)))) (b 6 (l (L z0 v3)) (l (L z0 (d v3 v6)))))) (b 11 (b 9 (b 8 (l (L z0 v6)) (l (L z0 (d z1 v6)))) (b 10 (l (L z0 v16)) (l (L z0 (d (a (m 2 v5) (m 4 v14)) v16))))) (b 13 (b 12 (l (L z0 c)) (l (L z0 (a (m (-2) v4) v5)))) (b 14 (l (L z0 (d (a z1 (m 2 v4)) v5))) (l (L z0 (d z1 v22))))))) (b 22 (b 18 (b 16 (l (L z0 v23)) (b 17 (l (L z0 (a (a (a (g v3) (m 2 v5)) v7) v22))) (l (L z0 v24)))) (b 20 (b 19 (l (L z0 v9)) (l (L z0 (a (g v4) v25)))) (b 21 (l (L z0 (a v4 v25))) (l (L z0 (a (a v0 (m 3 v7)) v12)))))) (b 26 (b 24 (b 23 (l (L z0 (a (a z1 (m 4 v12)) v17))) (l (A (L z0 (d (a (a v3 (m 3 v7)) (m 2 v16)) v17)) (L z0 (d (a (d (m 4 v7) v15) (m 4 v16)) v17))))) (b 25 (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v16)))) (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v10) v24)) (L z0 (d (d (g v2) v12) v23))))))) (b 28 (b 27 (l (A (L z0 (a (d (a (d (a v3 v4) v5) v10) v14) (m 2 v23))) (L z0 (a (d (d (a (a (d (a (a (n 2) (m 2 v3)) (m 4 v4)) (m 2 v5)) (m 2 v7)) (m 4 v10)) (m 2 v15)) v16) (m 8 v23))))) (l (A (L z0 (g v14)) (L z0 (a (d (a (d (a v3 (m 2 v4)) v7) v15) v16) (m 4 v23)))))) (b 29 (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v18)))) (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19))))))))) (b 45 (b 37 (b 33 (b 31 (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19)))) (b 32 (l (L z0 (a (d (d (a (d v3 v5) (m 2 v10)) v12) (m 2 v14)) v20))) (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v14) v21))))) (b 35 (b 34 (l (A (L z0 (d v18 v19)) (L z0 v18))) (l (A (L z0 (d v19 v20)) (L z0 (d v19 v21))))) (b 36 (l (L z0 (a z1 v13))) (l (L z0 (a (d (a (d (d (a (a (d (d (m 6 v0) (m 4 v1)) (m 2 v2)) v3) (m 11 v4)) (m 4 v5)) v6) (m 28 v7)) (m 6 v8)) (m 3 v25))))))) (b 41 (b 39 (b 38 (l (L z0 (d z1 v26))) (l (L z0 (d z1 v27)))) (b 40 (l (L z0 (d z1 v28))) (l (A (L z0 (a (a v13 v19) v27)) (L z0 (a (d (a v13 v19) v21) v28)))))) (b 43 (b 42 (l (A (L z0 (g v2)) (L z0 (a (g z1) v2)))) (l (L z0 (a (a (a (d (g (n 4)) v0) (m 2 v5)) (m 2 v10)) (m 2 v26))))) (b 44 (l (A (L z0 (d (g v0) (m 2 v7))) (L z0 (a (a (g (n 2)) v0) (m 2 v7))))) (l (L z0 (d (a v9 v14) v28))))))) (b 52 (b 48 (b 46 (l (A (L z0 (a (a (a (d (g (n 4)) v0) (m 2 v3)) (m 4 v23)) (m 2 v27))) (L z0 (d (d (d v0 (m 2 v3)) (m 4 v23)) (m 2 v27))))) (b 47 (l (L z0 (a (a (d (a (a (a (d (d (d (m 7 v0) (m 3 v1)) (m 6 v2)) v4) (m 2 v5)) (m 24 v7)) (m 3 v25)) (m 2 v10)) (m 2 v11)) (m 2 v13)))) (l (L z0 (a (a (d (a (d (a (d (a (a (d (d (m 12 v0) (m 4 v1)) (m 10 v2)) v3) (m 4 v4)) v6) (m 49 v7)) (m 8 v8)) (m 4 v25)) (m 2 v10)) v12) (m 2 v13)))))) (b 50 (b 49 (l (A (L z0 (d (d (a v3 v15) v7) v16)) (A (L z0 (g v16)) (A (L z0 (d (d (a (a c v6) v15) v7) (n 2))) (L z0 (d z0 (d (a (a c v6) v15) v7))))))) (l (L z0 (d z1 v7)))) (b 51 (l (L z0 (d z1 v8))) (l (A (L z0 (g v8)) (L z0 (d v7 z1))))))) (b 56 (b 54 (b 53 (l (A (L z0 (g v15)) (A (L z0 (g v23)) (L z0 (d (d v5 (m 2 v4)) z1))))) (l (L z0 (a z1 v5)))) (b 55 (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (g v16)) (L z0 (d c z1)))))) (l (A (L z0 (d (d v25 v4) (m 2 v14))) (L z0 (d (d v25 v4) (m 2 v23))))))) (b 58 (b 57 (l (L z0 (d (d v10 v12) (n 16)))) (l (A (L z0 (d (n 8) (a v25 v4))) (L z0 (d (a v25 v4) (n 10)))))) (b 59 (l (A (L z0 (d (a (m 2 v5) (m 4 v14)) (m 3 v16))) (B (L z0 (d (d (d (d (a v5 (m 2 v14)) v16) v7) v3) (m 2 v10))) (L z0 (a (a (a (a (d (g v5) (m 2 v14)) v16) v7) v3) (m 2 v10)))))) (l (T (a (a (d (a (d (a (d (a (a (d (d (m 21 v0) (m 8 v1)) (m 22 v2)) (m 8 v3)) (m 5 v5)) (m 8 v6)) (m 70 v7)) (m 13 v8)) (m 10 v25)) (m 12 v10)) (m 33 v11)) (m 13 v13)) z0))))))))
def e:=u 23 23 0x5200d806e0118044c01b05c0d90503820500dc2c0408ec8800c88801a05c44a1e08190810186021e0284181458c44811901a23810042641c854041178c002802e454
def f:=u 21 24 0x280221d80d87480032446282260760b8a087c1dc2c0523b3700c8b18080844a152060990429480c5043c1520c208198fc0dc204700d0393590a8a00a004454
def h:=u 20 24 0xa8440a03600c0051c4c0282e00c0a0ac3e02c2c06c76800324703407c041144a32c0cd6c062e43c33418488661b06e200727f42a01c5e5185008c54
def i:=u 18 21 0x804415118a85a751302c38210f81476580c8a44a14108541a210417406210f2046235190a06e111c2242a201405454
def j:=u 24 23 0x4080361bac0240844c02a82e27840a02ac2c0584766400320c80340c444a2c040cae840620443c03845c01041800dc6247806c07c4702c842661242a00a430408050062454
def k:=u 19 25 0x200441580423001a2260a4381505c29029021f0ac2c088ed600caa01a2844a2808481032e2032043c2c830d1191403710470540e9790a9a02814454
def o:=u 19 21 0x2804450880a109106233741e1687059028163b370325a89458108a2060cc1a4d80c510f08a3120c64128e06509a021516c54
def q:=u 12 2 0xc6486c
def _p:IntSum67.Proof:=(s 25 (s 33 (s 40 (u 21 20 0xae232d1130308905a4385a20503f1da4a0645344a5a0211910305482c97c062d60c0e7190b68e0534262da150390c1680a029c54) (u 22 22 0x5d9082ec4405d907078c486510e00f4145d90283a476fb40c81e43aca010954c0c03d0492a406bb11630441801d1903a4700dd0a80345ebb0140cec28)) (s 40 (s 34 (u 22 21 0xb40441b5001134462d1130194482bf0e21340a2d10f823476b400c91344a57c108ff40c715018b443c4c51916f47044d09a2342a2d014089c54) (u 19 20 0xa00894110282122f4008288c930e24a0505476dc0650512a48212840c2680ca10f20a32654703284d950a8ca1420c54)) (u 21 21 0x104440822121e90020889c07c484aa1c4a9028288eda9032822254a810931818404064121e35d192c88e082426b22154101405f85082454))) (s 25 (s 40 (s 33 (u 22 21 0x11c4462ad13019448b4108855c382ad02823476b400c91344a2ac108ff40c43905b2d4063ed189314645bd1c1134265bd0a85a4302ac14089c54) (s 34 (u 21 21 0x5a0442e2231691300b891294222d2051690f81c8ed290322e2251ab0339c80c5a43c2fa31255191b28e05c42699a151681403f8502e454) (u 19 21 0x50044a0881410920a236e4221d870750282a3b6e032828947410942066b406508784d18a0a327b4703284ded0a8ca1420c54))) (u 21 20 0x4e2202710913889c04c487fa110311d9fe0641c44a2de066310189c8784e41801a31205190648d4ef47077a15270140d58500e454)) (s 40 (s 23 (s 34 (s 33 (u 19 24 0x40088d1132c20f0a4385105c2f029021f28c2c088ed600c8722514042408194505ae2032043c0c8300f189a2322a4701c84cd0140d21407454) (u 18 24 0x301107c4631132141e1d0e1002e29028c43e410b01c76840c8f44a38108c40c1f06a041657018c43c1d1893c644d1c0f426301407c54)) (s 33 (u 21 25 0x1380449c2204e1091a08996041e4221c2960b81c8282ac0a52e160411dac0064e244a840212010327a82c8043c0520c02b189a08c93647023213340140b485071454) o)) (s 34 (s 55 (s 58 (u 21 22 0x9008822c0215223161131b883c2282e2c2051210f8458580a4766e019141030648354a4062821e087189048c86406e1c2380b81d1a485458050) (s 26 (u 20 24 0xc04403c023444c0382e1640a0c43e03c2c04476580322c0341c44a2040c844062043c024180ac62344640c06e0c4700e0741c4266242a340500e454) (u 23 24 0xf00884130090422602882e2c08141e10f8146160284766e00641b80d04a22514040ca5080c5010f00a20c00bc624108c83f01b82623803407412884ce490a90402804a454))) (s 27 (s 26 e (s 54 q (s 54 j (s 58 (u 21 23 0x1201119006c22c0215223161131b883c2282e2c2051210f8458580a4766e019141030648354a4062821e087189048c8384701703a191099a485458050) (u 23 24 0xf00887e00d88260120844c05105c5810283c21f028c2c0508ecdc00c83701a09444a2808194a1018a021e0144180178c48211902623803407432084ce490a90402804a454))))) (s 54 q (s 54 (s 58 (u 21 23 0x170110c806c344001f2231111303b05c5c43e0ee160291d9b806446c04182060810429480c5043c1920c2081b0b40dc104700303a029099a485444050) (s 26 (s 33 k (s 51 (s 57 f h) (s 45 i (u 18 25 0x30440d008685a0b0e0302e25028343e0d0b01476580ca2034291285042210317406210f0c41858198d06c281b84470301d1142a341405454)))) (s 52 (u 23 24 0x1200887100d86c20027044c07705c2410f81de160304768400640680d00e22510840c0f08218c1018c021e1084182a90d09c01b0f003703c4701e00eaff90a93802800e454) (s 52 (u 19 23 0x1e110c81b0d400418980e0b83e1f03c2c058ecdc0c80c1a12c04188182104296031443c1f8301c1a104361906e088e0321d5a61520850) (u 23 24 0x1200887100d86c20027044c07705c2410f81de160304768400640680d0aa60201c44a2108181e10431820318043c2100d09c01b0f003703c4701e00eaff90a93802800e454))))) (s 54 (s 33 (u 19 22 0x941b014025489803120aa1c1382e2f8144f0b0223b25032540846b031820316418738c42519254361286e5c8e0151782a182a050) (u 25 24 0xe80220a140d870f804246c460e822611830e0c1905c80c40a0e821f18330b00b58ec53d0322ebe0423041085268181d043c0e260c0a43192b5a0d826b86e8b323800670980828bc1d0050)) (s 58 (u 19 23 0x5c110c81b0d4001f88c45130a4171743e298580b1d9b81904c04188182104296031443c1983083191a4361686e088e0061d0161311050) (s 26 (s 33 k (s 48 (s 51 (s 57 f h) (s 45 i (u 21 24 0x182230a016a3883c4c4382741713b0b0188ec7c03289e02101129300840441a29208171018508796206016232268199988e02807520213039178a00a020454))) (s 48 (u 26 23 0x29c83622a30080c94461d011308cd4382d140b929dc0a2d150b00b147629c80c8c63408466810850e40c0e810f0375418b85e18052d4648c711c03a00750a7309807a45e1d00140265c28) (s 51 (s 57 f h) (s 45 i (s 48 (u 19 25 0x60441a0b4150e074170643e1d858091d9601944034078085112850212240c5c80c410f0c20c12060348c8e019880361406e108e0601d0d0280a454) (u 12 4 0xc02c0e86086c))))))) (u 22 24 0x120110e20361b10013844c2760b84843e2770b0184768400c80d0340ab0100e44a2110303c410c61018c043c211061384647fc1b0f006e0791c0780754e014007454)))))))) (s 54 q (s 33 (s 27 (s 54 (s 26 e j) (s 54 (u 19 23 0x400d886012844c3883c310e084172840a21858111d8e019180423481951018421e0c4187f8c41119210362c4701084c19179402808428) (s 26 e (u 21 23 0x2500d8e78040fc004a2260ee0b8b88143bc2c0623b3800c8380681e44a2e206631018948780c4183e23236c1b0248e0684260222f00d0c1280a00f454)))) (u 20 25 0xd80442c036d8440d8424104003c4462c44c424381082e1641410c2c08476b00321bc049044a840424040c4043c04418684644047050426ae42a2c05048454)) o)))) (s 33 (s 23 (s 27 (u 24 23 0xd600366b044056a41e29543817402e2f6c1417442c0c647656a03252a04245c40c00ec12174410c944066b04580c343c14f45c14041870e4640c647006045e6b005024f428) (s 54 q (s 41 (u 23 23 0x77b081dea201dec1ca120a42751210661c00382e02e82876d02801e1604a47605c875064108d86060104122b080cef5161f320c04a47007385400b179de828103428) (s 43 (u 20 24 0x1342013036394401341c3a0522ec3809414094764c032134041243a988565d0424840c1c41233406394581e45c044182846275464094705542a39050) (s 58 (u 24 26 0x84c201690364e44404e4424084c1c4e444e08a43816b82e16bc2c0704765a403216940433f0561140420ca40c09f416250410c484061e843c39941828046407047004507406645e4e40502c8428) (u 22 25 0x1d4440751091d444e1191228c41e3890e0e282e38b0b024476a300c8ea44a710108d9c0c38d05800c104710180843c7310615bc620c1190fe4703881d1d40502590a075454)))))) (s 27 (s 58 (u 25 23 0x6b000d9ac08802e840256a20f14a90e05d005c313c1417421606311d95a8064a540425d020664a1019ac08b018643c14f22e0a01061c388c818c47016cc3a0301179ac00a049e428) (u 21 24 0x8601b1e110025804aa41e09417129028258580a47655019109128968181e41aa52031e1160788784bc622d2321711c0940e8504265ba15015178f00a021454)) (s 54 q (s 54 (s 58 (u 24 26 0x79c2010f836405440405424079c1c40544e0f74380a082e0a0c2c06b47643e03206f4041ee042294c0c0964108e040610bc3c087c5c217c1840306c06b47007b8741f9c2a02dc5e4050501e1c28) (u 25 26 0x32206cc20440610212308113896287019082e19020506430b02908ec64403200060221b91292c408482b40cb93203057d0f005e8b83ac41889c23108f11c09620e83ef426014a1508551798400a0437454)) (s 54 (s 41 (u 23 24 0x3bd840ef510001e011dec1ca120a42751210661c00382e02e82877b02801e1604a47605c875064108d86060094122b080cef5161f320c04a47007385400b179de828103428) (u 21 24 0x312101880da4c880094023120e1e8149268706b02e35a160911db1006526042902066a901a4c8b05745c3420c0a518ba88c97286c122380370c24c0a063428)) (u 24 26 0x83c200d703639e440070c02380424083c1c38044e1a041e00f43814782e147c2c04e4764fc03201e0421f0c0c053c109d240601e4581c043c25d41829646444706c04e47002c45e39e05025c428)))))) (u 19 22 0x1e2203c4247889d55078961c2540a0a8ed540ca3225250424b8183d06ada031e43c5e8c4b51904a3828426b78540b179e02823454)))))
end _IS166_2
set_option maxHeartbeats 14000000 in
private theorem tree70NqEighthFlat_part3 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (L5:0≤ -s∨0≤ -1+s)
 (x1:0≤ -4-k+2*o+2*R+2*rA)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (m7:0≤ yy+g-rC)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut1:0≤ (R-T)-(16))
 (pluseq67b34:0≤ 8-(P+d)∨0≤ (P+d)-(10))
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf w))))) (.branch 21 (.branch 17 (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m))) (.branch 19 (.branch 18 (.leaf π₀) (.leaf xr)) (.branch 20 (.leaf yr) (.leaf uu)))) (.branch 25 (.branch 23 (.branch 22 (.leaf zz) (.leaf y)) (.branch 24 (.leaf g₁) (.leaf zd))) (.branch 27 (.branch 26 (.leaf P) (.leaf rA)) (.branch 28 (.leaf rB) (.leaf rC))))))
  _IS166_2._t
  _IS166_2._p
  ⟨⟨⟨⟨⟨L,⟨F,c2⟩⟩,⟨⟨j,c3⟩,⟨b2,d9⟩⟩⟩,⟨⟨⟨a0,h3⟩,⟨e2,a9⟩⟩,⟨⟨h,p⟩,⟨e7,I⟩⟩⟩⟩,⟨⟨⟨a5,⟨A,a1⟩⟩,⟨⟨G,q⟩,⟨x,r⟩⟩⟩,⟨⟨⟨b8,a8⟩,⟨t,c⟩⟩,⟨⟨c0,D⟩,⟨a7,c4⟩⟩⟩⟩⟩,⟨⟨⟨⟨n,⟨b3,E⟩⟩,⟨⟨d8,C⟩,⟨M,Xh⟩⟩⟩,⟨⟨⟨d2,W⟩,⟨U,v⟩⟩,⟨⟨L5,x1⟩,⟨d7,m7⟩⟩⟩⟩,⟨⟨⟨U4,⟨old62,score62⟩⟩,⟨⟨plusadv12,plusaug20⟩,⟨plusaug23,plusaug24⟩⟩⟩,⟨⟨⟨plusaug41,plusaug8⟩,⟨plusboost63,pluscross67⟩⟩,⟨⟨pluscut1,pluseq67b34⟩,⟨pluspolar62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem tree70NqEighthFlat_part4 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (L5:0≤ -s∨0≤ -1+s)
 (x1:0≤ -4-k+2*o+2*R+2*rA)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (m7:0≤ yy+g-rC)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut1:0≤ (0)-(R-T)∨0≤ (R-T)-(16))
 (pluseq67b34:0≤ 8-(P+d)∨0≤ (P+d)-(10))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w<0) : False:=by
 rcases pluscut1 with pluscut1|pluscut1
 ·exact tree70NqEighthFlat_part2 L F j c3 b2 d9 a0 h3 e2 a9 h Q p e7 I a5 A c8 a1 G q x r d3 a8 t c1 c c0 a7 n b3 E d8 C M Xh d2 W U v g4 L5 x1 d7 m7 U4 old62 score62 plusaug20 plusaug23 plusaug24 pluscross67 pluscut1 plusone62 bad62
 ·exact tree70NqEighthFlat_part3 L F c2 j c3 b2 d9 a0 h3 e2 a9 h p e7 I a5 A a1 G q x r b8 a8 t c c0 D a7 c4 n b3 E d8 C M Xh d2 W U v L5 x1 d7 m7 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug8 plusboost63 pluscross67 pluscut1 pluseq67b34 pluspolar62 bad62
namespace _IS166_3
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 28 (b 14 (b 7 (b 3 (b 1 (l (L z0 v7)) (b 2 (l (L z0 (a (g v7) v15))) (l (L z0 v11)))) (b 5 (b 4 (l (L z0 (d (d z1 v7) v11))) (l (L z0 v3))) (b 6 (l (L z0 (d v3 v6))) (l (L z0 (d z1 v6)))))) (b 10 (b 8 (l (L z0 v16)) (b 9 (l (L z0 (d (a (m 2 v5) (m 4 v14)) v16))) (l (L z0 (d (a v0 (m 2 v7)) v16))))) (b 12 (b 11 (l (L z0 (a v0 (m 2 v7)))) (l (L z0 (a (m (-2) v4) v5)))) (b 13 (l (L z0 (d (a z1 (m 2 v4)) v5))) (l (L z0 (d z1 v22))))))) (b 21 (b 17 (b 15 (l (L z0 v23)) (b 16 (l (L z0 (a (a (a (g v3) (m 2 v5)) v7) v22))) (l (L z0 v24)))) (b 19 (b 18 (l (L z0 v9)) (l (L z0 (a (g v4) v25)))) (b 20 (l (L z0 (a v4 v25))) (l (L z0 (a (a v0 (m 3 v7)) v12)))))) (b 24 (b 22 (l (L z0 (a (d (a z1 (m 4 v10)) v15) v17))) (b 23 (l (L z0 (a (a z1 (m 4 v12)) v17))) (l (L z0 (d (a (a v3 (m 3 v7)) (m 2 v16)) v17))))) (b 26 (b 25 (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v16)))) (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v16)))) (b 27 (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v10) v24)) (L z0 (d (d (g v2) v12) v23))))) (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v18))))))))) (b 42 (b 35 (b 31 (b 29 (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19)))) (b 30 (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19)))) (l (L z0 (a (d (d (a (d v3 v5) (m 2 v10)) v12) (m 2 v14)) v20))))) (b 33 (b 32 (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v14) v21))) (l (A (L z0 (d v18 v19)) (L z0 v18)))) (b 34 (l (A (L z0 (d v19 v20)) (L z0 (d v19 v21)))) (l (L z0 (a z1 v13)))))) (b 38 (b 36 (l (L z0 (a (d (a (d (d (a (a (d (d (m 6 v0) (m 4 v1)) (m 2 v2)) v3) (m 11 v4)) (m 4 v5)) v6) (m 28 v7)) (m 6 v8)) (m 3 v25)))) (b 37 (l (L z0 (a v13 v26))) (l (L z0 (d z1 v27))))) (b 40 (b 39 (l (L z0 (a (a v13 v19) v27))) (l (A (L z0 (a (g v3) v6)) (L z0 (d (a (g (n 2)) v3) v6))))) (b 41 (l (A (L z0 (g v2)) (L z0 (a (g z1) v2)))) (l (A (L z0 (d (g z1) v13)) (L z0 v13))))))) (b 49 (b 45 (b 43 (l (L z0 (d (d (d v0 (m 2 v5)) (m 2 v10)) (m 2 v26)))) (b 44 (l (A (L z0 (d (g v0) (m 2 v7))) (L z0 (a (a (g (n 2)) v0) (m 2 v7))))) (l (L z0 (a (a (a (d (g (n 4)) v0) (m 2 v3)) (m 4 v23)) (m 2 v27)))))) (b 47 (b 46 (l (L z0 (a (a (d (a (a (a (d (d (d (m 7 v0) (m 3 v1)) (m 6 v2)) v4) (m 2 v5)) (m 24 v7)) (m 3 v25)) (m 2 v10)) (m 2 v11)) (m 2 v13)))) (l (L z0 (a (a (d (a (d (a (d (a (a (d (d (m 12 v0) (m 4 v1)) (m 10 v2)) v3) (m 4 v4)) v6) (m 49 v7)) (m 8 v8)) (m 4 v25)) (m 2 v10)) v12) (m 2 v13))))) (b 48 (l (L z0 (d z1 v7))) (l (L z0 (d z1 v8)))))) (b 53 (b 51 (b 50 (l (A (L z0 (g v8)) (L z0 (d v7 z1)))) (l (A (L z0 (a (g v18) (g z1))) (L z0 (d v18 z0))))) (b 52 (l (L z0 (a z1 v5))) (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (g v16)) (L z0 (d (d (a v0 (m 2 v7)) v16) z1)))))))) (b 55 (b 54 (l (A (L z0 (d (d v25 v4) (m 2 v14))) (L z0 (d (d v25 v4) (m 2 v23))))) (l (A (L z0 (d z0 (d v10 v12))) (L z0 (d (d v10 v12) (n 16)))))) (b 56 (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (d v3 (n 2))) (A (L z0 (g v3)) (A (L z0 (a v0 z1)) (A (L z0 (d (g v0) (n 3))) (L z0 v10)))))))) (l (T (a (a (d (a (d (a (d (a (a (d (d (m 21 v0) (m 8 v1)) (m 22 v2)) (m 8 v3)) (m 5 v5)) (m 8 v6)) (m 70 v7)) (m 13 v8)) (m 10 v25)) (m 12 v10)) (m 33 v11)) (m 13 v13)) z0))))))))
def c:=u 13 3 0x30528bc86e
def e:=u 13 3 0x215a0c486e
def f:=u 12 3 0x84ec0c86e
def h:=u 12 2 0xc6086e
def i:=u 12 2 0x850834
def _p:IntSum67.Proof:=(s 43 (s 41 (u 14 8 0x507941a30ca4486158c128149454) (s 49 (s 40 (s 50 (s 54 (s 33 (u 17 17 0xa042920040141c8282c10521e051c108142c0efa02150e828b4341658293418940d87426) (s 32 (u 21 21 0x3541e6a0213510f9a88443541a1f2000e01400a88c78c3624e080491c0528709d8569302022d0289381c024041ba2d1f0149980c435064) (u 12 2 0x840864))) (u 22 17 0x7b41e1ed068a10501ed0201f4703d9120668563af02b7b404109168174164bc1881f06c04b0a00cc5c0f90987b454)) (u 20 15 0x2e4003f05000c4615436224080a470044324fc0a04412c24041a45a4e0527f0622a06414c26)) (s 26 i (s 26 (u 18 15 0x80500f0516420091c16034090c8c40a0f048440ce1010545a40149a062030c05426) (s 54 (u 18 15 0x405007051241c091c12034410281c12e1010545a40149a062381b04428030c05426) (u 20 21 0x10c1e10c1a034580644a1841c0ac2e0ac2c06470240342e4481b0563040a0241815412a64041045a4e0620d4660606c0c42617454))))) (s 54 (s 40 (s 33 (u 17 16 0x30212c14158281c10321e031c088150c041a1d0b058d0a46c606031181b018605426) (u 17 17 0x6042321f1908960a0941406381102838250c041a1d0b058d0a46c6060310d19818605426)) (s 26 i (s 26 (s 55 h (s 55 (u 18 13 0x5c14390802470380d1040a0704b840415169005210189a06e030c05426) (s 55 (s 39 f (u 21 17 0x2c1e0160d05b0500188c3f420052380fc0d00a8904f84e8b202069168920a47f4600743100a1b82984c02c54)) (s 55 (u 14 8 0x814242080d0c322158c12517906e) (s 55 e (s 55 c (u 12 4 0x850c2083486e))))))) (s 55 h (s 55 (u 18 14 0x17050e41c091c0e034410281c12e1010545a401484062381b1a06e030c05426) (s 55 (s 39 f (u 19 18 0x220f0441a018285d070223817034108907e13b82020a45a2e0a4c118098360406e0785003170421304454)) (s 55 (u 14 9 0x2050907203430c8856304945e81b106e) (s 55 e (s 55 c (u 12 5 0x850c1c83486c86e)))))))))) (s 32 (u 22 20 0x5e1128fe43615b0b82141048702056c2c0c11c042438a10159fc0404c90288c4127710102e45a25105b31c5e6a01b04e45c5e11301e426) (u 14 10 0x30d8c2e3020c2c90198564101412618a06c))))) (s 54 (s 26 (s 53 (u 21 17 0x624001fa220d91281088c13c101b2040251c16c0688d056202054a5010368740b41622a301081a80d8603644c) (u 19 19 0x89079120d03c441a8b0691281a2308408078e11c0d1522417856328146104b9e0203c16378c0681a8421815454)) (s 26 (s 33 (s 49 (u 21 21 0x2841e4c0210a1068aa8009c44402a233f90804c8209843c062383f80d083864c28560de0916d033188084c43a3f0312601b0a084819426) (u 20 21 0xf41e620420f41a5e4449242018c106243c084709203427c32760560f4124040cfe4043143a0545a68460500626206c1e42423426)) (s 49 (u 18 20 0x1b0790042410f904221b0688c00351116420051c160341b0c8e856070286c121b0321404210e8d062150905426) (u 18 20 0x150790042410f9042215068d444590801470580d06c323a1586c12210321404210e8341635180a062090908426))) (s 52 (u 12 2 0xc60868) (s 52 (u 17 17 0xb444162c15128c8381470801a070c8f0ac941242067d01028b434166834401b058607426) (s 52 (u 20 21 0x341e0a4020341a344440cc581944a2641c0a42e04470580340a42a608562040c844040e41634460440685806c064241043022426) (u 18 19 0x241e09068d4440b160544a310701470580d02c3224158840c85010141635180e868581b04424110c06426)))))) (s 26 (u 19 19 0x350786a0d03c000888c030b8660400c2c048e0900d0d22404056188140504a12021a416048c0081b042130d454) (s 26 (u 21 20 0xf60f07b068e5888074468da100b70b85b8580dc708d81a0f5120ac814d341207a066f7010bf82c85c605b0360a10c0e484c1ec54) (s 33 (u 19 24 0xa83c401082a0d0245828894910709e171043c27858091c1601a0a4481b8149d04816064240420874290580e2f1a460240d841130a21305454) (u 19 24 0x2f83c80109021f204222f83429160a2250441c2785c4f0b012382c034348909d0488206424042087415058a22f1a460440d8150907a130d454))))))
end _IS166_3
set_option maxHeartbeats 14000000 in
private theorem tree70NqEighthFlat_part5 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (c6:0≤ w+rA)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (L5:0≤ -s∨0≤ -1+s)
 (p4:0≤ -1-w∨0≤ w)
 (x1:0≤ k-2*o-2*R-2*rA)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug58:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut1:0≤ (0)-(R-T)∨0≤ (R-T)-(16))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (bad62:21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf w))))) (.branch 21 (.branch 17 (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m))) (.branch 19 (.branch 18 (.leaf π₀) (.leaf xr)) (.branch 20 (.leaf yr) (.leaf uu)))) (.branch 24 (.branch 22 (.leaf zz) (.branch 23 (.leaf y) (.leaf g₁))) (.branch 26 (.branch 25 (.leaf zd) (.leaf P)) (.branch 27 (.leaf rA) (.leaf rB))))))
  _IS166_3._t
  _IS166_3._p
  ⟨⟨⟨⟨⟨L,⟨F,j⟩⟩,⟨⟨c3,b2⟩,⟨d9,h3⟩⟩⟩,⟨⟨e2,⟨a9,h⟩⟩,⟨⟨Q,p⟩,⟨e7,I⟩⟩⟩⟩,⟨⟨⟨a5,⟨A,a1⟩⟩,⟨⟨G,q⟩,⟨x,r⟩⟩⟩,⟨⟨d3,⟨b8,a8⟩⟩,⟨⟨t,c1⟩,⟨c,a7⟩⟩⟩⟩⟩,⟨⟨⟨⟨c4,⟨n,b3⟩⟩,⟨⟨E,d8⟩,⟨C,M⟩⟩⟩,⟨⟨Xh,⟨c6,W⟩⟩,⟨⟨v,g4⟩,⟨L5,p4⟩⟩⟩⟩,⟨⟨⟨x1,⟨d7,U4⟩⟩,⟨⟨old62,score62⟩,⟨plusaug20,plusaug23⟩⟩⟩,⟨⟨⟨plusaug24,plusaug58⟩,⟨plusaug8,plusboost63⟩⟩,⟨⟨pluscross67,pluscut1⟩,⟨plusone62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
namespace _IS166_4
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 32 (b 16 (b 8 (b 4 (b 2 (b 1 (l (L z0 v7)) (l (L z0 (a (g v7) v15)))) (b 3 (l (L z0 (d z1 v15))) (l (L z0 v11)))) (b 6 (b 5 (l (L z0 (d (d z1 v7) v11))) (l (L z0 v3))) (b 7 (l (L z0 (d v3 v6))) (l (L z0 v6))))) (b 12 (b 10 (b 9 (l (L z0 (d z1 v6))) (l (L z0 v16))) (b 11 (l (L z0 (d (a (m 2 v5) (m 4 v14)) v16))) (l (L z0 (d (a v0 (m 2 v7)) v16))))) (b 14 (b 13 (l (L z0 (a v0 (m 2 v7)))) (l (L z0 (a (m (-2) v4) v5)))) (b 15 (l (L z0 (d (a z1 (m 2 v4)) v5))) (l (L z0 (d z1 v22))))))) (b 24 (b 20 (b 18 (b 17 (l (L z0 v23)) (l (L z0 (a (a (a (g v3) (m 2 v5)) v7) v22)))) (b 19 (l (L z0 v14)) (l (L z0 v24)))) (b 22 (b 21 (l (L z0 v9)) (l (L z0 (a (g v4) v25)))) (b 23 (l (L z0 (a v4 v25))) (l (L z0 (a (a v0 (m 3 v7)) v12)))))) (b 28 (b 26 (b 25 (l (L z0 (a (d (a z1 (m 4 v10)) v15) v17))) (l (L z0 (a (a z1 (m 4 v12)) v17)))) (b 27 (l (L z0 (d (a (a v3 (m 3 v7)) (m 2 v16)) v17))) (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v16)))))) (b 30 (b 29 (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v16))) (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v10) v24)) (L z0 (d (d (g v2) v12) v23)))))) (b 31 (l (A (L z0 (g v14)) (L z0 (a (d (a (d (a v3 (m 2 v4)) v7) v15) v16) (m 4 v23))))) (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v18))))))))) (b 48 (b 40 (b 36 (b 34 (b 33 (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19)))) (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19))))) (b 35 (l (L z0 (a (d (d (a (d v3 v5) (m 2 v10)) v12) (m 2 v14)) v20))) (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v14) v21))))) (b 38 (b 37 (l (A (L z0 (d v18 v19)) (L z0 v18))) (l (A (L z0 (d v19 v20)) (L z0 (d v19 v21))))) (b 39 (l (L z0 (a z1 v13))) (l (L z0 (a (d (a (d (d (a (a (d (d (m 6 v0) (m 4 v1)) (m 2 v2)) v3) (m 11 v4)) (m 4 v5)) v6) (m 28 v7)) (m 6 v8)) (m 3 v25))))))) (b 44 (b 42 (b 41 (l (L z0 (a v13 v26))) (l (L z0 (d z1 v27)))) (b 43 (l (L z0 (d z1 v28))) (l (L z0 (a (d (a v13 v19) v21) v28))))) (b 46 (b 45 (l (A (L z0 (a (g v3) v6)) (L z0 (d (a (g (n 2)) v3) v6)))) (l (A (L z0 (g v2)) (L z0 (a (g z1) v2))))) (b 47 (l (A (L z0 (d (g z1) v13)) (L z0 v13))) (l (L z0 (d (d (d v0 (m 2 v5)) (m 2 v10)) (m 2 v26)))))))) (b 56 (b 52 (b 50 (b 49 (l (A (L z0 (d (g v0) (m 2 v7))) (L z0 (a (a (g (n 2)) v0) (m 2 v7))))) (l (L z0 (d (a v9 v14) v28)))) (b 51 (l (L z0 (a (a (a (d (g (n 4)) v0) (m 2 v3)) (m 4 v23)) (m 2 v27)))) (l (L z0 (a (a (d (a (a (a (d (d (d (m 7 v0) (m 3 v1)) (m 6 v2)) v4) (m 2 v5)) (m 24 v7)) (m 3 v25)) (m 2 v10)) (m 2 v11)) (m 2 v13)))))) (b 54 (b 53 (l (L z0 (a (a (d (a (d (a (d (a (a (d (d (m 12 v0) (m 4 v1)) (m 10 v2)) v3) (m 4 v4)) v6) (m 49 v7)) (m 8 v8)) (m 4 v25)) (m 2 v10)) v12) (m 2 v13)))) (l (L z0 (d z1 v7)))) (b 55 (l (L z0 (d z1 v8))) (l (A (L z0 (g v8)) (L z0 (d v7 z1))))))) (b 60 (b 58 (b 57 (l (A (L z0 (g v15)) (A (L z0 (g v23)) (L z0 (d (d v5 (m 2 v4)) z1))))) (l (A (L z0 (a (g v18) (g z1))) (L z0 (d v18 z0))))) (b 59 (l (L z0 (a z1 v5))) (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (g v16)) (L z0 (d (d (a v0 (m 2 v7)) v16) z1)))))))) (b 62 (b 61 (l (A (L z0 (d (d v25 v4) (m 2 v14))) (L z0 (d (d v25 v4) (m 2 v23))))) (l (A (L z0 (d z0 (d v10 v12))) (L z0 (d (d v10 v12) (n 16)))))) (b 63 (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (d v3 (n 2))) (A (L z0 (g v3)) (A (L z0 (a v0 z1)) (A (L z0 (d (g v0) (n 3))) (L z0 v10)))))))) (l (T (a (a (d (a (d (a (d (a (a (d (d (m 21 v0) (m 8 v1)) (m 22 v2)) (m 8 v3)) (m 5 v5)) (m 8 v6)) (m 70 v7)) (m 13 v8)) (m 10 v25)) (m 12 v10)) (m 33 v11)) (m 13 v13)) z0))))))))
def c:=u 14 8 0x508941e30e24506180c16817145e
def e:=u 12 2 0x85a83a
def f:=u 20 18 0x4c2204c1e0bc1804c0e2e4200847e2e03a0945043858e0406144663505c6046c0386e2d07a014681042c04c5e
def h:=u 14 9 0x205a319145280e8c38305a46a81ea07c
def i:=u 18 15 0x805a0f0616426091f9603a090e0c40c0f0584410e1018546640171a06e030d8542c
def j:=u 18 15 0x405a070612420091f9203a410301c16e1018546640171a06e381e8442e030d8542c
def k:=u 13 3 0x30628d487c
def o:=u 18 14 0x17060e420091f8e03a410301c16e1018546640170406e381e9a07c030d8542c
def q:=u 12 3 0x858c1087c
def r:=u 18 13 0x5c1839098247e380e9040c0705b840615199005c101b9a07c030d8542c
def t:=u 12 2 0xc6c87c
def w:=u 12 5 0x85ac2083a87a87c
def x:=u 13 3 0x21820dc87c
def y:=u 14 8 0x816a42680e8c382180c1651a907c
def z:=u 12 4 0x85ac2683a87c
def _p:IntSum67.Proof:=(s 55 (s 45 (s 48 (s 46 c (s 61 (s 37 (u 17 17 0xa04a920040169c8302c145222051f908182c12fa031510828cc341a582e341b940f4742c) (s 57 (s 36 (u 21 21 0x354226a025351119a88503541e1f2000e01680a89c78c3e24e0a0491f8528809d8609302422d03093824024061ba331f0171980dc35072) (u 12 2 0x848872)) (u 20 15 0x2e4003f05a00c4e1543e2240a0a47e044384fc0c04416c24061a4664e05c7f06e2a07214c2c))) (u 22 17 0x7b4221ed078a105a1ed0281f47e3d9140668603af0337b4061091981741a4bc1b81f07a04b0b80cc680f90b07b45e))) (u 18 19 0x342231118c4280d079140054168144c311500c4e0d028147e481807c0c8501864421d068a06e311588c2c)) (s 60 (s 48 (s 61 (s 29 e (s 29 (s 46 c i) (s 46 c j))) (s 36 (u 17 18 0x487c14140a3f09100e8a0a86020241d03028255406123305068c8d4506e3a3a041e828d03c5e) (u 14 10 0x7000c3e30d0c0a30ca4086181048505a07a))) (s 29 e (s 29 (u 20 21 0x24422484462441e0e4001344c0544e9042609c140747e9003a214385d8601540c17c161e410e740648462244423d06e3707848456) (u 22 23 0x684223411186841e0171900b4520191393e4201550d0554320411f95403a0110e0838601e9030ae416841018d04621a11081a46a2b01b8680783411582642c)))) (s 48 (s 46 c (s 29 e (s 29 i (s 61 j (u 20 21 0x10c2210c1e0346406452184200ac340ac320647e2403a2e4501b0603040c0241c15416a6406104664e06e0d4740607a0c42c1745e))))) (s 29 e (s 29 (u 25 23 0x99d088a3488c51a428133a0f03bd130a348a8120c64120a2900711391d884c08747e47601d08850e0d170c022141620e208425501851a88406946631983709041e0a348ac17642c) (s 61 (u 20 23 0xa42228446284280a41e1b44c2845411c64234520c4200747e5203a0fc38410600fc1638410cf406144420c4660b41a5b06e5207a284562242c) (u 19 24 0x17844b911972140bc1e5c8a81f1907a2928420258684b0c8223f4603a430c0290312a0b16410fc80c5d1081a330e41a680dc101e9722b1f42c))))))) (s 45 (s 30 (u 19 17 0x3403c580b4470606a0a0247e01870691407a060bc160282109018520d1a46c620dc210d8a2160d45e) (s 56 (u 12 3 0xc0286e870) (s 56 (u 19 19 0x25088401e0941e580b433060123f00c381080869140820610c168480c49068d2363006e400e0210d8a2160d45e) (u 19 17 0x14220283c90168260c0444e048fc030e0d2280c40c0182d0901812361006e340e0611d042160d45e)))) (s 37 (s 29 e (s 29 (s 44 (s 61 (s 48 (s 62 t (s 62 (s 46 c r) (s 62 q (s 62 y (s 62 x (s 62 k z)))))) (u 18 19 0x1004a351316426110510444051f9603a1b0e12860141602c1635042140621108541a351b0f06e401e8a42c)) (u 20 23 0x742234446344280741e3d05a3445401c4e9242625c3425c320447e9203a4b4161ec10844061a4421a41a1fc6a2b46c0c4749607a3445623c2c)) (u 20 26 0xd4220404a0444606c020d41e2644c06c0e3842606c34044440847e3803a1645006c30468580d416e04060446204442144666846c1006e0442e044561442c0b45e)) (s 30 (s 61 (s 44 (s 62 t (s 62 (u 18 21 0x2003c09118e4201f050247e380e8443839140840c0f0488410e10182462051085466301b8e07a681f02456150b0745e) (s 62 q (s 62 h (s 62 (u 18 21 0x304a900f0d446590806c140d110147e580e86c3814160d41085018d46221108d46ce41b9907a541f0542a35158542c) (s 62 k w)))))) (u 22 25 0x1ec225d80f08244607b0081ec1e4190801ec340f50501647e4180e85245007b0c0b0058a3101882462105108254664791b04a86e1901e82442a2890b8824561250b02945e)) (u 25 23 0x35800f030c88c56a4200ba21a0bdb0502e88640c647e2b501d14a91408b881800ec120ba2085ba101830c8c40c34420a7a330501068e1c8d80c607a030234061915849e85829545e)) (s 46 (s 48 c (s 59 (u 12 2 0xc6c876) (s 59 (u 20 26 0x44220404a1b83c434463f4280441e06c4c3f4541cc34044441cc3206c7e6e03a1bc04448601dc1634410cbc060446223c4205c663141a4106e548764345630c2c) (s 59 (u 19 26 0x62111004a2088c31078122603c640e8a4790807a1a104441e864091f9601d08450530c019030520842406208c441108520d1a46c3c0ec41158a2160445e) (u 19 26 0x36110c04a1607891118c21406c1e0689861150b21013c34188884f0c81a3f4203a168088c180c20863406188c461108d20d2746c3c0dc701d9222b1e42c))))) (s 61 (s 44 (s 62 t (s 62 o (s 62 q (s 62 h (s 62 (u 18 19 0x1004a59080441441110147e580e86c38141602c1635042140621108541a34170d46cd01ba607a4a1f0a42c) (s 62 k w)))))) f) (s 48 (u 20 20 0x174221703c1741e2605a0947e5c03a1740445450728604840c17412f9406184661441a1446a7546c0907a6542e1242c22c5e) (u 19 24 0x8844460f172232e4280883cb9150961a12c32088fd180e88e022b8602782c81043f20317442068cc75069a2362806e080f40b0a9722b1cc2c))))))) (s 48 (s 46 c (s 61 (s 29 e (s 29 (s 62 t (s 62 r (s 62 (s 44 q (u 21 17 0x2c220160f05b0600189c3f4260523f0fc0e80a8a04f8588b203069198920b87f46c0743700a1f02985802c5e)) (s 62 y (s 62 x (s 62 k z)))))) (s 62 t (s 62 o (s 62 (s 44 q f) (s 62 h (s 62 x (s 62 k w)))))))) (s 29 e (s 29 (u 12 7 0x85ac2683a860c6a87ac2e) (u 20 24 0x2a4224004a40446404282a41e02c64054524e42027434274320447e5803a34450118601e40c4e4160241084406204421441a3446c4407a2842c1a45e))))) (s 29 e (s 29 (u 18 21 0x54220c1290446410a0541e351516426051f9603a1b0e0e8601b05884108501884420d068d46c281b8242a35158842c) (s 61 (u 18 22 0x15088304a41119042815078d45459080147e580e86c383a1806c1621042140621108341a351b0a06e581e8242a35158842c) (u 19 24 0x2f844801290223204282f83c29190a22904420278684f0c8123f2c03a348a09d0588208424062088415068a2351a46c440f4150a87a160d45e))))))))
end _IS166_4
set_option maxHeartbeats 14000000 in
private theorem tree70NqEighthFlat_part6 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (c6:0≤ w+rA)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (L5:0≤ -s∨0≤ -1+s)
 (p4:0≤ -1-w∨0≤ w)
 (x1:0≤ k-2*o-2*R-2*rA)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (m7:0≤ yy+g-rC)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug58:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut1:0≤ (0)-(R-T)∨0≤ (R-T)-(16))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (bad62:21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf w))))) (.branch 21 (.branch 17 (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m))) (.branch 19 (.branch 18 (.leaf π₀) (.leaf xr)) (.branch 20 (.leaf yr) (.leaf uu)))) (.branch 25 (.branch 23 (.branch 22 (.leaf zz) (.leaf y)) (.branch 24 (.leaf g₁) (.leaf zd))) (.branch 27 (.branch 26 (.leaf P) (.leaf rA)) (.branch 28 (.leaf rB) (.leaf rC))))))
  _IS166_4._t
  _IS166_4._p
  ⟨⟨⟨⟨⟨⟨L,F⟩,⟨c2,j⟩⟩,⟨⟨c3,b2⟩,⟨d9,a0⟩⟩⟩,⟨⟨⟨h3,e2⟩,⟨a9,h⟩⟩,⟨⟨Q,p⟩,⟨e7,I⟩⟩⟩⟩,⟨⟨⟨⟨a5,A⟩,⟨c8,a1⟩⟩,⟨⟨G,q⟩,⟨x,r⟩⟩⟩,⟨⟨⟨d3,b8⟩,⟨a8,t⟩⟩,⟨⟨c1,c⟩,⟨D,a7⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨c4,n⟩,⟨b3,E⟩⟩,⟨⟨d8,C⟩,⟨M,Xh⟩⟩⟩,⟨⟨⟨c6,W⟩,⟨U,v⟩⟩,⟨⟨g4,L5⟩,⟨p4,x1⟩⟩⟩⟩,⟨⟨⟨⟨d7,m7⟩,⟨U4,old62⟩⟩,⟨⟨score62,plusaug20⟩,⟨plusaug23,plusaug24⟩⟩⟩,⟨⟨⟨plusaug41,plusaug58⟩,⟨plusaug8,plusboost63⟩⟩,⟨⟨pluscross67,pluscut1⟩,⟨plusone62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem tree70NqEighthFlat_part7 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (c6:0≤ w+rA)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (L5:0≤ -s∨0≤ -1+s)
 (p4:0≤ -1-w∨0≤ w)
 (x1:0≤ k-2*o-2*R-2*rA)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (m7:0≤ yy+g-rC)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug58:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut1:0≤ (0)-(R-T)∨0≤ (R-T)-(16))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (bad62:21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w<0) : False:=by
 rcases v with v|v
 ·exact tree70NqEighthFlat_part5 L F j c3 b2 d9 h3 e2 a9 h Q p e7 I a5 A a1 G q x r d3 b8 a8 t c1 c a7 c4 n b3 E d8 C M Xh c6 W v g4 L5 p4 x1 d7 U4 old62 score62 plusaug20 plusaug23 plusaug24 plusaug58 plusaug8 plusboost63 pluscross67 pluscut1 plusone62 bad62
 ·exact tree70NqEighthFlat_part6 L F c2 j c3 b2 d9 a0 h3 e2 a9 h Q p e7 I a5 A c8 a1 G q x r d3 b8 a8 t c1 c D a7 c4 n b3 E d8 C M Xh c6 W U v g4 L5 p4 x1 d7 m7 U4 old62 score62 plusaug20 plusaug23 plusaug24 plusaug41 plusaug58 plusaug8 plusboost63 pluscross67 pluscut1 plusone62 bad62
namespace _IS166_5
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 29 (b 14 (b 7 (b 3 (b 1 (l (L z0 v7)) (b 2 (l (L z0 (a (g v7) v15))) (l (L z0 (d z1 v15))))) (b 5 (b 4 (l (L z0 v11)) (l (L z0 (d (d z1 v7) v11)))) (b 6 (l (L z0 v3)) (l (L z0 (d v3 v6)))))) (b 10 (b 8 (l (L z0 v6)) (b 9 (l (L z0 (d z1 v6))) (l (L z0 v16)))) (b 12 (b 11 (l (L z0 (d (a (m 2 v5) (m 4 v14)) v16))) (l (L z0 (d (a v0 (m 2 v7)) v16)))) (b 13 (l (L z0 (a v0 (m 2 v7)))) (l (L z0 (a (m (-2) v4) v5))))))) (b 21 (b 17 (b 15 (l (L z0 (d (a z1 (m 2 v4)) v5))) (b 16 (l (L z0 (d z1 v22))) (l (L z0 v23)))) (b 19 (b 18 (l (L z0 (a (a (a (g v3) (m 2 v5)) v7) v22))) (l (L z0 v24))) (b 20 (l (L z0 v9)) (l (L z0 (a (g v4) v25)))))) (b 25 (b 23 (b 22 (l (L z0 (a v4 v25))) (l (L z0 (a (a v0 (m 3 v7)) v12)))) (b 24 (l (L z0 (a (d (a z1 (m 4 v10)) v15) v17))) (l (L z0 (a (a z1 (m 4 v12)) v17))))) (b 27 (b 26 (l (L z0 (d (a (a v3 (m 3 v7)) (m 2 v16)) v17))) (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v16))))) (b 28 (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v16))) (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v10) v24)) (L z0 (d (d (g v2) v12) v23)))))))))) (b 43 (b 36 (b 32 (b 30 (l (A (L z0 (a (d (a (d (a v3 v4) v5) v10) v14) (m 2 v23))) (L z0 (a (d (d (a (a (d (a (a (n 2) (m 2 v3)) (m 4 v4)) (m 2 v5)) (m 2 v7)) (m 4 v10)) (m 2 v15)) v16) (m 8 v23))))) (b 31 (l (A (L z0 (g v14)) (L z0 (a (d (a (d (a v3 (m 2 v4)) v7) v15) v16) (m 4 v23))))) (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v18)))))) (b 34 (b 33 (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19)))) (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19))))) (b 35 (l (L z0 (a (d (d (a (d v3 v5) (m 2 v10)) v12) (m 2 v14)) v20))) (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v14) v21)))))) (b 39 (b 37 (l (A (L z0 (d v18 v19)) (L z0 v18))) (b 38 (l (A (L z0 (d v19 v20)) (L z0 (d v19 v21)))) (l (L z0 (a z1 v13))))) (b 41 (b 40 (l (L z0 (a (d (a (d (d (a (a (d (d (m 6 v0) (m 4 v1)) (m 2 v2)) v3) (m 11 v4)) (m 4 v5)) v6) (m 28 v7)) (m 6 v8)) (m 3 v25)))) (l (L z0 (a v13 v26)))) (b 42 (l (L z0 (d z1 v27))) (l (L z0 (a (a v13 v19) v27))))))) (b 50 (b 46 (b 44 (l (A (L z0 (a (g v3) v6)) (L z0 (d (a (g (n 2)) v3) v6)))) (b 45 (l (A (L z0 (g v2)) (L z0 (a (g z1) v2)))) (l (A (L z0 (d (g z1) v13)) (L z0 v13))))) (b 48 (b 47 (l (L z0 (d (d (d v0 (m 2 v5)) (m 2 v10)) (m 2 v26)))) (l (A (L z0 (d (g v0) (m 2 v7))) (L z0 (a (a (g (n 2)) v0) (m 2 v7)))))) (b 49 (l (L z0 (d (d (d v0 (m 2 v3)) (m 4 v23)) (m 2 v27)))) (l (L z0 (a (a (d (a (a (a (d (d (d (m 7 v0) (m 3 v1)) (m 6 v2)) v4) (m 2 v5)) (m 24 v7)) (m 3 v25)) (m 2 v10)) (m 2 v11)) (m 2 v13))))))) (b 54 (b 52 (b 51 (l (L z0 (a (a (d (a (d (a (d (a (a (d (d (m 12 v0) (m 4 v1)) (m 10 v2)) v3) (m 4 v4)) v6) (m 49 v7)) (m 8 v8)) (m 4 v25)) (m 2 v10)) v12) (m 2 v13)))) (l (L z0 (d z1 v7)))) (b 53 (l (L z0 (d z1 v8))) (l (A (L z0 (g v8)) (L z0 (d v7 z1)))))) (b 56 (b 55 (l (A (L z0 (g v15)) (A (L z0 (g v23)) (L z0 (d (d v5 (m 2 v4)) z1))))) (l (A (L z0 (d z0 (d v10 v12))) (L z0 (d (d v10 v12) (n 16)))))) (b 57 (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (d v3 (n 2))) (A (L z0 (g v3)) (A (L z0 (a v0 z1)) (A (L z0 (d (g v0) (n 3))) (L z0 v10)))))))) (l (T (a (a (d (a (d (a (d (a (a (d (d (m 21 v0) (m 8 v1)) (m 22 v2)) (m 8 v3)) (m 5 v5)) (m 8 v6)) (m 70 v7)) (m 13 v8)) (m 10 v25)) (m 12 v10)) (m 33 v11)) (m 13 v13)) z0))))))))
def c:=u 14 8 0x508941e30da4506178c16816945c
def e:=u 18 20 0x69089804a6111984266907a10580d0281c722f0da845031030bc16c7018c4421f069485a4f1a2106a3d0a9445c
def f:=u 17 19 0x7088c094644632130707960b094180e05031c888181c1686030d1085834685a36342a1a81868542a
def h:=u 13 3 0x30628cc870
def i:=u 13 3 0x217a0d4870
def j:=u 12 2 0xc68870
def _p:IntSum67.Proof:=(s 30 (s 53 (s 28 (u 21 20 0x5e01e1e9000048c0084201720a0311c8b4070044362f2281810303f8255240601221075188048349c06a01e1a011150428542f45c) (s 28 (u 21 21 0x8003c3620000f0602a8c0724242a210057050188e4720381521b101140c081814c16ad203055108328c40a41a4e0350a91505a8542045c) (s 55 (u 23 21 0x2fd03c1bc8001331816fa1009941406c8e46b40e04ca1b14845033081992501826621056c620558347f81a8ca837036c280308c8265150412150a445c) (u 21 20 0x3401e025180ac8a40344e6721011b0c86781446c30042392a80e07a8188d416842030d1108238cc5606a380370d10a0d08a81342a)))) (s 28 (u 20 18 0x3403c234181a46001c4e684204c40a04472550380e4361ec0c0e416844061a4422b4687006a1a4283445409c2a) (s 28 (u 21 19 0x1a00f0378303446001a272a9091a08404340a042392a80e08d86c3d40c2360b4210186888456468458350d10a0d08a81342a) (s 55 (u 21 19 0x1a00f0378303446001a275e908086814084725501c11b0d87a81846c16842030d1108ac8d08b06a550370d10a0d08a81342a) (u 20 21 0x3003c014602e452484201dc3214c0a1dc3004472440381e40c0441c3b416844061844218c66244683406e1842802464304540842a))))) (s 55 (s 28 (s 53 (s 45 (s 47 c (s 37 (u 17 16 0x302531000d8981c143222031c96070a85e22064301868842c1a3435181b81868542a) (u 18 18 0xd088c04a31118c4260d0791400351300c4e0d0281472540e1205e1f032140619108741a281a88c2a))) (s 36 (u 17 17 0x84001230031390840243e4205051c9207040483e065501848c4341a282d281a888a82c2a) (u 20 15 0x2e40000c4e1543e2240a0a4723f038044362a0484fc0c04416c24061a4624e05a7f06a14c2a))) (s 54 (u 12 3 0xc0286a86c) (s 54 (u 19 19 0x25088401e0941e19830091c9601c00c361080869140820610c168480c49068d2343006a400d8210d0a2150d45c) (u 19 17 0xd4221a83c1306022270c40a048e4900e0061b1a450188180305a120302468080d4681b042150d45c)))) (s 28 (s 53 (s 45 (s 47 c (s 37 (u 18 24 0xb088804a100f02c1e53000544c111816424211101472580e08c3611010c85e170304c160b042140621108d06a201b8942821150142a) (u 18 20 0x1b089004a4111904261b0788c00351316424051c960381b0d8e85e070306c161b042140621108d06a150a0542a))) (u 19 13 0x24000f83003138921202c72240704f0323603064620583452168ec3505c2a)) (s 37 (u 19 24 0xa844401282a0f06c18108c0b1091021010444048e4b00e0961b0a450208184b05a12031044214834691a120350c06e0885841150a2150545c) (s 44 (s 45 e f) (s 47 (s 45 c (s 56 j (s 56 (u 18 13 0x5c18390902472380e1040c0705b840615189005a101a9a070030d0542a) (s 56 (s 36 (u 22 24 0x85088d3c02085078b6460105139c4424b61080f143e34f0c81dc140791c9c40380ed100d3c2ea6e179e2048627058af4100351893e41a0f01aad48701090a16c454) (u 14 10 0x3008c3e30ca40830b985e412141681a8870)) (s 56 (u 14 8 0x816242480e0c362178c165199070) (s 56 i (s 56 h (u 12 4 0x858c24838870)))))))) (u 18 20 0x15089004a41119042615078d44c590901472580e06c363a1786c1621042140621108341a351a0a06a090a0842a))))) (s 53 (s 45 (s 47 c (s 29 (u 19 21 0x54220a83d11000823005c14048e4b00e1b01d07c36300bc41030120b42406208846d068302d1a06a580dc290a1022a0a42a) (u 19 17 0x283c09804691301a27024724c0700e0e8c02f03c0c1382109018ea0d0806a4c0dc0b0a0121a08c2a))) (u 19 14 0x120007c180189c49080163912038278191b018323102c1a290b4761a8903705c2a)) (s 43 (s 37 (u 19 23 0x1508880250541e0d83021182621010444048e4b00e0961b0a450208184b05a12031044214834691a120353806e0885841150a2150545c) (s 44 (s 45 e f) (s 56 j (s 56 (s 45 (s 47 c (u 19 22 0x16112004a1607881119021302c1e34898091c9601c0d43616808a0178942b02416458210901882211541a4d0d4b01b8d0381442a)) (u 18 14 0x17060e420091c8e038410301c16e1018546240168406a381b9a070030d0542a)) (s 56 (u 12 3 0x856c10870) (s 56 (u 20 22 0x1004a1f03c10446104268f0582942001472a50382dc361f4040d4500840c0ec1621406084421a41a134660d468a506e7a0700a42806c5c) (s 56 (s 47 i (u 19 22 0x16112004a1607881119021302c1e34898091c9601c0d43616808a0178942b02416458210901882211541a348d09a1a960371442a)) (s 56 h (u 12 5 0x858c2083886e870))))))))) (u 23 21 0x3742202d8040dd0786522600244e04181c3f10800b6190284721f80701b91400b61715e85605a82d161018342311fc4680740d43f01b82921503745c))))) (s 28 (u 19 17 0x134222683c0b0602e271340a068e4c80e132281240cc680c9506812340306e05858031905e151345c) (s 28 (u 21 20 0xf61107b078e58980744e8da120b70c85b8600dc728d81c0f5140ac818d341607a086f7018bf83485c685b0370a10d0e48541ec5c) (s 37 (u 18 25 0x4c2220128603c1307844000318074521f0c884441f0c01472580e0640415140840c2505a140621108141a351a0906e290a0942c211502c5c) (u 19 24 0x3384480128581e204464084c6707846001343226860091c9601c0b404348a02f030da0b04c108480c411080a0d1a468440dc510a012160d45c))))))
end _IS166_5
set_option maxHeartbeats 14000000 in
private theorem tree70NqEighthFlat_part8 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (c6:0≤ w+rA)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (L5:0≤ -s∨0≤ -1+s)
 (p4:0≤ -1-w∨0≤ w)
 (x1:0≤ k-2*o-2*R-2*rA)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (U4:0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (pluscut1:0≤ (0)-(R-T)∨0≤ (R-T)-(16))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (bad62:21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf w))))) (.branch 21 (.branch 17 (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m))) (.branch 19 (.branch 18 (.leaf π₀) (.leaf xr)) (.branch 20 (.leaf yr) (.leaf uu)))) (.branch 24 (.branch 22 (.leaf zz) (.branch 23 (.leaf y) (.leaf g₁))) (.branch 26 (.branch 25 (.leaf zd) (.leaf P)) (.branch 27 (.leaf rA) (.leaf rB))))))
  _IS166_5._t
  _IS166_5._p
  ⟨⟨⟨⟨⟨L,⟨F,c2⟩⟩,⟨⟨j,c3⟩,⟨b2,d9⟩⟩⟩,⟨⟨a0,⟨h3,e2⟩⟩,⟨⟨a9,h⟩,⟨Q,p⟩⟩⟩⟩,⟨⟨⟨e7,⟨I,a5⟩⟩,⟨⟨A,a1⟩,⟨G,q⟩⟩⟩,⟨⟨⟨x,r⟩,⟨d3,b8⟩⟩,⟨⟨a8,t⟩,⟨c1,c⟩⟩⟩⟩⟩,⟨⟨⟨⟨c0,⟨D,a7⟩⟩,⟨⟨c4,n⟩,⟨b3,E⟩⟩⟩,⟨⟨d8,⟨C,M⟩⟩,⟨⟨Xh,c6⟩,⟨W,v⟩⟩⟩⟩,⟨⟨⟨g4,⟨L5,p4⟩⟩,⟨⟨x1,d7⟩,⟨U4,old62⟩⟩⟩,⟨⟨⟨score62,plusaug20⟩,⟨plusaug23,plusaug24⟩⟩,⟨⟨plusaug41,pluscut1⟩,⟨plusone62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
namespace _IS166_6
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 28 (b 14 (b 7 (b 3 (b 1 (l (L z0 v7)) (b 2 (l (L z0 (a (g v7) v15))) (l (L z0 (d z1 v15))))) (b 5 (b 4 (l (L z0 v11)) (l (L z0 v3))) (b 6 (l (L z0 (d v3 v6))) (l (L z0 v6))))) (b 10 (b 8 (l (L z0 (d z1 v6))) (b 9 (l (L z0 v16)) (l (L z0 (d (a (m 2 v5) (m 4 v14)) v16))))) (b 12 (b 11 (l (L z0 (d (a v0 (m 2 v7)) v16))) (l (L z0 (a v0 (m 2 v7))))) (b 13 (l (L z0 (a (m (-2) v4) v5))) (l (L z0 (d z1 v22))))))) (b 21 (b 17 (b 15 (l (L z0 v23)) (b 16 (l (L z0 (a (a (a (g v3) (m 2 v5)) v7) v22))) (l (L z0 v24)))) (b 19 (b 18 (l (L z0 v9)) (l (L z0 (a (g v4) v25)))) (b 20 (l (L z0 (a v4 v25))) (l (L z0 (a (a v0 (m 3 v7)) v12)))))) (b 24 (b 22 (l (L z0 (a (d (a z1 (m 4 v10)) v15) v17))) (b 23 (l (L z0 (a (a z1 (m 4 v12)) v17))) (l (L z0 (d (a (a v3 (m 3 v7)) (m 2 v16)) v17))))) (b 26 (b 25 (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v16)))) (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v16)))) (b 27 (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v10) v24)) (L z0 (d (d (g v2) v12) v23))))) (l (A (L z0 (g v14)) (L z0 (a (d (a (d (a v3 (m 2 v4)) v7) v15) v16) (m 4 v23)))))))))) (b 42 (b 35 (b 31 (b 29 (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v18)))) (b 30 (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19)))) (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19)))))) (b 33 (b 32 (l (L z0 (a (d (d (a (d v3 v5) (m 2 v10)) v12) (m 2 v14)) v20))) (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v14) v21)))) (b 34 (l (A (L z0 (d v18 v19)) (L z0 v18))) (l (A (L z0 (d v19 v20)) (L z0 (d v19 v21))))))) (b 38 (b 36 (l (L z0 (a z1 v13))) (b 37 (l (L z0 (a (d (a (d (d (a (a (d (d (m 6 v0) (m 4 v1)) (m 2 v2)) v3) (m 11 v4)) (m 4 v5)) v6) (m 28 v7)) (m 6 v8)) (m 3 v25)))) (l (L z0 (a v13 v26))))) (b 40 (b 39 (l (L z0 (d z1 v27))) (l (L z0 (a (d (a v13 v19) v21) v27)))) (b 41 (l (A (L z0 (a (g v3) v6)) (L z0 (d (a (g (n 2)) v3) v6)))) (l (A (L z0 (g v2)) (L z0 (a (g z1) v2)))))))) (b 49 (b 45 (b 43 (l (A (L z0 (d (g z1) v13)) (L z0 v13))) (b 44 (l (L z0 (d (d (d v0 (m 2 v5)) (m 2 v10)) (m 2 v26)))) (l (A (L z0 (d (g v0) (m 2 v7))) (L z0 (a (a (g (n 2)) v0) (m 2 v7))))))) (b 47 (b 46 (l (L z0 (d (a v9 v14) v27))) (l (L z0 (a (a (d (a (a (a (d (d (d (m 7 v0) (m 3 v1)) (m 6 v2)) v4) (m 2 v5)) (m 24 v7)) (m 3 v25)) (m 2 v10)) (m 2 v11)) (m 2 v13))))) (b 48 (l (L z0 (a (a (d (a (d (a (d (a (a (d (d (m 12 v0) (m 4 v1)) (m 10 v2)) v3) (m 4 v4)) v6) (m 49 v7)) (m 8 v8)) (m 4 v25)) (m 2 v10)) v12) (m 2 v13)))) (l (L z0 (d z1 v7)))))) (b 53 (b 51 (b 50 (l (L z0 (d z1 v8))) (l (A (L z0 (g v8)) (L z0 (d v7 z1))))) (b 52 (l (A (L z0 (g v15)) (A (L z0 (g v23)) (L z0 (d (d v5 (m 2 v4)) z1))))) (l (A (L z0 (a (g v18) (g z1))) (L z0 (d v18 z0)))))) (b 55 (b 54 (l (L z0 (a z1 v5))) (l (A (L z0 (d z0 (d v10 v12))) (L z0 (d (d v10 v12) (n 16)))))) (b 56 (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (d v3 (n 2))) (A (L z0 (g v3)) (A (L z0 (a v0 z1)) (A (L z0 (d (g v0) (n 3))) (L z0 v10)))))))) (l (T (a (a (d (a (d (a (d (a (a (d (d (m 21 v0) (m 8 v1)) (m 22 v2)) (m 8 v3)) (m 5 v5)) (m 8 v6)) (m 70 v7)) (m 13 v8)) (m 10 v25)) (m 12 v10)) (m 33 v11)) (m 13 v13)) z0))))))))
def c:=u 20 20 0x1741e170361741a26052094705c034174044544a728584840a17410f94061845c1441814460754620906c654281242622c56
def e:=u 25 23 0x35800d830c88056a41c0ba2170bdb0482e88580c64702b501a14a91288b881400ec100ba2075ba101830c8b40c343c0a7a2e0501060e1c8c40c606c03022f061913849e84c295456
def f:=u 14 8 0x507941a30ca44a6160c148151456
def h:=u 18 14 0x17058e41c091c0e034410281c14e1018545c401504064381b1a06e030c05426
def i:=u 18 13 0x5c16390802470380d1040a07053840615171005410191a06e030c05426
def j:=u 12 2 0x852834
def k:=u 21 17 0x2c1e0160d05b058018903f420052380fc0d00a8944f8508b203069170920a87f4620743200a1b82984c02c56
def o:=u 13 3 0x305a8c086e
def q:=u 13 3 0x21620c886e
def r:=u 19 18 0x220f0441a0182c5d070223817034108947e14382030a45c2e0a8c118898360406e0785003178421304456
def t:=u 12 3 0x850c0e86e
def w:=u 14 9 0x2052907203430c8858305146081b106e
def x:=u 12 2 0xc6286e
def y:=u 14 8 0x814a42080d0c322160c14518106e
def z:=u 12 5 0x852c1c83486c86e
def D:=u 12 4 0x852c2083486e
def E:=u 12 7 0x852c20834858c6086cc28
def G:=s 26 j (s 26 (s 55 x (s 55 i (s 55 (s 40 t k) (s 55 y (s 55 q (s 55 o D)))))) (s 55 x (s 55 h (s 55 (s 40 t r) (s 55 w (s 55 q (s 55 o z)))))))
def _p:IntSum67.Proof:=(s 50 (s 41 (s 44 (s 42 f (s 54 (s 34 (u 17 17 0xa044920040149c82c2c12521f051c108142c10fa03150f028b83418582a3419140d87426) (s 52 (s 33 (u 21 21 0x3541e6a022351101a88443541a1f2000e01480a89078c3824e090491c0528749d8589302122d02893820024061ba2e1f0151980c835068) (u 12 2 0x842868)) (u 20 15 0x2e4003f05200c4815438224080a470044324fc0a04414c24061a45c4e0547f0642a06814c26))) (u 22 17 0x7b41e1ed068a10521ed0201f4703d9128668583af02b7b406109170174184bc1901f06c04b0a00cc5e0f90987b456))) (u 18 19 0x341e31100c4220d0691400541481446311300c480d0201470481607c0a85018643c1d060a064311388c26)) (s 27 (s 26 j (s 26 (u 22 22 0xa5078d40360f91002941a3201497e420097048144705f80d064c321c11283f41428103a3e4060f91681f43c0ad171040640390903e44e0e509838456) (u 20 22 0xc20364e440160529a41c0742e1d4120742c064709a03401c322640a0a40ec64064e45a2743c0b4184e064134247e42804c304e44e29426))) (s 44 (s 42 f (s 26 j (s 26 (u 18 15 0x80520f0596420091c16034090c8c40a0f050440ee1018545c40151a064030c05426) (s 54 (u 18 15 0x405207059241c091c12034410281c14e1018545c40151a064381b04428030c05426) c)))) (s 26 j (s 26 (u 21 21 0x3441e342201a108868834234003422600d12154840084705501a0b30c8d30b01840a1660a09503a1080c3443c2b0320d1090d089c13426) (s 54 (u 22 23 0x9741e10c0d9384404e10889741a2c50013844c025120f241c0611c1fe0342170c8434045fe16042c142dd03b184062710f00a418408191fe06c3550913844e) (u 20 24 0x24c1e230365c4405c42224c1a33c005c44c2542e2542c084708c03423404570581cc0a2741423c0efc4062e43c0645c01418680640806c3e4245c44e))))))) (s 41 (s 27 (u 19 17 0x34036580a4470586a090247001864691287a050bc140281d09018520c1a462620c8210c0a2130d456) (s 51 (u 12 3 0xc02864866) (s 51 (u 19 19 0x25078401b0941a580a433058123800c321080869128820510c148480c49060d23130064400cc210c0a2130d456) (u 19 17 0x141e0283490148260b04448048e0030c8d2250c40a0182909018123110064340cc611a842130d456)))) (s 34 (s 26 j (s 26 (s 40 (s 54 (s 44 (s 55 x (s 55 (s 42 f i) (s 55 t (s 55 y (s 55 q (s 55 o D)))))) (u 18 19 0x1004435119642011049043e051c160341b0c92858141402c143503a1406210f0541835188f064401b0a426)) (u 20 23 0x741e34440344220741a3d0523444c01c489242025c2e25c2c04470920344b4141ec0e844061a43c1a4181fc602b4620c46a9606c3444e23c26)) (u 20 26 0xd41e040440444006c020d41a2644606c0c3842006c2e0443e08470380341644a06c2a468500d414e04060445a0443c1445c6846210064044280444e144260b456)) (s 54 (s 40 (s 44 (s 42 f (s 55 x (s 55 h (s 55 t (s 55 w (s 55 q (s 55 o z))))))) (u 18 19 0x1004435119641c11049043e051c160341b0c92858141402c143503a1406210f0541835188f064981b0a426)) (u 18 26 0xf07810440510024020f068944607030e41c090b8143e091c0e03419128242a461404414e1018145a050f0545c6918848643c1b0144e150983456)) (s 27 e (s 44 c (u 19 24 0x883c460d972202e42208834b9130961712c2c088e1180d08e022b858278288103bf2031743c068b875061a23128064080d80b09172271cc26)))))) (s 44 (s 42 f (s 27 (s 54 G (s 26 j (s 26 E e))) (s 54 G (s 26 j (s 26 E c))))) (s 26 j (s 26 (u 18 21 0x541e0c111044041088541a351316420051c160341b0c8e8581b050840e85018843c0d060d462281902424351388426) (s 54 (u 18 22 0x15078304441101042215068d44c590701470580d06c323a1606c142103a1406210f0341835188a064581b02424351388426) (u 18 24 0x21078b04441101042221068544c590708c2e230b01470580d0844a1f02914140303a1406210f05418351882864301b0544e290984456))))))))
end _IS166_6
set_option maxHeartbeats 14000000 in
private theorem tree70NqEighthFlat_part9 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rC:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (c6:0≤ w+rA)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (L5:0≤ -s∨0≤ -1+s)
 (p4:0≤ -1-w∨0≤ w)
 (x1:0≤ k-2*o-2*R-2*rA)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (m7:0≤ yy+g-rC)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug58:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug8:0≤ 1+o)
 (pluscut1:0≤ (0)-(R-T)∨0≤ (R-T)-(16))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (bad62:21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf w))))) (.branch 21 (.branch 17 (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m))) (.branch 19 (.branch 18 (.leaf π₀) (.leaf xr)) (.branch 20 (.leaf yr) (.leaf uu)))) (.branch 24 (.branch 22 (.leaf zz) (.branch 23 (.leaf y) (.leaf g₁))) (.branch 26 (.branch 25 (.leaf zd) (.leaf P)) (.branch 27 (.leaf rA) (.leaf rC))))))
  _IS166_6._t
  _IS166_6._p
  ⟨⟨⟨⟨⟨L,⟨F,c2⟩⟩,⟨⟨j,b2⟩,⟨d9,a0⟩⟩⟩,⟨⟨h3,⟨e2,a9⟩⟩,⟨⟨h,Q⟩,⟨p,I⟩⟩⟩⟩,⟨⟨⟨a5,⟨A,a1⟩⟩,⟨⟨G,q⟩,⟨x,r⟩⟩⟩,⟨⟨d3,⟨b8,a8⟩⟩,⟨⟨t,c1⟩,⟨c,D⟩⟩⟩⟩⟩,⟨⟨⟨⟨a7,⟨c4,n⟩⟩,⟨⟨b3,E⟩,⟨d8,C⟩⟩⟩,⟨⟨M,⟨Xh,c6⟩⟩,⟨⟨U,v⟩,⟨g4,L5⟩⟩⟩⟩,⟨⟨⟨p4,⟨x1,d7⟩⟩,⟨⟨m7,old62⟩,⟨score62,plusaug20⟩⟩⟩,⟨⟨⟨plusaug23,plusaug24⟩,⟨plusaug41,plusaug58⟩⟩,⟨⟨plusaug8,pluscut1⟩,⟨plusone62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem tree70NqEighthFlat_part10 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (c6:0≤ w+rA)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (L5:0≤ -s∨0≤ -1+s)
 (p4:0≤ -1-w∨0≤ w)
 (x1:0≤ k-2*o-2*R-2*rA)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (m7:0≤ yy+g-rC)
 (U4:0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug58:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug8:0≤ 1+o)
 (pluscut1:0≤ (0)-(R-T)∨0≤ (R-T)-(16))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (bad62:21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w<0) : False:=by
 rcases v with v|v
 ·exact tree70NqEighthFlat_part8 L F c2 j c3 b2 d9 a0 h3 e2 a9 h Q p e7 I a5 A a1 G q x r d3 b8 a8 t c1 c c0 D a7 c4 n b3 E d8 C M Xh c6 W v g4 L5 p4 x1 d7 U4 old62 score62 plusaug20 plusaug23 plusaug24 plusaug41 pluscut1 plusone62 bad62
 ·exact tree70NqEighthFlat_part9 L F c2 j b2 d9 a0 h3 e2 a9 h Q p I a5 A a1 G q x r d3 b8 a8 t c1 c D a7 c4 n b3 E d8 C M Xh c6 U v g4 L5 p4 x1 d7 m7 old62 score62 plusaug20 plusaug23 plusaug24 plusaug41 plusaug58 plusaug8 pluscut1 plusone62 bad62
set_option maxHeartbeats 14000000 in
private theorem tree70NqEighthFlat_part11 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (c6:0≤ w+rA)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (L5:0≤ -s∨0≤ -1+s)
 (p4:0≤ -1-w∨0≤ w)
 (x1:0≤ k-2*o-2*R-2*rA)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (m7:0≤ yy+g-rC)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug58:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut1:0≤ (0)-(R-T)∨0≤ (R-T)-(16))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (bad62:21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w<0) : False:=by
 rcases U4 with U4|U4
 ·exact tree70NqEighthFlat_part7 L F c2 j c3 b2 d9 a0 h3 e2 a9 h Q p e7 I a5 A c8 a1 G q x r d3 b8 a8 t c1 c D a7 c4 n b3 E d8 C M Xh c6 W U v g4 L5 p4 x1 d7 m7 U4 old62 score62 plusaug20 plusaug23 plusaug24 plusaug41 plusaug58 plusaug8 plusboost63 pluscross67 pluscut1 plusone62 bad62
 ·exact tree70NqEighthFlat_part10 L F c2 j c3 b2 d9 a0 h3 e2 a9 h Q p e7 I a5 A a1 G q x r d3 b8 a8 t c1 c c0 D a7 c4 n b3 E d8 C M Xh c6 W U v g4 L5 p4 x1 d7 m7 U4 old62 score62 plusaug20 plusaug23 plusaug24 plusaug41 plusaug58 plusaug8 pluscut1 plusone62 bad62
namespace _IS166_7
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def c:=d (a v0 (m 2 v7)) v16
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 33 (b 16 (b 8 (b 4 (b 2 (b 1 (l (L z0 v7)) (l (L z0 (a (g v7) v15)))) (b 3 (l (L z0 (d z1 v15))) (l (L z0 v11)))) (b 6 (b 5 (l (L z0 (d (d z1 v7) v11))) (l (L z0 v3))) (b 7 (l (L z0 (d v3 v6))) (l (L z0 v6))))) (b 12 (b 10 (b 9 (l (L z0 (d z1 v6))) (l (L z0 v16))) (b 11 (l (L z0 (d (a (m 2 v5) (m 4 v14)) v16))) (l (L z0 c)))) (b 14 (b 13 (l (L z0 (a v0 (m 2 v7)))) (l (L z0 (a (m (-2) v4) v5)))) (b 15 (l (L z0 (d (a z1 (m 2 v4)) v5))) (l (L z0 (d z1 v22))))))) (b 24 (b 20 (b 18 (b 17 (l (L z0 v23)) (l (L z0 (a (a (a (g v3) (m 2 v5)) v7) v22)))) (b 19 (l (L z0 v24)) (l (L z0 v9)))) (b 22 (b 21 (l (L z0 (a (g v4) v25))) (l (L z0 (a v4 v25)))) (b 23 (l (L z0 (a (a v0 (m 3 v7)) v12))) (l (L z0 (a (d (a z1 (m 4 v10)) v15) v17)))))) (b 28 (b 26 (b 25 (l (L z0 (a (a z1 (m 4 v12)) v17))) (l (L z0 (d (a (d (m 4 v7) v15) (m 4 v16)) v17)))) (b 27 (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v16)))) (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v16))))) (b 30 (b 29 (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v10) v24)) (L z0 (d (d (g v2) v12) v23))))) (l (A (L z0 (a (d (a (d (a v3 v4) v5) v10) v14) (m 2 v23))) (L z0 (a (d (d (a (a (d (a (a (n 2) (m 2 v3)) (m 4 v4)) (m 2 v5)) (m 2 v7)) (m 4 v10)) (m 2 v15)) v16) (m 8 v23)))))) (b 31 (l (A (L z0 (g v14)) (L z0 (a (d (a (d (a v3 (m 2 v4)) v7) v15) v16) (m 4 v23))))) (b 32 (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v18)))) (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19)))))))))) (b 49 (b 41 (b 37 (b 35 (b 34 (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19)))) (l (L z0 (a (d (d (a (d v3 v5) (m 2 v10)) v12) (m 2 v14)) v20)))) (b 36 (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v14) v21))) (l (A (L z0 (d v18 v19)) (L z0 v18))))) (b 39 (b 38 (l (A (L z0 (d v19 v20)) (L z0 (d v19 v21)))) (l (L z0 (a z1 v13)))) (b 40 (l (L z0 (a (d (a (d (d (a (a (d (d (m 6 v0) (m 4 v1)) (m 2 v2)) v3) (m 11 v4)) (m 4 v5)) v6) (m 28 v7)) (m 6 v8)) (m 3 v25)))) (l (L z0 (a v13 v26)))))) (b 45 (b 43 (b 42 (l (L z0 (d z1 v27))) (l (L z0 (a (a v13 v19) v27)))) (b 44 (l (A (L z0 (a (g v3) v6)) (L z0 (d (a (g (n 2)) v3) v6)))) (l (A (L z0 (g v2)) (L z0 (a (g z1) v2)))))) (b 47 (b 46 (l (A (L z0 (d (g z1) v13)) (L z0 v13))) (l (L z0 (d (d (d v0 (m 2 v5)) (m 2 v10)) (m 2 v26))))) (b 48 (l (A (L z0 (d (g v0) (m 2 v7))) (L z0 (a (a (g (n 2)) v0) (m 2 v7))))) (l (L z0 (a (a (a (d (g (n 4)) v0) (m 2 v3)) (m 4 v23)) (m 2 v27)))))))) (b 57 (b 53 (b 51 (b 50 (l (L z0 (a (a (d (a (a (a (d (d (d (m 7 v0) (m 3 v1)) (m 6 v2)) v4) (m 2 v5)) (m 24 v7)) (m 3 v25)) (m 2 v10)) (m 2 v11)) (m 2 v13)))) (l (L z0 (a (a (d (a (d (a (d (a (a (d (d (m 12 v0) (m 4 v1)) (m 10 v2)) v3) (m 4 v4)) v6) (m 49 v7)) (m 8 v8)) (m 4 v25)) (m 2 v10)) v12) (m 2 v13))))) (b 52 (l (A (L z0 (d (d (a v3 v15) v7) v16)) (A (L z0 (g v16)) (A (L z0 (d (d (a (a c v6) v15) v7) (n 2))) (L z0 (d z0 (d (a (a c v6) v15) v7))))))) (l (L z0 (d z1 v7))))) (b 55 (b 54 (l (L z0 (d z1 v8))) (l (A (L z0 (g v8)) (L z0 (d v7 z1))))) (b 56 (l (A (L z0 (g v15)) (A (L z0 (g v23)) (L z0 (d (d v5 (m 2 v4)) z1))))) (l (A (L z0 (a (g v18) (g z1))) (L z0 (d v18 z0))))))) (b 61 (b 59 (b 58 (l (L z0 (a z1 v5))) (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (g v16)) (L z0 (d c z1))))))) (b 60 (l (A (L z0 (d (d v25 v4) (m 2 v14))) (L z0 (d (d v25 v4) (m 2 v23))))) (l (A (L z0 (d z0 (d v10 v12))) (L z0 (d (d v10 v12) (n 16))))))) (b 63 (b 62 (l (A (L z0 (d (g (n 5)) v10)) (L z0 (d v10 (g (n 4)))))) (l (A (L z0 (d (n 16) (d v10 v12))) (L z0 (d (d v10 v12) (n 32)))))) (b 64 (l (A (L z0 (d (n 8) (a v25 v4))) (L z0 (d (a v25 v4) (n 10))))) (b 65 (l (A (L z0 (d (a (m 2 v5) (m 4 v14)) (m 3 v16))) (B (L z0 (d (d (d (d (a v5 (m 2 v14)) v16) v7) v3) (m 2 v10))) (L z0 (a (a (a (a (d (g v5) (m 2 v14)) v16) v7) v3) (m 2 v10)))))) (l (T (a (a (d (a (d (a (d (a (a (d (d (m 21 v0) (m 8 v1)) (m 22 v2)) (m 8 v3)) (m 5 v5)) (m 8 v6)) (m 70 v7)) (m 13 v8)) (m 10 v25)) (m 12 v10)) (m 33 v11)) (m 13 v13)) z0)))))))))
def e:=u 22 24 0x41088fc04a3e00f01041e2a11302e46048114848c323f111048c3007120a680382bf0106040c2010439c4063811086c41a5b01d1180760e01e00e0809e90b0c4454
def f:=u 20 22 0x11c221a04a7ec0211c1e1bc4c24460624521a44404c824a0380540c0cc1c1cc1094c061a4422686c7e86e230760307864c2c02c641a454
def h:=u 17 17 0x204a06011518148a4143e0619091101860440810242015908207c68a037101e04100442c
def i:=u 18 22 0x1508a604a15078ec3e55052644409208444029141d85eb8120240c55048c41011188241a10168a06c441c2407809190545c
def j:=u 16 11 0x2c6054520c3e24081048405644104468a06e2078242c
def k:=u 17 17 0x604a32231909960b09418064111030382d0c061a210b068d0b46c6a60360d1c81868542a
def o:=u 17 16 0x30252c16158301c1432220320888190c061a210b068d0b46c6a6036181e01868542a
def q:=u 14 8 0x508941e30da4506178c16816945c
def r:=u 12 3 0xc0286c86e
def t:=u 12 2 0x848870
def _p:IntSum67.Proof:=(s 58 (u 12 2 0xc6a874) (s 28 (s 44 (s 47 (s 45 q (s 54 (s 56 (s 36 (s 60 (s 37 i (u 21 21 0x354226a025351119a884c3541e1f200015138f187c49c14092410e00e0528809d85e9302422d03093824024061ba311f0169980d835070)) (u 18 21 0xc0239148b43e030c82414390280c3009208444084179604839030e40611188241a671a0a06c401e0c42c09190e454)) t) (u 20 15 0x2e40000c4e1543e2240a0a4823f038044364fc0c04416c24061a4624e05a7f06c2a07014c2a)) (s 37 (s 60 o (s 36 (u 23 21 0x10c025e08a47f10f8086190424145e08140430c030241084440cc40bcfe0121322063b84060b88c44a106b7fe343500784e48582711917822a03c42a) (u 14 8 0x30f940a902285e412106c81e242c))) k))) (s 59 (u 21 17 0x624001fa260d91481089c13c141b2050252096c0708d05e202064a5018368840b41a22a351081d80d86836454) (u 19 19 0x89089120f03c4c1a8c0691481a270840a079051c0e152281785e328186105b9e0303c1a378d4681d8421a1545c))) (u 12 2 0x858838)) (s 60 (s 47 (s 45 q (s 44 (s 54 (s 56 (s 36 (s 37 i (s 28 (u 23 22 0x6a1103404a06888c0d109806a0f010c4e28884815b0f81760a031c8228807010d1005d02417bc0c82780c1e918822e0d18f85a4410d80341c007e1a04fc2a) (u 21 24 0x192113201299088cc84261920f007180068a40544e192101d70f88d828124821c01c0a5101a20bd1a04845a0611b0481c80c374623e02d3301b05e0e03842c))) t) (s 28 (u 22 16 0xe90000244e3f109034c3e029028284823f00e02fc364f90302fc16e19018684624e0169fc06c1a41c05242a) (s 30 (u 18 21 0x1403c051802452290804c3e150502482380e03c3629140f85e41032640615188605a681b09070390b00c34150a8545c) (u 21 22 0x3407805c6005a290730f80d8641440a03618055208fc07013c040d22815c17950819d34061c23104d0690e0b51106c1c8381910b0548540d45c)))) (s 37 o k)) (s 28 (u 14 9 0x1402816242430ca03830ba05e9059468) (u 14 10 0x500a0589080c3280e0c2e817a41651a2078)))) (s 28 (s 54 (s 37 (u 21 21 0x284224c0250a1078aa8009c44c02a273f90904c82898444062413f80e08386cc285e0de0b16d0431880c4c4423f0362601e0a08501942a) (u 18 20 0x1b089004a4111904261b0788c003513164240520960381b0d8e85e070306c161b042140621108d06c150a0542a)) (s 37 (u 20 21 0xf4226204a0f41e5e44c9242418c1462444084829203827c367605e0f41640410fe40631442054626846a5006c620781e4282342a) (u 18 20 0x15089004a41119042615078d44c590901482580e06c363a1786c1621042140621108341a351a8a06c090a0842a))) (s 58 (u 17 17 0xb44c163015148c8401482801c070d8f0bc941642087d01828c4341a683a401e05868742a) (s 58 (u 18 19 0x5402351303c601d14884200b0c81482580e02c2e62178140c1d042140615068d46a581d16078110d0a42a) (u 18 19 0x242209078d44c0b1805452310801482580e02c3624178841085018141a351a8e874581e04428110d0642a))))) (s 28 (u 18 15 0xd44c0313954240520950381f030941685018741a051a0a46a241e0942c0d0d08c2a) (s 59 (s 64 (u 21 21 0x64020d2260b11814c8a40643203218021209600703640c1420e0290421080c27442482341a11a8a00ec3c0780a4403510b0198684e454) (s 61 (s 58 (s 55 (u 23 21 0x2b6402332898209180c322901044e0418640830c01ca41208038340819afd01820a2104d46252b0dc7141d06183b0260781041006510b00c232082454) (s 45 (s 47 q (s 63 (u 14 11 0xc0230c94145028c30d070c68c1da078c1f9080) (s 29 (u 23 21 0x2340223a8980491805622902343207a81408d0c018a411ae038166074621032bca030444420d88c49f41d03b43b00107805f0fc23020091a16088454) (s 55 (u 20 21 0x3bc022045207c3207c30024822c0381a03a1041042406104422a41a0605a04c68a406e1a074140761c0785407a040802a42c20454) (s 62 (u 19 20 0xe8040b180fa290140a04904980e01c1d1040c1382d010186a2101462040b43c1b8d03a0a07c220fc34204e2161a454) (u 19 20 0x38044d13032301245203864070c01a41180383081821072aa03034420e8c4431a1383a09076040f818200a21606454)))))) (u 20 21 0x2c02084601245202c3202c3005482200382440c0c41c044108b406014420d4622505a19c68410740b0760a07a0a0801642c02454))) (s 58 (u 14 7 0xc0230c8c3071a207481e207a) (s 29 (u 25 20 0x1baa01204d13023f8c023f4520102270dd50c81e782837543004fa4135a80e08ec07444d40c045a0851fd018ea68d4d6a8742eb03b01a81e0c5410023c434) (u 23 20 0x2508047ed1303de300f745202089c3550c80320a0d543004e904ce80e014c1d12840ca0e80c3611a0cda3534e8742ac0ec0681e0a504007c434)))) (u 21 21 0x2c0216230301148058642c40a01618021209600704040c1420e421018688844fc68342351401d85c0f07a07a0e0403510b00c86868454))) (s 30 (u 23 20 0x4100781e113085a303304520778280892091201c05a41c02282c3f10423120308d4427188d04691a88203b0c40785a88580511900ce1a11a454) (s 37 (s 58 (s 43 (s 51 (s 64 e (s 36 (s 55 (u 25 25 0x1a442241d02506910785a68c0d2a452307a1f224b0c9074888892c3005e24118000e183c090d180568fa20807411080c8835be00660b62354d361b854c0ed51407833504002890a02088c8784454) (s 55 h (u 25 25 0xf942228802503e50783b78c08384521dc61f14ef0c8a2088853bc30038a410e280e17658080514083b88242104159656820110442877033010c1b819a0e81f207667903c100020013c8c8481454))) (s 55 (s 54 f r) (s 55 j (u 25 25 0xf942208802503e50786e28981dbc60263a290ee30f887786411044421de1801c5208714070cb2c04028a041dc41210820acb2b41008822143b81980860dc0cd0740f903b33c81e013c8c8110454))))) (s 51 (s 36 (s 64 e (u 23 24 0x4580940640f0ec201069c603788a44cb0f8f8a191d140a4588887c50c00aa4110603842a8109941204a206058442bae0cc1c51a834a3908207694c0f07502000a2320e9454)) (u 26 25 0x40c04a07240f0e9b4020f99180bd84522d970f9064432450902840c44441910c00c14822e800e14b5408130d1416cb048162503040c442ff1c19888847217541d058e076c98c1e007f4641031150261c5c)) (s 51 (u 24 24 0xea42217c04a03903c0ea41e19044c20b46059245201944e1a6c3217c4441a6c3003c4824f60384f3c0404441c02205684a4107bc40617c44266106627607420d07602807817c454) (s 55 (s 54 f r) (s 55 (s 36 (s 64 e h) j) (u 21 22 0x840945a03c232260191809c8a40dc32212220370c018904cc038146020f1032f080c4244205231090198500dc9c0742d03b0201e1c085842454)))))) (u 24 24 0x244221ce04a22e03c02441e1ea44c0724602b245208bc321ce44408bc300544825940381a2c04180056120410a484061ce4420464620d041a44407427607603807856c42c1ce454)) (s 58 (s 36 (u 19 22 0x941e01402548a403138aa1f13c322f8144f0c0224125038540906b03182031641a738d0251aa543a128765c0f0151902a1a2a454) (u 26 25 0x40c04a07240f0e9b4020f99180bd84522d970f9064432450902840c44441910c00c14822e800e14b5408130d1416cb048162503040c44217551a8888472ff1c1d058e076c98c1e007f4641031150261c5c)) (s 55 (s 54 f r) (s 64 (u 21 24 0x42111f8128f80780841e2a22605d181208a473c323f2221cf0c01c90534038046020c103080821ce406382210d90696c8d53d0744603b0701e00e10062454) (s 43 (s 55 (s 36 h j) (u 24 23 0x14222dd03c00141e01c44c04f4604c645202344e1cac321cac300544826f2038112c0411740c166410ad440621444237246a22e06e6610742df076038078214081428454)) (u 23 22 0xa201e00e44c0188c07e1148586190b0c30054904ae00e049e020d20560d8821569018782210084621848346491a93703a1440760380f03c0204092321e0454)))))) (u 19 22 0xd2112804a5088ca1098d20f19c4c2e8c0b91481641370380e8a033070a20852c06288850d1a1063512876220f01b0a2421603c5c))))))))
end _IS166_7
set_option maxHeartbeats 14000000 in
private theorem tree70NqEighthFlat_part12 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (c6:0≤ w+rA)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (L5:0≤ -s∨0≤ -1+s)
 (p4:0≤ -1-w∨0≤ w)
 (x1:0≤ k-2*o-2*R-2*rA)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug58:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut1:0≤ (0)-(R-T)∨0≤ (R-T)-(16))
 (pluscut6:0≤ (-5)-(R)∨0≤ (R)-(-4))
 (pluscut8:0≤ (16)-(R-T)∨0≤ (R-T)-(32))
 (pluseq67b34:0≤ 8-(P+d)∨0≤ (P+d)-(10))
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf w))))) (.branch 21 (.branch 17 (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m))) (.branch 19 (.branch 18 (.leaf π₀) (.leaf xr)) (.branch 20 (.leaf yr) (.leaf uu)))) (.branch 24 (.branch 22 (.leaf zz) (.branch 23 (.leaf y) (.leaf g₁))) (.branch 26 (.branch 25 (.leaf zd) (.leaf P)) (.branch 27 (.leaf rA) (.leaf rB))))))
  _IS166_7._t
  _IS166_7._p
  ⟨⟨⟨⟨⟨⟨L,F⟩,⟨c2,j⟩⟩,⟨⟨c3,b2⟩,⟨d9,a0⟩⟩⟩,⟨⟨⟨h3,e2⟩,⟨a9,h⟩⟩,⟨⟨Q,p⟩,⟨e7,I⟩⟩⟩⟩,⟨⟨⟨⟨a5,A⟩,⟨a1,G⟩⟩,⟨⟨q,x⟩,⟨r,d3⟩⟩⟩,⟨⟨⟨b8,a8⟩,⟨t,c1⟩⟩,⟨⟨c,c0⟩,⟨D,⟨a7,c4⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨n,b3⟩,⟨E,d8⟩⟩,⟨⟨C,M⟩,⟨Xh,c6⟩⟩⟩,⟨⟨⟨W,v⟩,⟨g4,L5⟩⟩,⟨⟨p4,x1⟩,⟨d7,U4⟩⟩⟩⟩,⟨⟨⟨⟨old62,score62⟩,⟨plusadv12,plusaug20⟩⟩,⟨⟨plusaug23,plusaug24⟩,⟨plusaug41,plusaug58⟩⟩⟩,⟨⟨⟨plusaug8,plusboost63⟩,⟨pluscross67,pluscut1⟩⟩,⟨⟨pluscut6,pluscut8⟩,⟨pluseq67b34,⟨pluspolar62,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
namespace _IS166_8
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 32 (b 16 (b 8 (b 4 (b 2 (b 1 (l (L z0 v7)) (l (L z0 (a (g v7) v15)))) (b 3 (l (L z0 (d z1 v15))) (l (L z0 v11)))) (b 6 (b 5 (l (L z0 (d (d z1 v7) v11))) (l (L z0 v3))) (b 7 (l (L z0 (d v3 v6))) (l (L z0 v6))))) (b 12 (b 10 (b 9 (l (L z0 (d z1 v6))) (l (L z0 v16))) (b 11 (l (L z0 (d (a (m 2 v5) (m 4 v14)) v16))) (l (L z0 (d (a v0 (m 2 v7)) v16))))) (b 14 (b 13 (l (L z0 (a v0 (m 2 v7)))) (l (L z0 (a (m (-2) v4) v5)))) (b 15 (l (L z0 (d (a z1 (m 2 v4)) v5))) (l (L z0 (d z1 v22))))))) (b 24 (b 20 (b 18 (b 17 (l (L z0 v23)) (l (L z0 (a (a (a (g v3) (m 2 v5)) v7) v22)))) (b 19 (l (L z0 v24)) (l (L z0 v9)))) (b 22 (b 21 (l (L z0 (a (g v4) v25))) (l (L z0 (a v4 v25)))) (b 23 (l (L z0 (a (a v0 (m 3 v7)) v12))) (l (L z0 (a (d (a z1 (m 4 v10)) v15) v17)))))) (b 28 (b 26 (b 25 (l (L z0 (a (a z1 (m 4 v12)) v17))) (l (L z0 (d (a (d (m 4 v7) v15) (m 4 v16)) v17)))) (b 27 (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v16)))) (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v16))))) (b 30 (b 29 (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v10) v24)) (L z0 (d (d (g v2) v12) v23))))) (l (A (L z0 (a (d (a (d (a v3 v4) v5) v10) v14) (m 2 v23))) (L z0 (a (d (d (a (a (d (a (a (n 2) (m 2 v3)) (m 4 v4)) (m 2 v5)) (m 2 v7)) (m 4 v10)) (m 2 v15)) v16) (m 8 v23)))))) (b 31 (l (A (L z0 (g v14)) (L z0 (a (d (a (d (a v3 (m 2 v4)) v7) v15) v16) (m 4 v23))))) (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v18))))))))) (b 48 (b 40 (b 36 (b 34 (b 33 (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19)))) (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19))))) (b 35 (l (L z0 (a (d (d (a (d v3 v5) (m 2 v10)) v12) (m 2 v14)) v20))) (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v14) v21))))) (b 38 (b 37 (l (A (L z0 (d v18 v19)) (L z0 v18))) (l (A (L z0 (d v19 v20)) (L z0 (d v19 v21))))) (b 39 (l (L z0 (a z1 v13))) (l (L z0 (a (d (a (d (d (a (a (d (d (m 6 v0) (m 4 v1)) (m 2 v2)) v3) (m 11 v4)) (m 4 v5)) v6) (m 28 v7)) (m 6 v8)) (m 3 v25))))))) (b 44 (b 42 (b 41 (l (L z0 (a v13 v26))) (l (L z0 (d z1 v27)))) (b 43 (l (L z0 (d z1 v28))) (l (L z0 (a (d (a v13 v19) v21) v28))))) (b 46 (b 45 (l (A (L z0 (a (g v3) v6)) (L z0 (d (a (g (n 2)) v3) v6)))) (l (A (L z0 (g v2)) (L z0 (a (g z1) v2))))) (b 47 (l (A (L z0 (d (g z1) v13)) (L z0 v13))) (l (L z0 (d (d (d v0 (m 2 v5)) (m 2 v10)) (m 2 v26)))))))) (b 56 (b 52 (b 50 (b 49 (l (A (L z0 (d (g v0) (m 2 v7))) (L z0 (a (a (g (n 2)) v0) (m 2 v7))))) (l (L z0 (d (a v9 v14) v28)))) (b 51 (l (L z0 (a (a (a (d (g (n 4)) v0) (m 2 v3)) (m 4 v23)) (m 2 v27)))) (l (L z0 (a (a (d (a (a (a (d (d (d (m 7 v0) (m 3 v1)) (m 6 v2)) v4) (m 2 v5)) (m 24 v7)) (m 3 v25)) (m 2 v10)) (m 2 v11)) (m 2 v13)))))) (b 54 (b 53 (l (L z0 (a (a (d (a (d (a (d (a (a (d (d (m 12 v0) (m 4 v1)) (m 10 v2)) v3) (m 4 v4)) v6) (m 49 v7)) (m 8 v8)) (m 4 v25)) (m 2 v10)) v12) (m 2 v13)))) (l (L z0 (d z1 v7)))) (b 55 (l (L z0 (d z1 v8))) (l (A (L z0 (g v8)) (L z0 (d v7 z1))))))) (b 60 (b 58 (b 57 (l (A (L z0 (g v15)) (A (L z0 (g v23)) (L z0 (d (d v5 (m 2 v4)) z1))))) (l (A (L z0 (a (g v18) (g z1))) (L z0 (d v18 z0))))) (b 59 (l (L z0 (a z1 v5))) (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (g v16)) (L z0 (d (d (a v0 (m 2 v7)) v16) z1)))))))) (b 62 (b 61 (l (A (L z0 (d (d v25 v4) (m 2 v14))) (L z0 (d (d v25 v4) (m 2 v23))))) (l (A (L z0 (d z0 (d v10 v12))) (L z0 (d (d v10 v12) (n 16)))))) (b 63 (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (d v3 (n 2))) (A (L z0 (g v3)) (A (L z0 (a v0 z1)) (A (L z0 (d (g v0) (n 3))) (L z0 v10)))))))) (l (T (a (a (d (a (d (a (d (a (a (d (d (m 21 v0) (m 8 v1)) (m 22 v2)) (m 8 v3)) (m 5 v5)) (m 8 v6)) (m 70 v7)) (m 13 v8)) (m 10 v25)) (m 12 v10)) (m 33 v11)) (m 13 v13)) z0))))))))
def c:=u 22 23 0x24803c1811181ec022810801ec321e90501ec300511f8a00381b11408440ca51018604620c11080c41a2671a82446c0501e8584280790b01c4681811583645e
def e:=u 14 9 0x1402816a42430ca03830ba060905946a
def f:=u 19 19 0xd0881a0f01c64068a4310801a3f120382e8a060180c2060141ca680c21199383711474060f4550b032150bc5e
def h:=u 14 10 0x500a05a9080c3280e0c2e818241651aa07a
def i:=u 14 7 0xc3e502a4082181048c1ba07c
def j:=u 12 2 0x85a838
def k:=u 13 3 0x30628d487c
def o:=u 13 3 0x21820dc87c
def q:=u 14 8 0x508941e30da4506180c16817145e
def r:=u 12 3 0x858c1087c
def t:=u 12 2 0xc6c87c
def w:=s 62 o (s 62 k i)
def _p:IntSum67.Proof:=(s 55 (s 45 (s 48 (s 46 q (s 57 (s 36 (s 61 (s 37 (u 22 18 0x7ec1288a05a025139aac3e551051fb4441491f8ad440ace183550489a1031544128a9018df4668b8172fc06e7701e81f468) (u 21 21 0x354226a025351119a884c3541e1f2000e01680a89c78c3e24e0a0491f8528809d8609302422d03093824024061ba331f0171980dc35072)) (u 24 23 0x2fc4220364022fc41e29c05a03b44e1f743e0364320fbc142fc40a0364300de47e1f74405f84506ce0603ee0486af40c023c12f804062a14669b406e0de07a0064682fc45e)) (u 12 2 0x848872)) (u 20 15 0x2e4003f05a00c4e1543e2240a0a47e044364fc0c04416c24061a4664e05c7f06e2a07214c2a))) (u 18 19 0x342231118c4260d079140054168144c311500c4e0d028147e481807c0c8501864421d068a06e311588c2a)) (s 60 (s 48 (s 28 j (s 28 e (s 61 h f))) (s 28 j (s 28 (u 20 21 0x24422484462441e0e4001344c0544e9042409c140747e90038214365d8601540c17c161e410e740648462244423d06e3707848456) (s 61 (u 20 23 0x28422504462841e0b44c0ac64154520444e6842005c140747e9203823c36678601e41634410e740650462284424306e330789207a504560742a) (u 19 22 0xba112e4462e83c2f190ba2918420088fd180e004302040c12839f9019723117442068cc991a9a03717078080f5290b1722b0842a))))) (s 48 (s 28 j (s 28 e (s 61 h f))) (s 28 j (s 28 (u 25 23 0x99d088a3488c51a426133a0f03bd130a348a8120c64120a2900711391d884808747e47601c08850d8d170c022141620e208425501851a88406946631983709041e0a348ac17642a) (s 61 (u 20 23 0xa42228446284260a41e1b44c2845411c64234520c4200747e520380fc36410600fc1638410cf406144420c4660b41a5b06e5207a284562242a) (s 30 c (u 22 25 0x684222a80f1424465090986841e5091503d4641e91482ac320ab0c01c47e7a80e07fc042681802440c2f104372406285108154660cd0696c06e3641e01c07a5710b142456)))))))) (s 61 (s 37 (s 56 (u 12 3 0xc0286e870) (s 56 (s 48 (s 36 (u 15 13 0x204a280450f861914144889102061720604090505a837207a) (s 44 (s 30 (s 28 (u 18 20 0xd00f01402210f80c3235050247eb00e08436691400c2e40121040c5505a240629069a46cc41b88434510a8d45e) (s 28 (s 62 t (s 62 (u 18 22 0x812a003c25008e424130c88c1409110247e380e10450130b8a860410309c16e1018144215198d06e081e9a07c150a8845e) (s 62 r (s 62 (u 19 22 0x200256803cb08487b0f9520a40444088fd600e22e1b344507a09081030de0b0a4064088451069a2365606e800f5381f142151a45e) w)))) (s 62 t (s 62 (u 18 22 0x812a003c25008e420130c88c1409110247e380e10450130b8a860410309c16e1018144215198d06e401e9a07c150a8845e) (s 62 r (s 62 (u 19 23 0x80129a01e08c18168c859148861f1541440888091f9601c24436348a08412082060f4162088429068d2361506e980f4f41f0a2150d45e) w)))))) (s 62 t (s 62 (s 28 (u 19 22 0xd2113004a3483c5b0f8620a30444088fd600e11e1b344505a090810311e0b2a406308845106b00373007a680f8110d142151a45e) (s 28 (u 19 25 0x2004a340789d00962120d43e418642105102220247e58070691410617500603409041033020b0e4062088491069583768070400f4681f0a2150d45e) (u 19 24 0x40094680f13a010d43e418642105102220247e58070691410617500603409041033020b0e406208849106958373c070980f4681f0a2150d45e))) (s 62 r (s 62 (s 28 (u 19 23 0x80128d01e0cc182187c2105102220247e58070650d8d2021a45042090410304a091044248834691b2d83768070400f4ac1f0a2150d45e) (s 28 (u 19 24 0x40094680f0560c2c4242187c2105102220247e58070910d8d2021a4504209041030120b1044248834691b2283768070400f5041f0a2150d45e) (u 19 23 0x80128d01e0ac182187c2105102220247e58070910d8d2021a4504209041030120b1044248834691b228373c070980f5041f0a2150d45e))) w))))) (u 14 11 0x14025038c3e30ca40830ba8604121058905a06e))) (s 28 (u 18 24 0xd088a04a19118341e1d1300c6405148141429110147e580e0143656180840c85018646221108541a351b1606e081c0a07a19158a42a) (s 28 (u 18 23 0x542220128844615078544c590908444051f960381b0d8e8601b058841085018846221108341a351b0a06e201e8242821158842a) (u 18 23 0x542220128844615078544c590808444051f960381b0d8e8601b058841085018846221108341a351b0a06e781e8242821158842a)))) (s 28 (u 19 17 0xd4221a83c1306022270c40a048fc900e0061b1a450188180305a12030246c080dc681c042150d45e) (s 28 (s 45 (u 19 17 0xd4221a83c90168260c0444e18814091f8061b1a450188180305a12030246c080dc681c042150d45e) (s 48 e (u 20 19 0x1804a3444c0544e4e42406414184440447e4e0380dc362e86007c161b410844060c4421646c0506e280701807a1942a))) (s 29 (u 19 21 0xd4220680435078222701c3209828091f9201c1203a0786c691400e170541618821090182a350246c460e0901e842150d45e) (u 19 21 0xd4221880435078222701c32048fc900e0241d03c36348a0070b84a060541606821090182a350246c460e0901e842150d45e)))))) (s 48 (s 46 q (s 45 (u 17 19 0x7088c094644632130707960b494180e05031f888181c1686030d1085834685c36362a1b81868542a) (s 28 j (s 28 e h)))) (s 28 (u 17 20 0xa1106129088c84260a0f1b15018fcb038061b2818088180c1686031110858346c6c6037091d0d8ac542a) (s 28 (u 18 21 0x54220c129044641098541e351516424051f960381b0d8e8601b05884108501884420d068d46c281b8242835158842a) (u 18 22 0x15088304a41119042615078d45459080147e580e06c363a1806c1621042140621108341a351b0a06e581e8242835158842a))))) (s 28 (u 18 17 0x6c221b0781c18091386c0a051f9203835140640c85018d41a051b0186e041e8142c110a86c5e) (s 28 (u 21 22 0x328449c4464e213065079388a804c4e7fa120311f9fe0700e4362c606039058068218c40627221139069028d81c4746983d34d0b1388ac6ac2a) (s 30 c (s 45 (u 18 15 0x1205a07060244e051f8d45019032140635068146c201b8d474041e8142c110a86c5e) (s 59 (u 12 2 0xc6c876) (s 59 (u 23 25 0x29422114078541118a821302941e2a08a808b0c81161802447e45007019f0101a2280bf40c0c2821151018542210284661dc8342a41b8ea03b02407a3848585411587821501a45e) (s 59 (u 22 21 0x624221880f0094021890787a05a1ad0c86b4300911f9880384991412040cfd9018574661a10682946a7511b1728760901e80dc3418d0a89345e) (u 20 24 0x4c221103c34446064023442604c1e344541442017432174300447e5803813c0c0cc10844061a4422541a3446c1a86e540760407a03434344562842a))))))))))
end _IS166_8
set_option maxHeartbeats 14000000 in
private theorem tree70NqEighthFlat_part13 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (c6:0≤ w+rA)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (L5:0≤ -s∨0≤ -1+s)
 (p4:0≤ -1-w∨0≤ w)
 (x1:0≤ k-2*o-2*R-2*rA)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (m7:0≤ yy+g-rC)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug58:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut1:0≤ (0)-(R-T)∨0≤ (R-T)-(16))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (bad62:21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf w))))) (.branch 21 (.branch 17 (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m))) (.branch 19 (.branch 18 (.leaf π₀) (.leaf xr)) (.branch 20 (.leaf yr) (.leaf uu)))) (.branch 25 (.branch 23 (.branch 22 (.leaf zz) (.leaf y)) (.branch 24 (.leaf g₁) (.leaf zd))) (.branch 27 (.branch 26 (.leaf P) (.leaf rA)) (.branch 28 (.leaf rB) (.leaf rC))))))
  _IS166_8._t
  _IS166_8._p
  ⟨⟨⟨⟨⟨⟨L,F⟩,⟨c2,j⟩⟩,⟨⟨c3,b2⟩,⟨d9,a0⟩⟩⟩,⟨⟨⟨h3,e2⟩,⟨a9,h⟩⟩,⟨⟨Q,p⟩,⟨e7,I⟩⟩⟩⟩,⟨⟨⟨⟨a5,A⟩,⟨a1,G⟩⟩,⟨⟨q,x⟩,⟨r,d3⟩⟩⟩,⟨⟨⟨b8,a8⟩,⟨t,c1⟩⟩,⟨⟨c,c0⟩,⟨D,a7⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨c4,n⟩,⟨b3,E⟩⟩,⟨⟨d8,C⟩,⟨M,Xh⟩⟩⟩,⟨⟨⟨c6,W⟩,⟨U,v⟩⟩,⟨⟨g4,L5⟩,⟨p4,x1⟩⟩⟩⟩,⟨⟨⟨⟨d7,m7⟩,⟨U4,old62⟩⟩,⟨⟨score62,plusaug20⟩,⟨plusaug23,plusaug24⟩⟩⟩,⟨⟨⟨plusaug41,plusaug58⟩,⟨plusaug8,plusboost63⟩⟩,⟨⟨pluscross67,pluscut1⟩,⟨plusone62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem tree70NqEighthFlat_part14 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (c6:0≤ w+rA)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (L5:0≤ -s∨0≤ -1+s)
 (p4:0≤ -1-w∨0≤ w)
 (x1:0≤ k-2*o-2*R-2*rA)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (m7:0≤ yy+g-rC)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug58:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut1:0≤ (0)-(R-T)∨0≤ (R-T)-(16))
 (pluscut6:0≤ (-5)-(R)∨0≤ (R)-(-4))
 (pluscut8:0≤ (16)-(R-T)∨0≤ (R-T)-(32))
 (pluseq67b34:0≤ 8-(P+d)∨0≤ (P+d)-(10))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w<0) : False:=by
 rcases v with v|v
 ·exact tree70NqEighthFlat_part12 L F c2 j c3 b2 d9 a0 h3 e2 a9 h Q p e7 I a5 A a1 G q x r d3 b8 a8 t c1 c c0 D a7 c4 n b3 E d8 C M Xh c6 W v g4 L5 p4 x1 d7 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug58 plusaug8 plusboost63 pluscross67 pluscut1 pluscut6 pluscut8 pluseq67b34 pluspolar62 bad62
 ·exact tree70NqEighthFlat_part13 L F c2 j c3 b2 d9 a0 h3 e2 a9 h Q p e7 I a5 A a1 G q x r d3 b8 a8 t c1 c c0 D a7 c4 n b3 E d8 C M Xh c6 W U v g4 L5 p4 x1 d7 m7 U4 old62 score62 plusaug20 plusaug23 plusaug24 plusaug41 plusaug58 plusaug8 plusboost63 pluscross67 pluscut1 plusone62 bad62
namespace _IS166_9
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def c:=d (a v0 (m 2 v7)) v16
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 31 (b 15 (b 7 (b 3 (b 1 (l (L z0 v7)) (b 2 (l (L z0 (a (g v7) v15))) (l (L z0 (d z1 v15))))) (b 5 (b 4 (l (L z0 v11)) (l (L z0 v3))) (b 6 (l (L z0 (d v3 v6))) (l (L z0 v6))))) (b 11 (b 9 (b 8 (l (L z0 (d z1 v6))) (l (L z0 v16))) (b 10 (l (L z0 (d (a (m 2 v5) (m 4 v14)) v16))) (l (L z0 c)))) (b 13 (b 12 (l (L z0 (a v0 (m 2 v7)))) (l (L z0 (a (m (-2) v4) v5)))) (b 14 (l (L z0 (d (a z1 (m 2 v4)) v5))) (l (L z0 (d z1 v22))))))) (b 23 (b 19 (b 17 (b 16 (l (L z0 v23)) (l (L z0 (a (a (a (g v3) (m 2 v5)) v7) v22)))) (b 18 (l (L z0 v24)) (l (L z0 v9)))) (b 21 (b 20 (l (L z0 (a (g v4) v25))) (l (L z0 (a v4 v25)))) (b 22 (l (L z0 (a (a v0 (m 3 v7)) v12))) (l (L z0 (a (d (a z1 (m 4 v10)) v15) v17)))))) (b 27 (b 25 (b 24 (l (L z0 (a (a z1 (m 4 v12)) v17))) (l (L z0 (d (a (d (m 4 v7) v15) (m 4 v16)) v17)))) (b 26 (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v16)))) (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v16))))) (b 29 (b 28 (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v10) v24)) (L z0 (d (d (g v2) v12) v23))))) (l (A (L z0 (a (d (a (d (a v3 v4) v5) v10) v14) (m 2 v23))) (L z0 (a (d (d (a (a (d (a (a (n 2) (m 2 v3)) (m 4 v4)) (m 2 v5)) (m 2 v7)) (m 4 v10)) (m 2 v15)) v16) (m 8 v23)))))) (b 30 (l (A (L z0 (g v14)) (L z0 (a (d (a (d (a v3 (m 2 v4)) v7) v15) v16) (m 4 v23))))) (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v18))))))))) (b 47 (b 39 (b 35 (b 33 (b 32 (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19)))) (l (L z0 (a (d (d (a (d v3 v5) (m 2 v10)) v12) (m 2 v14)) v20)))) (b 34 (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v14) v21))) (l (A (L z0 (d v18 v19)) (L z0 v18))))) (b 37 (b 36 (l (A (L z0 (d v19 v20)) (L z0 (d v19 v21)))) (l (L z0 (a z1 v13)))) (b 38 (l (L z0 (a (d (a (d (d (a (a (d (d (m 6 v0) (m 4 v1)) (m 2 v2)) v3) (m 11 v4)) (m 4 v5)) v6) (m 28 v7)) (m 6 v8)) (m 3 v25)))) (l (L z0 (a v13 v26)))))) (b 43 (b 41 (b 40 (l (L z0 (d z1 v27))) (l (L z0 (a (a v13 v19) v27)))) (b 42 (l (A (L z0 (a (g v3) v6)) (L z0 (d (a (g (n 2)) v3) v6)))) (l (A (L z0 (g v2)) (L z0 (a (g z1) v2)))))) (b 45 (b 44 (l (A (L z0 (d (g z1) v13)) (L z0 v13))) (l (L z0 (d (d (d v0 (m 2 v5)) (m 2 v10)) (m 2 v26))))) (b 46 (l (A (L z0 (d (g v0) (m 2 v7))) (L z0 (a (a (g (n 2)) v0) (m 2 v7))))) (l (L z0 (d (d (d v0 (m 2 v3)) (m 4 v23)) (m 2 v27)))))))) (b 55 (b 51 (b 49 (b 48 (l (L z0 (a (a (d (a (a (a (d (d (d (m 7 v0) (m 3 v1)) (m 6 v2)) v4) (m 2 v5)) (m 24 v7)) (m 3 v25)) (m 2 v10)) (m 2 v11)) (m 2 v13)))) (l (L z0 (a (a (d (a (d (a (d (a (a (d (d (m 12 v0) (m 4 v1)) (m 10 v2)) v3) (m 4 v4)) v6) (m 49 v7)) (m 8 v8)) (m 4 v25)) (m 2 v10)) v12) (m 2 v13))))) (b 50 (l (A (L z0 (d (d (a v3 v15) v7) v16)) (A (L z0 (g v16)) (A (L z0 (d (d (a (a c v6) v15) v7) (n 2))) (L z0 (d z0 (d (a (a c v6) v15) v7))))))) (l (L z0 (d z1 v7))))) (b 53 (b 52 (l (L z0 (d z1 v8))) (l (A (L z0 (g v8)) (L z0 (d v7 z1))))) (b 54 (l (A (L z0 (g v15)) (A (L z0 (g v23)) (L z0 (d (d v5 (m 2 v4)) z1))))) (l (L z0 (a z1 v5)))))) (b 59 (b 57 (b 56 (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (g v16)) (L z0 (d c z1)))))) (l (A (L z0 (d (d v25 v4) (m 2 v14))) (L z0 (d (d v25 v4) (m 2 v23)))))) (b 58 (l (A (L z0 (d z0 (d v10 v12))) (L z0 (d (d v10 v12) (n 16))))) (l (A (L z0 (d (g (n 5)) v10)) (L z0 (d v10 (g (n 4)))))))) (b 61 (b 60 (l (A (L z0 (d (n 16) (d v10 v12))) (L z0 (d (d v10 v12) (n 32))))) (l (A (L z0 (d (n 8) (a v25 v4))) (L z0 (d (a v25 v4) (n 10)))))) (b 62 (l (A (L z0 (d (a (m 2 v5) (m 4 v14)) (m 3 v16))) (B (L z0 (d (d (d (d (a v5 (m 2 v14)) v16) v7) v3) (m 2 v10))) (L z0 (a (a (a (a (d (g v5) (m 2 v14)) v16) v7) v3) (m 2 v10)))))) (l (T (a (a (d (a (d (a (d (a (a (d (d (m 21 v0) (m 8 v1)) (m 22 v2)) (m 8 v3)) (m 5 v5)) (m 8 v6)) (m 70 v7)) (m 13 v8)) (m 10 v25)) (m 12 v10)) (m 33 v11)) (m 13 v13)) z0))))))))
def e:=u 21 24 0x21a10300118fc074c04426021210d070a6800704480fe1807f0b8188f9080362f6020b11304a8143b40ec62031810f8848309c4663c0381701c9cc85416458
def f:=u 18 20 0x6908180466110984246907210540d0201c7c2f0d2844c31028bc14c7018c43e1f06148564f19a10683d0a14458
def h:=u 17 19 0x7080c08c644232120707160a894160e04031f088141c1486030d0f85830685636332a1a018645428
def i:=u 14 8 0x508141c30d244c6168c148159458
def j:=u 12 3 0xc0286886a
def _p:IntSum67.Proof:=(s 29 (s 52 (s 27 (u 21 20 0x5e01d1e9000048b80841e172090311f0b406c044342f2261810283f821524060121f075178048309c06801e19011140428502f458) (s 27 (u 21 21 0x8003a3620000f0582a8b8724222a20f057048188f8720361521a101130c081414c14ad2030550f8328bc0a4184e0340a91405a85020458) (s 57 (u 23 21 0x2fd03a1bc8001331716fa0f09941206c8f86b40d84ca1a14844c3308159250182661f056c5e0558307f81a0ca839036c260308c0265140412140a4458) (s 28 (u 22 22 0x6000e818c021330002e45c31113818c30189048544080630b81847c6600d9280382d102b184062410f84c4183601a0100723010993a42a03118120450) (s 60 (u 25 22 0x1d0c07435340235822703390c03eb82442b40806721702511f142806c14283824b2050a6906a4a880c35843e03022f1cd01a04740e42c30783a1a1324310a80148c06b0450) (s 61 (u 26 23 0x1b7003a0a0900804644e4fa1078282430011902028242e04a91f13e803636e11308be40a99a901802343e1749060a9206805c01c895c0781b2a1e8abe42a0249180372c3201191406dc458) (s 58 (s 59 (u 26 22 0x21d40e8513c022e8f1200e7c5c05370c032b40805370b81a9c7c2de80d81e3038349502aefec06039f0f83edc5e518e1a07a187405be1d835307a10eb0984adc2a009d1801cf450) (u 27 22 0xd7881d0a89402175f89000a11707a1a27026f4301af081009bd0b816be3e1fc8036081a070594102aa7860307c9c3e08d78bc86461a00f283b05af07a1af184c5e150a80362300f93450)) (u 26 22 0x42f40e85924023225138116430289d02011642e04351f11f003608f80e07f4c0a89d1018644c3e0073178125c1828341a02bb072185c1d021a07a217b098fdfc2a01cf180c89450)))))))) (s 27 (u 20 18 0x3403a234161a45c01c4a6841e4c4080447c550360e4341ec0a0e414844061a43e2b466700681a4263445009c28) (s 27 (u 21 19 0x1a00e83782c3445c01a252a9089a083c434080423e2a80d88d8683d40a2360a4210186887c56466458340d1098d08a013428) (s 57 (u 21 19 0x1a00e83782c3445c01a255e9078868100847c5501b11b0d07a81446c14842030d10f8ac8cc8b068550390d1098d08a013428) (s 61 (u 23 23 0xfe00e84760110044e35083c23b0c08020408ec2e0688f86a00d88a22615840ad6880c2010f80e20c249c640c88cc4d01c85f03d0e84260b48541211808022808a458) (s 28 (u 21 22 0x18007418c022422e0630c0628245b4080c6170311f19806cf60382d2056310189087c57418362333161a0100e43107a302131b10a80c8c090450) (u 22 23 0x1bc03a4310087745c09d0c15e40809d0b81447c6e00d872838059130a040aa510187743e205061044666c81a00607219c1e8c84264890a814c323b91400b458))))))) (s 57 (s 27 (s 52 (s 43 (s 45 i (s 35 (u 17 16 0x302331000d8901c123220031f1606ca85a220543018687c2c183434181c818645428) (u 18 18 0xd080c04631108c4240d0711400351200c4a0d020147c540d9205a1f02a1406190f87418281a08c28))) (s 34 (u 17 17 0x8400122e03129083c243c4204051f1206c40443e055501848bc3418282b281a088a02c28) (u 20 15 0x2e40000c4a1543c224080a47c3f036044342a0444fc0a04414c24061a45e4e0567f06814c28))) (s 53 j (s 53 (u 20 20 0x1a4201a03a1a41c2341601c300647c84036174044e44c01c2c3040a34414c6406384184e466900686806a184323c42827458) (u 19 17 0xd4201a8381305822250c408048f8900d8061a1a44c1881403052120302466080d0681a842140d458)))) (s 27 (s 52 (s 43 (s 45 i (s 35 (u 18 24 0xb0808046100e82c1c53000544811171642221100147c580d88c3411010c85a170284c140b03a1406210f8d068201c89426211401428) (u 18 20 0x1b08100464110904241b0708c00351216422051f160361b0d0e85a070286c141b03a1406210f8d068150985428))) (u 19 13 0x24000f82c03128921102c7c2406c4f02a36030645e0583052158ec3405c28)) (s 35 (u 21 26 0x18840500460d01d05d008188382845c6e2110e107831860504400523e3700d8928683244c0c616141029228294a4062821f131061048cccb06828039141140c885019458) (s 42 (s 43 f h) (s 45 (u 14 9 0x1402815242230c203630b205a9051464) (u 18 20 0x15081004641109042415070d44859088147c580d86c343a1686c142103a1406210f8341835198a068090988428))))) (s 52 (s 43 (s 45 i (s 28 (u 19 21 0x54200a83911000822e05c12048f8b00d9b01c07c34300b441028120a424062087c6d060302b1a068580e42909902280a428) (u 19 17 0x283a09804691201a250247c4c06c0e0e0c02d03c0a1381d09018ea0c080684c0e40b098121908c28))) (u 19 14 0x120007c160189449078163e12036278151b018322f02c18290ac761a0903905c28)) (s 35 (u 21 25 0xc420280230680e82e8040c41c1422e45107831860504400523e3700d8928683244c0c616141029228294a4062821f131061048cccb06896039141140c885019458) (s 28 (u 22 21 0x374021b70586845c0191281bc300ab0481047c5500d97a03804d0d01bc2c1e902856c148410186843e495060ac46674c1a1540723411408e428) (s 41 (s 42 (s 43 f h) (s 45 (u 14 10 0x500a0549078c3080d8c2c816a4145192072) (u 19 22 0x421020046408842d00902120841c34890091f1601b058380f868a01681029024142481d09018821f15418348cc841a1603914428))) (u 21 21 0x1b4200ba0106d0704c8900940c016180311f09006c090381b22600b0b0d20a401414a62030811781c8309c466130341201c8308501b458))))))) (s 27 (u 19 17 0x13420268380b0582e2513408068f8c80d932261240ac680c9506012330307205854031805e1413458) (s 27 (u 18 15 0xd448031295422051f150361f028941485018741805190a466241c8942a0d0c88c28) (s 61 (s 56 (u 22 23 0x5803a0790001e448169138224300090202242e0411f1600360d90105844c20102a104060b50f808418341198a00701301c83987a4910a829c321691402c458) (s 35 (s 52 (u 23 24 0x2e808c6900e8742000e844821889c1f30c0ba22007cc2e0508f8dc00d893e0201444c15081426103a9420314043e1b88308201a0c803804c0720340f4cf90a88622800a458) (u 23 24 0x46808caa00e87c22408645c1c38608d110070e1703447c8f006c71b0105022611040a12081dad1018d021f1a44185488ccc401a1040380480720940f4db90a886228050458)) e)) (s 52 (s 56 (s 28 (u 21 21 0x18c0262e0012117031860314122da040630b8188f8cc0367b01c16902b1880c4843e2ba0c1b01a0c00e0080721883d1b10a80c8c090450) (s 58 (s 59 (u 26 21 0x513c022e8f1200e7c5c05370c032b40805370b81a9c7c2de80d81e3038349502aefec06039f0f83edc5e518e1a043a8701e861d016f8760d4c1e84adc2a009d1801cf450) (u 27 21 0xa89402175f89000a11707a1a27026f4301af081009bd0b816be3e1fc8036081a070594102aa7860307c9c3e08d78bc86461a06bc43801e50760b5e0f45e150a80362300f93450)) (u 26 21 0x5924023225138116430289d02011642e04351f11f003608f80e07f4c0a89d1018644c3e0073178125c1828341a085e8700aec1c861707408681e8fdfc2a01cf180c89450))) (s 28 (u 22 23 0x47c200c40e847c1c5cb0009045c0c50c0024122770203142e0611f1980369280e0b440ac610189043e439060d80683001c0100722441e8d842a03118120450) (s 53 (s 35 (s 43 (s 49 (u 21 24 0x252100a00e894839504002022e4410788586042c2e0423e2c00d8d88984040e842031010f9080ad220623403441e1a9180e44007b282130c90a9008a036458) (s 49 (u 19 25 0xd4201008c2a0e846010d41c1089c4d0c05604084402685c051f0b01b2a44c1081485018421f05c184a0ad0618868340fc6c140e0b81c8422815458) (s 49 (u 19 22 0xf01d53c00078b8a51388a181142e068f9080d8141c1440a7f81d8d018c21f14418120acee18938344386a3c0e0081c8c03db0450) (s 58 (s 59 (u 21 21 0x3183a0aa01165120278b819c0807a3e2040d81b0704cc0ad620304f0f8438bc2341815c3130c1a0630e0678740c43b04e1ecd185427450) (u 22 22 0x12118c483a49313804c400611f1ad0360120e08140ac2d01894c3e01b17874418016158390624201a08286a3121c0100762401edbbc2a01918124c50)) (u 19 22 0x40231403a04890611383e0408440048f8b00d8041c03c0a8480c410f85a0c0c862340d01a1a8a03802872070e8201edb61518450))))) (u 20 22 0x5c0463d03a044001b4305c4401b42e07c7c820360103827c0a1140ef7c062e43e27c185a856458682006a3d070050722e07a73c2a03c60)) e) (s 53 (u 20 23 0x4b83a5b40007c5c114301142e0847c3d0363ac043444c0a40a3540ee540607c3e11c5e3941860068a406a17870080720787b014600f4501a458) (s 35 (s 60 (u 18 23 0x30463c0e8d40009170944e0b0c034400b0b8147c580d8cc0415028340e85018843e341a0506a3c1c04072141e0507b4d0a8d450) (s 49 (u 20 24 0x1f0461303a6a40010c5c4e41e184301f4401842e0447c58036494041344c2040e844062043e4e062340682706a23072280780107b3a42a2145009c58) (s 49 (u 20 24 0xf420400461603a12c020f41c01c0028c30194084044028c2e0447c580363444c2040a844062043e6c062340682a06a44072280782007a3a42a1a458) (s 49 (s 59 (u 18 23 0x4846120e83c004f1380c30131000c2e071f210360c0e0dc0a0303b1c06310f820624e1a0d86a121c060762a1e0787b770a93c50) (u 21 23 0x90118f0074604000722e201138238602444008e170311f21006c0a038296021410282081d8c4063021f2701a0a00d4780700403b0f01eddc8549c450)) (u 19 21 0x90463c0740f171022714408128800d1f2101b02838028081b0531a031843e300c49c1a0a0351e070040e43c1ee6a1527450))))) e))))) (s 35 (s 53 j (s 53 (u 23 24 0x3c08c5b00e80f22e04644e09d8600791002761702247c21806c4770106c2260e040e8c480c1410f8c120c03a4660380d10b01a82003903207b12884c0c11804122806c458) (s 28 (s 56 (u 22 21 0x3a4022711700944a0e90c06cc122d30203a42e0611f1fe0368dc0e0b740ac610189c43e409199ef86838a1a8d50700401c87b87a4990a938450) (u 21 22 0xd50744e45c026250750c002824254080ea170311f1fe06cb103826e0216f02b1880c4e43e40a334401a14d0d46a870040390221e9268549c450)) (s 56 (u 21 22 0x4808cacc022522e02113841860e0408122200830b8188f9080362301c18102b1880c6043e4e2334321a0a00d478070040390f01e9648549c450) (s 55 (u 12 2 0xc6686e) (s 55 (u 21 23 0x90118f00740e45c402270470c04888011c2e0623e4200d81407052c042820504103b1880c6043e300341401a9380dc78070040390f01eddc8549c450) (s 55 (u 20 24 0xf420400461603a12c020f41c28c30194084044028c2e0447c580363444c2040a844062043e34466018682a06a6c06e440722007a3a42a284281a458) (u 20 23 0x120463c03a0745c4044e26c301244026c2e0647c84036050380bc042840a0840ec64063043e4e466300682806a7706e3c070040721e07b4e450)))))))) (u 21 24 0x8a1030011884074c0442602120450713089010c30086170311f21006c31c04022260bd0286281d8c4063021f1f9061388cc490681a0393e90a8f085002458))))))))
end _IS166_9
set_option maxHeartbeats 14000000 in
private theorem tree70NqEighthFlat_part15 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (c6:0≤ w+rA)
 (W:0≤ 1-rB)
 (v:0≤ w+yr+rB)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (L5:0≤ -s∨0≤ -1+s)
 (p4:0≤ -1-w∨0≤ w)
 (x1:0≤ k-2*o-2*R-2*rA)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (U4:0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut1:0≤ (0)-(R-T)∨0≤ (R-T)-(16))
 (pluscut6:0≤ (-5)-(R)∨0≤ (R)-(-4))
 (pluscut8:0≤ (16)-(R-T)∨0≤ (R-T)-(32))
 (pluseq67b34:0≤ 8-(P+d)∨0≤ (P+d)-(10))
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf w))))) (.branch 21 (.branch 17 (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m))) (.branch 19 (.branch 18 (.leaf π₀) (.leaf xr)) (.branch 20 (.leaf yr) (.leaf uu)))) (.branch 24 (.branch 22 (.leaf zz) (.branch 23 (.leaf y) (.leaf g₁))) (.branch 26 (.branch 25 (.leaf zd) (.leaf P)) (.branch 27 (.leaf rA) (.leaf rB))))))
  _IS166_9._t
  _IS166_9._p
  ⟨⟨⟨⟨⟨L,⟨F,c2⟩⟩,⟨⟨j,b2⟩,⟨d9,a0⟩⟩⟩,⟨⟨⟨h3,e2⟩,⟨a9,h⟩⟩,⟨⟨Q,p⟩,⟨e7,I⟩⟩⟩⟩,⟨⟨⟨⟨a5,A⟩,⟨a1,G⟩⟩,⟨⟨q,x⟩,⟨r,d3⟩⟩⟩,⟨⟨⟨b8,a8⟩,⟨t,c1⟩⟩,⟨⟨c,c0⟩,⟨D,a7⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨n,b3⟩,⟨E,d8⟩⟩,⟨⟨C,M⟩,⟨Xh,c6⟩⟩⟩,⟨⟨⟨W,v⟩,⟨g4,L5⟩⟩,⟨⟨p4,x1⟩,⟨d7,U4⟩⟩⟩⟩,⟨⟨⟨⟨old62,score62⟩,⟨plusadv12,plusaug20⟩⟩,⟨⟨plusaug23,plusaug24⟩,⟨plusaug41,plusaug8⟩⟩⟩,⟨⟨⟨plusboost63,pluscross67⟩,⟨pluscut1,pluscut6⟩⟩,⟨⟨pluscut8,pluseq67b34⟩,⟨pluspolar62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
namespace _IS166_10
open ProximityPrize.SubmissionBinaryLower.IntSum67.S
@[reducible] def _t:Lean.RArray IntSum67.Formula:=(b 28 (b 14 (b 7 (b 3 (b 1 (l (L z0 v7)) (b 2 (l (L z0 (a (g v7) v15))) (l (L z0 (d z1 v15))))) (b 5 (b 4 (l (L z0 v11)) (l (L z0 v3))) (b 6 (l (L z0 (d v3 v6))) (l (L z0 (d z1 v6)))))) (b 10 (b 8 (l (L z0 v16)) (b 9 (l (L z0 (d (a (m 2 v5) (m 4 v14)) v16))) (l (L z0 (d (a v0 (m 2 v7)) v16))))) (b 12 (b 11 (l (L z0 (a v0 (m 2 v7)))) (l (L z0 (a (m (-2) v4) v5)))) (b 13 (l (L z0 (d z1 v22))) (l (L z0 v23)))))) (b 21 (b 17 (b 15 (l (L z0 (a (a (a (g v3) (m 2 v5)) v7) v22))) (b 16 (l (L z0 v24)) (l (L z0 v9)))) (b 19 (b 18 (l (L z0 (a (g v4) v25))) (l (L z0 (a v4 v25)))) (b 20 (l (L z0 (a (a v0 (m 3 v7)) v12))) (l (L z0 (a (d (a z1 (m 4 v10)) v15) v17)))))) (b 24 (b 22 (l (L z0 (a (a z1 (m 4 v12)) v17))) (b 23 (l (L z0 (d (a (d (m 4 v7) v15) (m 4 v16)) v17))) (l (L z0 (a (a (m (-2) v1) (m 4 v7)) (m 3 v16)))))) (b 26 (b 25 (l (L z0 (a (a (a (m 2 v3) (m 2 v7)) (m 4 v10)) v16))) (l (A (L z0 (g v2)) (A (L z0 (d (d (g v2) v10) v24)) (L z0 (d (d (g v2) v12) v23)))))) (b 27 (l (A (L z0 (g v14)) (L z0 (a (d (a (d (a v3 (m 2 v4)) v7) v15) v16) (m 4 v23))))) (l (L z0 (d (a (d (d v0 (m 2 v3)) (m 4 v10)) (m 4 v11)) (m 2 v18))))))))) (b 42 (b 35 (b 31 (b 29 (l (L z0 (a (d (a (d (a v1 (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19)))) (b 30 (l (L z0 (d (a (d (a (d (g v1) (m 2 v3)) v5) (m 4 v10)) (m 2 v14)) (m 2 v19)))) (l (L z0 (a (d (d (a (d v3 v5) (m 2 v10)) v12) (m 2 v14)) v20))))) (b 33 (b 32 (l (L z0 (a (d (a (d (d v3 v5) v9) v10) v14) v21))) (l (A (L z0 (d v18 v19)) (L z0 v18)))) (b 34 (l (A (L z0 (d v19 v20)) (L z0 (d v19 v21)))) (l (L z0 (a z1 v13)))))) (b 38 (b 36 (l (L z0 (a (d (a (d (d (a (a (d (d (m 6 v0) (m 4 v1)) (m 2 v2)) v3) (m 11 v4)) (m 4 v5)) v6) (m 28 v7)) (m 6 v8)) (m 3 v25)))) (b 37 (l (L z0 (a v13 v26))) (l (L z0 (d z1 v27))))) (b 40 (b 39 (l (L z0 (a (d (a v13 v19) v21) v27))) (l (A (L z0 (g v2)) (L z0 (a (g z1) v2))))) (b 41 (l (A (L z0 (d (g z1) v13)) (L z0 v13))) (l (L z0 (d (d (d v0 (m 2 v5)) (m 2 v10)) (m 2 v26)))))))) (b 49 (b 45 (b 43 (l (A (L z0 (d (g v0) (m 2 v7))) (L z0 (a (a (g (n 2)) v0) (m 2 v7))))) (b 44 (l (L z0 (d (a v9 v14) v27))) (l (L z0 (a (a (d (a (a (a (d (d (d (m 7 v0) (m 3 v1)) (m 6 v2)) v4) (m 2 v5)) (m 24 v7)) (m 3 v25)) (m 2 v10)) (m 2 v11)) (m 2 v13)))))) (b 47 (b 46 (l (L z0 (a (a (d (a (d (a (d (a (a (d (d (m 12 v0) (m 4 v1)) (m 10 v2)) v3) (m 4 v4)) v6) (m 49 v7)) (m 8 v8)) (m 4 v25)) (m 2 v10)) v12) (m 2 v13)))) (l (L z0 (d z1 v7)))) (b 48 (l (L z0 (d z1 v8))) (l (A (L z0 (g v8)) (L z0 (d v7 z1))))))) (b 52 (b 50 (l (A (L z0 (g v15)) (A (L z0 (g v23)) (L z0 (d (d v5 (m 2 v4)) z1))))) (b 51 (l (A (L z0 (a (g v18) (g z1))) (L z0 (d v18 z0)))) (l (L z0 (a z1 v5))))) (b 54 (b 53 (l (A (L z0 (d v8 (n 2))) (A (L z0 (g v8)) (A (L z0 (g v16)) (L z0 (d (d (a v0 (m 2 v7)) v16) z1)))))) (l (A (L z0 (d z0 (d v10 v12))) (L z0 (d (d v10 v12) (n 16)))))) (b 55 (l (A (L z0 (d (a (m 2 v5) (m 4 v14)) (m 3 v16))) (B (L z0 (d (d (d (d (a v5 (m 2 v14)) v16) v7) v3) (m 2 v10))) (L z0 (a (a (a (a (d (g v5) (m 2 v14)) v16) v7) v3) (m 2 v10)))))) (l (T (a (a (d (a (d (a (d (a (a (d (d (m 21 v0) (m 8 v1)) (m 22 v2)) (m 8 v3)) (m 5 v5)) (m 8 v6)) (m 70 v7)) (m 13 v8)) (m 10 v25)) (m 12 v10)) (m 33 v11)) (m 13 v13)) z0))))))))
def c:=u 23 25 0x3e41c1540687810f8f021003e4183c08940390d81561602ac2a0508dcaa00c83fe0201c0401b8814141032782030f043a27882c5a01803003503642249484c051168f022610a424
def e:=u 19 23 0x350710021044021a830b0138b60a0242c10820810f0123706c3034890090a0820506c128480c410e8520b1a45e680c0801a8a2120d452
def f:=u 14 10 0x500a04e9068c2c80c8c288152412517206a
def h:=u 14 9 0x1402813a41e30b203230a2054904945c
def i:=u 12 2 0x84e832
def j:=u 14 8 0x507141830c24486150c128141452
def _p:IntSum67.Proof:=(s 48 (s 39 (s 42 (s 40 j (s 50 (s 32 (s 53 (s 33 (u 22 18 0x7ec1088a04e025119aac36551041fb43c1491b8ad438ace153550409a10295440e8a9018df4588b8142fc0607701a81f45a) (u 21 21 0x3541c6a0213510f9a8840354181f2000e01380a88c78c3624e080491b8528709d8549302022d0289381c024061ba2c1f0141980c035064)) (u 24 23 0x2fc41c0364022fc41829c04e03b4461f743603642c0fbc102fc40803642a0de46e1f74385f84486ce0543ee0406af40a023c0ef804062a14589b40600de06a00645a2fc452)) (u 12 2 0x840864)) (u 20 15 0x2e4003f04e00c4615436224080a46e044304fc0a04412c24061a4584e0507f0602a06414c24))) (u 18 19 0x341c310f8c4200d0611400541381444311280c460d020146e481507c0a85018643a1d058a060311308c24)) (s 26 (s 25 i (s 25 (u 21 22 0x3c0068b843e41a01115001bc09df641e20e16129040208ddf6032202181070a1f88248040cfc2032e1158b88740c458680300e10897089844424) (u 26 23 0x25c403438e90f81654020df81398d641a05950b05e2c1005950a813a46e63580c804ec30245102809d40c9c01018e3a4561c750e80bd4583be81804a84224c8d09801f45a38e91304e9424))) (s 42 (s 25 i (s 25 h (s 53 f (u 20 21 0x1241c0a034124180404e02c2c0840802c2a0646e2803207c042e4482d0543040aa640610458084164e0600606a244260c42417452)))) (s 25 i (s 25 (u 21 21 0x3441c3421f1a108068830234003422500d1195483c0846e550190b30c0d30a81840a166090950321080c3443a2b0300d1088d089813424) (s 53 (u 22 23 0x9741c10c0d13843e4e1080974182c50013844a025118f241a0611b9fe0322170c0434045fe15042c122dd033184062710e80a416408181fe06a3550893844c) (s 54 (s 32 (u 24 26 0x79c1c10f83440543e405420079c1840544a0f74360a0c2c0a0c2a06b46e43e03206f4041ee040294c0a09640c8e040610bc3a087c58217c1640306006b06a07b86c1f9c2602dc5a40544c1e1c24) c) (s 32 (u 23 26 0x1720e0b803445087c8a10801720c22844a03486c0d30b01a61503046e5c006420f0101a0200f640a0e08196d10187d21d00a45832882c6801803203501a06c4b084c0691691422615a424) c)))))))) (s 53 (s 33 (s 25 (u 19 23 0x350710021044021a8305b05012160841040878091b9601906c3034890090a0820506c128480c410e8520b1a45e680c0801a8a2120d452) (s 25 (s 39 e (s 42 h (u 18 23 0x541c20108843e15060544459078843c051b960321b0c0e8541b048840c850188456210e8341635178a060201a82422211308424))) (s 39 e (s 42 f (u 18 23 0x541c20108843e15060544459068843c051b960321b0c0e8541b048840c850188456210e8341635178a060781a82422211308424))))) (s 42 (s 40 j (s 39 (u 17 19 0x7070c084643e321007061609c94140e04031b888141c1286030d0e8582c6850362f2a180185c5424) (s 25 i (s 25 h f)))) (s 25 (u 17 20 0xa0e06109087c84200a0c1b12818dcb03206182815088140c128603110e8582c6c5e603009198d8985424) (s 25 (u 18 21 0x541c0c109043e41080541835129641e051b960321b0c0e8541b048840c85018843a0d058d45e281802422351308424) (u 18 22 0x150703042410f9042015060d44a59068146e580c86c303a1506c12210321406210e8341635178a060581a82422351308424))))) (s 25 (u 18 17 0x6c1c1b0601c14091186c08051b9203235120640a85018d416051781860041a81426110906c52) (s 25 (u 21 22 0x328389c43e4e2100650613889404c467fa0f0311b9fe0640e4302c605039048068198c4062721d139059028bc1c4666983534d099388986ac24) (s 26 (u 22 23 0x2480341810f81ec022810681ec2c1e90401ec2a0511b8a00321b11208440aa51018604560c10e80c4162671702445e0501a8584220790981c45a18113036452) (s 49 (u 12 3 0xc02860862) (s 49 (s 52 (u 12 2 0xc5e868) (s 52 (u 17 23 0x200d0287c14200a25090b04854146e381919010e890840ce203030e858b07c16503064189a0d0106a06110513048483c52) (s 52 (u 22 21 0x6241c1880d0624181330b04cc2a0911b90e0320570112644848102bf640615d16068416751178480601e8188f88680901a80dc2e18d09093452) (u 20 24 0x4c1c110343443e064023442004c183444a1441a1742c1742a0446e5803213c0a0cc0c844061a43a254163445e1a860540680406a0342e3444c28424)))) (u 24 25 0x4941c16203430043e30042004941830044a028446058c2c058c2a04446e588032109c040744480df40a11940c8c440618043a28445e0b106035606204406a46a42630044c23042403a452))))))))
end _IS166_10
set_option maxHeartbeats 14000000 in
private theorem tree70NqEighthFlat_part16 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rC:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (c6:0≤ w+rA)
 (U:0≤ 1-rC)
 (v:0≤ w+yr-zz+rC)
 (L5:0≤ -s∨0≤ -1+s)
 (p4:0≤ -1-w∨0≤ w)
 (x1:0≤ k-2*o-2*R-2*rA)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (m7:0≤ yy+g-rC)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug58:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscut1:0≤ (0)-(R-T)∨0≤ (R-T)-(16))
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w<0) : False:=by
 exact IntSum67.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf w))))) (.branch 21 (.branch 17 (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m))) (.branch 19 (.branch 18 (.leaf π₀) (.leaf xr)) (.branch 20 (.leaf yr) (.leaf uu)))) (.branch 24 (.branch 22 (.leaf zz) (.branch 23 (.leaf y) (.leaf g₁))) (.branch 26 (.branch 25 (.leaf zd) (.leaf P)) (.branch 27 (.leaf rA) (.leaf rC))))))
  _IS166_10._t
  _IS166_10._p
  ⟨⟨⟨⟨⟨L,⟨F,c2⟩⟩,⟨⟨j,b2⟩,⟨d9,h3⟩⟩⟩,⟨⟨e2,⟨a9,h⟩⟩,⟨⟨Q,p⟩,⟨I,a5⟩⟩⟩⟩,⟨⟨⟨A,⟨a1,G⟩⟩,⟨⟨q,x⟩,⟨r,d3⟩⟩⟩,⟨⟨b8,⟨a8,t⟩⟩,⟨⟨c1,c⟩,⟨D,a7⟩⟩⟩⟩⟩,⟨⟨⟨⟨c4,⟨n,b3⟩⟩,⟨⟨E,d8⟩,⟨C,M⟩⟩⟩,⟨⟨Xh,⟨c6,U⟩⟩,⟨⟨v,L5⟩,⟨p4,x1⟩⟩⟩⟩,⟨⟨⟨d7,⟨m7,old62⟩⟩,⟨⟨score62,plusaug20⟩,⟨plusaug23,plusaug24⟩⟩⟩,⟨⟨plusaug41,⟨plusaug58,plusaug8⟩⟩,⟨⟨plusboost63,pluscut1⟩,⟨pluspolar62,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem tree70NqEighthFlat_part17 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (c6:0≤ w+rA)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (L5:0≤ -s∨0≤ -1+s)
 (p4:0≤ -1-w∨0≤ w)
 (x1:0≤ k-2*o-2*R-2*rA)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (m7:0≤ yy+g-rC)
 (U4:0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug58:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut1:0≤ (0)-(R-T)∨0≤ (R-T)-(16))
 (pluscut6:0≤ (-5)-(R)∨0≤ (R)-(-4))
 (pluscut8:0≤ (16)-(R-T)∨0≤ (R-T)-(32))
 (pluseq67b34:0≤ 8-(P+d)∨0≤ (P+d)-(10))
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w<0) : False:=by
 rcases v with v|v
 ·exact tree70NqEighthFlat_part15 L F c2 j b2 d9 a0 h3 e2 a9 h Q p e7 I a5 A a1 G q x r d3 b8 a8 t c1 c c0 D a7 n b3 E d8 C M Xh c6 W v g4 L5 p4 x1 d7 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug8 plusboost63 pluscross67 pluscut1 pluscut6 pluscut8 pluseq67b34 pluspolar62 bad62
 ·exact tree70NqEighthFlat_part16 L F c2 j b2 d9 h3 e2 a9 h Q p I a5 A a1 G q x r d3 b8 a8 t c1 c D a7 c4 n b3 E d8 C M Xh c6 U v L5 p4 x1 d7 m7 old62 score62 plusaug20 plusaug23 plusaug24 plusaug41 plusaug58 plusaug8 plusboost63 pluscut1 pluspolar62 bad62
set_option maxHeartbeats 14000000 in
private theorem tree70NqEighthFlat_part18 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (c6:0≤ w+rA)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (L5:0≤ -s∨0≤ -1+s)
 (p4:0≤ -1-w∨0≤ w)
 (x1:0≤ k-2*o-2*R-2*rA)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (m7:0≤ yy+g-rC)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug58:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut1:0≤ (0)-(R-T)∨0≤ (R-T)-(16))
 (pluscut6:0≤ (-5)-(R)∨0≤ (R)-(-4))
 (pluscut8:0≤ (16)-(R-T)∨0≤ (R-T)-(32))
 (pluseq67b34:0≤ 8-(P+d)∨0≤ (P+d)-(10))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w<0) : False:=by
 rcases U4 with U4|U4
 ·exact tree70NqEighthFlat_part14 L F c2 j c3 b2 d9 a0 h3 e2 a9 h Q p e7 I a5 A a1 G q x r d3 b8 a8 t c1 c c0 D a7 c4 n b3 E d8 C M Xh c6 W U v g4 L5 p4 x1 d7 m7 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug58 plusaug8 plusboost63 pluscross67 pluscut1 pluscut6 pluscut8 pluseq67b34 plusone62 pluspolar62 bad62
 ·exact tree70NqEighthFlat_part17 L F c2 j b2 d9 a0 h3 e2 a9 h Q p e7 I a5 A a1 G q x r d3 b8 a8 t c1 c c0 D a7 c4 n b3 E d8 C M Xh c6 W U v g4 L5 p4 x1 d7 m7 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug58 plusaug8 plusboost63 pluscross67 pluscut1 pluscut6 pluscut8 pluseq67b34 pluspolar62 bad62
set_option maxHeartbeats 14000000 in
private theorem tree70NqEighthFlat_part19 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (c6:0≤ w+rA)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (L5:0≤ -s∨0≤ -1+s)
 (p4:0≤ -1-w∨0≤ w)
 (x1:0≤ k-2*o-2*R-2*rA)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (m7:0≤ yy+g-rC)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug58:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut1:0≤ (0)-(R-T)∨0≤ (R-T)-(16))
 (pluscut6:0≤ (-5)-(R)∨0≤ (R)-(-4))
 (pluscut8:0≤ (16)-(R-T)∨0≤ (R-T)-(32))
 (pluseq67b34:0≤ 8-(P+d)∨0≤ (P+d)-(10))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w<0) : False:=by
 rcases a8 with a8|a8
 ·exact tree70NqEighthFlat_part11 L F c2 j c3 b2 d9 a0 h3 e2 a9 h Q p e7 I a5 A c8 a1 G q x r d3 b8 a8 t c1 c c0 D a7 c4 n b3 E d8 C M Xh c6 W U v g4 L5 p4 x1 d7 m7 U4 old62 score62 plusaug20 plusaug23 plusaug24 plusaug41 plusaug58 plusaug8 plusboost63 pluscross67 pluscut1 plusone62 bad62
 ·exact tree70NqEighthFlat_part18 L F c2 j c3 b2 d9 a0 h3 e2 a9 h Q p e7 I a5 A a1 G q x r d3 b8 a8 t c1 c c0 D a7 c4 n b3 E d8 C M Xh c6 W U v g4 L5 p4 x1 d7 m7 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug58 plusaug8 plusboost63 pluscross67 pluscut1 pluscut6 pluscut8 pluseq67b34 plusone62 pluspolar62 bad62
set_option maxHeartbeats 14000000 in
private theorem tree70NqEighthFlat_part20 {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (L5:0≤ -s∨0≤ -1+s)
 (p4:0≤ -1-w∨0≤ w)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (m7:0≤ yy+g-rC)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug58:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut1:0≤ (0)-(R-T)∨0≤ (R-T)-(16))
 (pluscut6:0≤ (-5)-(R)∨0≤ (R)-(-4))
 (pluscut8:0≤ (16)-(R-T)∨0≤ (R-T)-(32))
 (pluseq67b34:0≤ 8-(P+d)∨0≤ (P+d)-(10))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R)
 (bad62:21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w<0) : False:=by
 rcases x1 with x1|x1
 ·exact tree70NqEighthFlat_part4 L F c2 j c3 b2 d9 a0 h3 e2 a9 h Q p e7 I a5 A c8 a1 G q x r d3 b8 a8 t c1 c c0 D a7 c4 n b3 E d8 C M Xh d2 W U v g4 L5 x1 d7 m7 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug8 plusboost63 pluscross67 pluscut1 pluseq67b34 plusone62 pluspolar62 bad62
 ·exact tree70NqEighthFlat_part19 L F c2 j c3 b2 d9 a0 h3 e2 a9 h Q p e7 I a5 A c8 a1 G q x r d3 b8 a8 t c1 c c0 D a7 c4 n b3 E d8 C M Xh c6 W U v g4 L5 p4 x1 d7 m7 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug58 plusaug8 plusboost63 pluscross67 pluscut1 pluscut6 pluscut8 pluseq67b34 plusone62 pluspolar62 bad62
set_option maxHeartbeats 140000000 in
private theorem tree70NqEighthFlat {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE exc:ℤ}
 (L:0≤ i)
 (F:0≤ -i+e)
 (c2:0≤ 1-e)
 (j:0≤ H)
 (c3:0≤ 1-i-H)
 (b2:0≤ a)
 (d9:0≤ a-z)
 (a0:0≤ z)
 (h3:0≤ 1-z)
 (e2:0≤ m)
 (a9:0≤ 2*o+4*g-m)
 (h:0≤ k+2*i-m)
 (Q:0≤ k+2*i)
 (p:0≤ -2*d+o)
 (e7:0≤ 1+2*d-o)
 (I:0≤ 1-y)
 (a5:0≤ g₁)
 (A:0≤ -a+2*o+i+y)
 (c8:0≤ g)
 (a1:0≤ zd)
 (G:0≤ yy)
 (q:0≤ -d+P)
 (x:0≤ d+P)
 (r:0≤ k+3*i+T)
 (d3:0≤ 1+4*R-e+π₀)
 (b8:0≤ 1+4*T+π₀)
 (a8:0≤ a+3*i+2*m-π₀∨0≤ 4*i-e+4*m-π₀)
 (t:0≤ -2*l+4*i+3*m)
 (c1:0≤ 2*a+2*i+4*R+m)
 (c:0≤ -s∨0≤ -s-R-zd∨0≤ -s-T-g₁)
 (c0:0≤ a+d-o+R-g+2*g₁∨0≤ 2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (D:0≤ -g∨0≤ a+2*d-i+e-m+4*g₁)
 (a7:0≤ k-2*a-4*R+4*H-2*xr)
 (c4:0≤ l+2*a-o+4*R-2*g+2*yr)
 (n:0≤ -l-2*a+o-4*R+2*g-2*yr)
 (b3:0≤ a-o+2*R-T-2*g+uu)
 (E:0≤ a-o-yy+R-g+zz)
 (d8:0≤ xr-yr∨0≤ xr)
 (C:0≤ yr-uu∨0≤ yr-zz)
 (M:0≤ 1+w)
 (Xh:0≤ 6*k-4*l-2*s+a+11*d-4*o-z+28*i-6*b+3*P)
 (d2:0≤ 1-rA)
 (c6:0≤ w+rA)
 (W:0≤ 1-rB)
 (U:0≤ 1-rC)
 (v:0≤ w+yr+rB∨0≤ w+yr-zz+rC)
 (g4:0≤ -a+z∨0≤ -2+a-z)
 (L5:0≤ -s∨0≤ -1+s)
 (p4:0≤ -1-w∨0≤ w)
 (x1:0≤ -4-k+2*o+2*R+2*rA∨0≤ k-2*o-2*R-2*rA)
 (d7:0≤ -k-2*i∨0≤ -2+k+2*i)
 (m7:0≤ yy+g-rC∨0≤ -2-yy-g+rC)
 (U4:0≤ -4-k+2*a+4*g₁+2*rB∨0≤ k-2*a-4*g₁-2*rB)
 (old62:0≤ 7*k-3*l-6*s-d+2*o+24*i+3*P-2*R+2*H+2*w)
 (score62:0≤ 12*k-4*l-10*s+a+4*d-z+49*i-8*b+4*P-2*R+T+2*w)
 (plusadv12:0≤ a+e-i-m∨0≤ -m∨0≤ (k+2*i-m+z+e-i)-2∨0≤ 0-(k+2*i-m+z+e-i))
 (plusaug20:0≤ 1-i)
 (plusaug23:0≤ 1-b)
 (plusaug24:0≤ -b∨0≤ i-1)
 (plusaug41:0≤ -e∨0≤ -g₁∨0≤ o-2*d-1)
 (plusaug58:0≤ -(xr)+(-1)∨0≤ (xr)-(0))
 (plusaug8:0≤ 1+o)
 (plusboost63:0≤ b-2∨0≤ -b∨0≤ -m∨0≤ k+2*i-m-1)
 (pluscross67:0≤ P-d-2*g∨0≤ P-d-2*g₁)
 (pluscut1:0≤ (0)-(R-T)∨0≤ (R-T)-(16))
 (pluscut6:0≤ (-5)-(R)∨0≤ (R)-(-4))
 (pluscut8:0≤ (16)-(R-T)∨0≤ (R-T)-(32))
 (pluseq67b34:0≤ 8-(P+d)∨0≤ (P+d)-(10))
 (plusone62:0≤ b-2∨0≤ -b∨0≤ a-2∨0≤ -a∨0≤ k+1∨0≤ -k-3∨0≤ R)
 (pluspolar62:0≤ 2*o+4*g-3*m∨0≤ o+2*g-m-i-a-2*R∧0≤ -o-2*g+m+i+a+2*R):
 0≤21*k-8*l-22*s+8*a+5*o-8*z+70*i-13*b+10*P-12*R+33*H+13*w:=by
 by_contra! bad62
 rcases m7 with m7|m7
 ·exact tree70NqEighthFlat_part20 L F c2 j c3 b2 d9 a0 h3 e2 a9 h Q p e7 I a5 A c8 a1 G q x r d3 b8 a8 t c1 c c0 D a7 c4 n b3 E d8 C M Xh d2 c6 W U v g4 L5 p4 x1 d7 m7 U4 old62 score62 plusadv12 plusaug20 plusaug23 plusaug24 plusaug41 plusaug58 plusaug8 plusboost63 pluscross67 pluscut1 pluscut6 pluscut8 pluseq67b34 plusone62 pluspolar62 bad62
 ·linarith only[G,U,c8,m7]
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r70NqEighthFlat (r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nq k l s a d o i b yy P R H T v)
 (exc:ℤ) (exc0:0≤exc) (exc1:e=1→i=0→H=0→0<a→1≤exc)
 (rootLoc:(R-T)%16=0)
 (common67:d+2*min g g₁≤P)
 (strong67:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1)
 (pole66:e=1→i=0→a=1→h=0→m≤1):
 0≤21*k-8*l-22*s+8*a+5*o-8*(a%2)+70*i-13*b+10*P-12*R+33*H+13*w:=by
 have old62:=row_q r pr
 simp only[grade] at old62
 have score62:=row62q r pr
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
 obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 refine tree70NqEighthFlat (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) (exc:=exc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r11 r9;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r13;omega
 ·clear * - r28;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - r17;omega
 ·clear * - yr0;omega
 ·clear * - r43;omega
 ·clear * - r44;omega
 ·clear * - r38;omega
 ·clear * - r39;omega
 ·clear * - r24;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r25;omega
 ·clear * - r18 r19 r41 r8;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - tw;omega
 ·clear * - nb;omega
 ·clear * - nonzero;omega
 ·clear * - ;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nd;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - eu ex na;omega
 ·clear * - r32;omega
 ·clear * - ;omega
 ·clear * - ex;omega
 ·clear * - old62;omega
 ·clear * - score62;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r3 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - rootLoc r32 r30 r18 r45 na nb nc nd ne nf ng;omega
 ·clear * - r0 r7 r6 r5 r13;omega
 ·clear * - r33 r0 r3 r5 r11;omega
 ·clear * - common67;omega
 ·clear * - rootLoc r32 r30 r18 r45 na nb nc nd ne nf ng;omega
 ·clear * - rootLoc r32 r30 r18 r45 na nb nc nd ne nf ng;omega
 ·clear * - rootLoc r32 r30 r18 r45 na nb nc nd ne nf ng;omega
 ·clear * - r45;omega
 ·clear * - r40;omega
 ·clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
