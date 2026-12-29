import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CompanionNrRoot67
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
private abbrev _zz4 {a b c d:Prop} (x:a) (y:b) (z:c) (w:d):=And.intro (And.intro x y) (And.intro z w)
private abbrev _zz5 {a b c d e:Prop} (x:a) (y:b) (z:c) (w:d) (u:e):=And.intro (And.intro x y) (And.intro z (And.intro w u))
private abbrev _zz6 {a b c d e f:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f):=And.intro (And.intro x (And.intro y z)) (And.intro w (And.intro u v))
private abbrev _zz7 {a b c d e f g:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g):=And.intro (And.intro x (And.intro y z)) (And.intro (And.intro w u) (And.intro v q))
private abbrev _zz8 {a b c d e f g h:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g) (r:h):=And.intro (And.intro (And.intro x y) (And.intro z w)) (And.intro (And.intro u v) (And.intro q r))
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
section ProofsCompanionPb72
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
private def bKA:=tree85 jP (fun i=>[jGAhK,jGAhL,jGAhM].getD i jGAhK) (fun i=>[(wJ),(wAx),((fun t=>jD (t%268435456) (t >>> 28))),(wHK),(wJ6),(wVy),(wGZ),(wHa),(wA),(wGU),(wBj),(wBi),(wAs),(wDG),(wSS),(wCZ),(wKE),(wQV),(wP6),(wDV),(wBa),(wBT),(wWB),(wDi),(wSn)].getD i (wJ)) (wJ) 6 2 5
set_option maxHeartbeats 14000000 in
private theorem uDxW {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (P:0<= a)
 (r:0<= z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (F:0<= k+2*i)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (c4:0<= s)
 (f0:0<= yy)
 (d1:bZAC g yy)
 (M:0<= -l+2*s-o)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (e7:bZAh T π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:bZAs a o R T g uu)
 (h9:bZF3 a o yy R g zz)
 (d6:0<= xr-yr)
 (p:bZAC xr yr)
 (f2:bZC4 uu zz yr)
 (j:0<= 1-R-T+v)
 (L:0<= 1-rA)
 (a9:bZQZ R T v rA)
 (g5:bZKH R T rA)
 (a2:bZGp a o R rA)
 (old62:bZJu k a d o i T v)
 (ud9:0<= 1+o)
 (ucp:bZDV e o d g)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (plusboost63:bZo b m k i)
 (plusbs:0<= i-b)
 (plusintD:bZEt d)
 (uce:bZAd a z)
 (udd:bZDb k)
 (pluspbc8:bZIn a R i k T v o d)
 (bad62:5*k+4*s+3*a-12*d+13*o+2*z+22*i-6*b+1*yy+5*H-13*T+14*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFGH
  (bKA 0xb11254aa8e1a2fa8a39e44d608a030b022f771d7f053c36a3d6039c2c4f68bea28e791b582280c2c08bddc75fc14f0da8f580e70b13e142e171807f8038be15ac05892753c91bdd90010f8518f40f385142819978155defc905c2c55c17af127083abfc29c8f94f03e87de00a786cbeea46d7041adf7e1f099146c474d80d4e530b0e9f99eda8f6defe09e01fd93601fc3fbf6fb9556c110a63549275386b59444980e708adf2586cdbddc8827098b085d250185c49cea7e86bbcf0f279d0053c35af514285b23c336abca7d17d5c49eb0571592dc23edcb6e303abd9e58e8bed5f1fe01fe00538894eea5b178156f9e06060e24abc9d14c39d72bf1e3a7d34cf97f44edbd9835807fe029c419f1bee52c96c110a63549275386b59444980e70925c6617821d4de9e27089cb84e1311d41d2433030b898e753f4347837a1bdf8053c408f81e84a0191f13a140064728bd0af9920a808a18cb000324753ec7abc1170989ea3a3a2fd72932a44e147025b0441409c39ef391d3ea28f24a4e280ef0d61dc745fb25065489c0808504b50a8481786bde6667579fc335070404073870ffd17ec9419522b02021412d42a1205e1af79999d5e7f0cd41c10101ce1c3fac20eafe0097818ef69c50a151450321d122f1c23aa328102e16462223c0429c00e9793426b1d63b8014f0e1bec875161ebe0bf5439542215c2b0c3dee02789dc043a5e470b8d36b5f587b88053c426719118d3c3076a7c9840b859a83878939d3f32002cf0d5fb8014f0d17ca4187e7a70a7553270ca0584a208ee0a0560987a3adf0ef4eb4e073c3857746f71df17eaf4cc01f3ca21727c319e74fa389edfb7c0e70c13f13a1400647159107a9f1b4703fe457cab86810582b85584afbd70410c3f3a7fcc1312d1d55181cf114fcf45fd21c6c65d13d4c26aa098bc2e04f4b59f058eafac821809f1b045c3a379528898644088d49ceafc66097c172fa95ab44145ea53c3d61b6293e814122ceaf030d329c11709c9d4288a9910222180349ceafc00a012f8363f1105c1b40e504a04223901e20010853abe2c0a85b73608bc030524c351750a380c60b309462640a80887b04280104a42c01a0e4b)
  (_zz8 (_zz5 I w A P r) (_zz6 b0 b3 x F V c7) (_zz6 h Q c4 f0 d1 M) (_zz6 y b7 e7 rowX63 b9 N) (_zz6 f1 B a8 h9 d6 p) (_zz6 f2 j L a9 g5 a2) (_zz6 old62 ud9 ucp ub3 ubn plusboost63) (_zz6 plusbs plusintD uce udd pluspbc8 bad62))
  (by decide +kernel)
private def bKB:=tree85 jP (fun i=>[jGLM,jGAhN,jGjY,jGAhO].getD i jGLM) (fun i=>[(wA7),(wFS),(wDl),(wA),(wN),(wE2),(wP8),(wbi),(wLk),(wQd),(wGU),(wCO),(wBE),(wAs),(wDG)].getD i (wA7)) (wA7) 6 2 4
set_option maxHeartbeats 14000000 in
private theorem uDxX {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (P:0<= a)
 (r:0<= z)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (F:0<= k+2*i)
 (V:0<= -2*d+o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (c4:0<= s)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (e7:bZAh T π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:bZAs a o R T g uu)
 (h9:bZF3 a o yy R g zz)
 (d6:0<= xr)
 (p:bZAC xr yr)
 (f2:bZC4 uu zz yr)
 (j:0<= 1-R-T+v)
 (L:0<= 1-rA)
 (a2:0<= -2-a+o-R+rA)
 (old62:bZJu k a d o i T v)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (plusboost63:bZo b m k i)
 (plusbs:0<= i-b)
 (ub1:bZO b a k R)
 (uce:bZAd a z)
 (udd:bZDb k)
 (pluspbc50:bZIR a R)
 (pluspbc8:bZIn a R i k T v o d)
 (bad62:5*k+4*s+3*a-12*d+13*o+2*z+22*i-6*b+1*yy+5*H-13*T+14*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFGI
  (bKB 0x254e650a1228d08ca744894708e11d51940817031b1110e0214e00763c9a9378ee0047c38ef653a8b055f0af82fd50e550885702c30f5b809e277010ec791c6e34dbc3dc4023e216f18d0b950c7451e11e0fea8650111781cc421e010a79d9f2f111e9e1dc4047c39ce594ea2c157c2be0bf5439542215c0b0c3d6e02489dcecf91c6e347bc3dc4023e205f13ab7782f8be2fd5e99803e39432e0f8633cecf4753807f7c0cf0cebe2042100c7e33415541d9e07983cc1fed5128784140a120f565519d9fc8ec015d5038c0cf0ee78a541b0824424428da8144479322b852d4b1a767fc48202ba811e0678711c63226abe370dc6f498806381f4bce23d1f08ec7a64a813e008f0bdfb55f1b86e37a4c4431c0fa5e711e8f84763cf25409f404785efc514c13784616123b3fc0d311051b8998c90218f849d9fb0598882ebe3468d326346913a3266299dbf421411f8205cc0ea1f21180a4fab08d094031f4cc533b7f842823f040bcc8c20847843b5f824488281e44e91324a8980281d03a0756508502e4548e80a3b1f380781801608e2544341f32308211e10ed7e012220a07d992a23d)
  (_zz8 (_zz5 I w A P r) (_zz5 b3 x F V h) (_zz5 Q c4 f0 M y) (_zz5 b7 e7 rowX63 b9 N) (_zz5 f1 B a8 h9 d6) (_zz5 p f2 j L a2) (_zz5 old62 ub3 ubn plusboost63 plusbs) (_zz6 ub1 uce udd pluspbc50 pluspbc8 bad62))
  (by decide +kernel)
private def bKC:=tree85 jP (fun i=>[jGAP,jGAhP,jGAhQ,jGLN,jGIQ,jGAhS,jGAhT,jGAhR].getD i jGAP) (fun i=>[(wAx),(wSS),(wHK),(wRa),(wOt),(wC6),(wB5),(wBi),((fun t=>jD (t%268435456) (t >>> 28))),(waQ),(wAk),(wGU),(wGS),(wLX),(wJx),(wEg),(wE7),(wLM),(wbi),(wD4),(wEe),(wD9),(wDq),(wA7),(wIT),(wQT),(wH3),(wJk),(wBZ),(wWT),(wLY),(wBk),(wWd),(wE5),(wP2),(wAK),(wUj),(wHe),(wJt),(wCZ),(wGu),(wMZ),(wBc),(wE2),(wZK),(wCM)].getD i (wAx)) (wAx) 6 3 6
set_option maxHeartbeats 14000000 in
private theorem uDxY {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (P:0<= a)
 (r:0<= z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (F:0<= k+2*i)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (c4:0<= s)
 (f0:0<= yy)
 (d1:bZAC g yy)
 (M:0<= -l+2*s-o)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (e7:bZAh T π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:bZAs a o R T g uu)
 (h9:bZF3 a o yy R g zz)
 (d6:0<= xr)
 (p:bZAC xr yr)
 (f2:bZC4 uu zz yr)
 (j:0<= 1-R-T+v)
 (a9:bZQZ R T v rA)
 (g5:bZKH R T rA)
 (a2:0<= a-o+R-rA)
 (old62:bZJu k a d o i T v)
 (ud9:0<= 1+o)
 (ucp:bZDV e o d g)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ueY:bZA1 k i m)
 (plusboost63:bZo b m k i)
 (plusbs:0<= i-b)
 (plusintD:bZEt d)
 (ub1:bZO b a k R)
 (uce:bZAd a z)
 (udd:bZDb k)
 (pluspbc50:bZIR a R)
 (bad62:5*k+4*s+3*a-12*d+13*o+2*z+22*i-6*b+1*yy+5*H-13*T+14*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFGJ
  (jP 29 (bKC 0xa902d283f55ff8e06b137ac15227e1f83f19e84d0ff87e10adcf2fe69c74bc82596027e227e011c980a7135cf22425ab8fcac3e39ddecbd89612c6f21544be68389e4ac897b2a3a5f6125fb2cf594b008e54053896e73957da82ec6bcf818185a180fc61d000007c8bce9f91c199d1301df0ddbefaaffba1699a3d93e3e1f113e390ff1f073410ba43fb3dceaf3fe9b2c435f008ee014e2335eb56ad5baca2f73f89bcc260c0c3121f37180fc400038eb78844a61679e2603be1c33d40b4c30829c8e18e97e4358a02ec7a518414930874bf04b140517fb7f8ef3260c0c3127c182981315a7c75bf85781f9e2603be182de2a273d17c12075c2df9a719319605703b10f03f1c9e87c6c69d5fc7cb77643ef700a7882af9122850a078754126cc738e16470d86c46685f8c3e795c103abd3ca3bdb6c023a12601fc3d53b5a17840eb8ef4301950084f0bf671270e1d5ff0cf04e463b11a24053c384fa42d5257379ded3100cb03e69bc87a3e11d8e552301fc014e1725c55be47201803c6700260758920b3b1e525b0077c2847ceb99b52241e22830e05b3a0ec3b1434d58698870ea792ce5d9a25dc269c80ff0d10ed6954ef531c39c23406481d19a0dc30b66c4081d1d2fd0a9f2c46cae7014f0f0fe7cb7e79f0b170331278c9c6480aa03b887c0fe1bf31f8e979d8f67e4f64fad79e029e229deb56ace027c5a531b677d9382704e44e549f33720a7a771474ba39ef798913808f40538826f8d0a1424483c216951a84240d068834b85ec881d6fc38dacd848b01fe1699da6a894cde77ba68c023607cd3dcb821d7fc08a4603fb014e1797d8abcf5c35c16500041981e0c7058ae12702f3aff702c252f350332b95d507c03f987330e02c8c0de018a8619ab815f9627d5e252e70c757a0793671ec025f640538964f484f48916a0094bbbb16e719100f17e13d4381311674fc894f981078060a4806647514285070685e054e78ef6e482e162ae0bd7893841d5fe14e67ccf99f78029e1b0ff417844aa7879cbca8860f0a3837ab8b9c28757ebc55dd3cd7de8053c381bad08e0ae2d3914f829f58029784ccc2e05709d820074bcec44e180e6a7ce9c4a7e2008a1c07f8982f286850a06160b3a8ed160b5229c680e51924eb7ac526b3292e088901fe1909c705c23ab74de1bd5528f13c0a1439133a7e4ca18d53de6dcb7c2a4d603fc3c0f9427920c18857a419d4f90d9eb01fe0d85f018c166120c4a81501103ac20eafe80938180fc0a3031414807a0540440e5d) (bKC 0x9ca2e321d893a3fcdc8a01f6fb5505d51fc7044e6277282e258248601005911e569d79560c8e97b88cf59804f5c02398029c47ab98a5e76f0b7ac13007c2f2095287808424e0074be4e2971690a06767319205227093a3f6085121405ebf7336aa40b1609d5dfcd071a77304918e2714c3148c5323bcca602bc63a5c8904f954d11f8c29c023c6029c4aabc8907ad51f921032ff7d0379d8384297453eb8eb770244ae8ac123780de5701fc3ba7b496a71f87842397cf62f6258a50bc8b45290e3961776c84bdad1d2e24225803f2a76eca580475a029c51a396b1fac3bcf7b3b162a1c962a48e67f17b573a5e00453d17a3fd6011ec05387b3f2b583f4e1cb9e3db2158aa0632a483997f15e94f3a7cad128a7e027865580ef0fe6e73556f00fe05cd4788794840e623904819ac2aa2392ad8b4fe739d5474bec8a5e4e0fa76473008fc1014e2acbcc52f3b785bd609803e17904a943c03e1273a7f2714b8948503193d4ad5aab6583bc7bcccc2c2a0c2485448e33e4202722f27048e97d063c13f2d12029e1f47e31970588ae74fdc22f055e0ac5e02a5a2d46f3582dc400fc4598c1747499d9e9e9407780509c9062479122a1eb8926c766830a00a012459103adeb293b600ff09a1ed5142850ea89666b9df9c5a22645e69c27d1f49e10eafe22e0df32e011d00a70de0e5a08f066554f42c2292c0142228a30e665c0578f60674eafce1fbc3b329e45a0fb029e233fc806fd4ef2261408b3484e8e933ade2b8370a03bc0284e442f2384e85f4d71df4e16442622f1ad0612a21f24f3ade4e486cc5d08053c367b9ae49e6f3bda18a02e091734f0f47cecf3a91ec077854ef55700ff33989c4d01166707d1d26133b1cf49e80ef00a13920c48e35))
  (_zz8 (_zz6 I w A P r b0) (_zz6 b3 x F V c7 h) (_zz6 Q c4 f0 d1 M y) (_zz6 b7 e7 rowX63 b9 N f1) (_zz6 B a8 h9 d6 p f2) (_zz6 j a9 g5 a2 old62 ud9) (_zz6 ucp ub3 ubn ueY plusboost63 plusbs) (_zz6 plusintD ub1 uce udd pluspbc50 bad62))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDxZ {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (P:0<= a)
 (r:0<= z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (F:0<= k+2*i)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (c4:0<= s)
 (f0:0<= yy)
 (d1:bZAC g yy)
 (M:0<= -l+2*s-o)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (e7:bZAh T π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:bZAs a o R T g uu)
 (h9:bZF3 a o yy R g zz)
 (d6:0<= xr)
 (p:bZAC xr yr)
 (f2:bZC4 uu zz yr)
 (j:0<= 1-R-T+v)
 (L:0<= 1-rA)
 (a9:bZQZ R T v rA)
 (g5:bZKH R T rA)
 (a2:bZGp a o R rA)
 (old62:bZJu k a d o i T v)
 (ud9:0<= 1+o)
 (ucp:bZDV e o d g)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ueY:bZA1 k i m)
 (plusboost63:bZo b m k i)
 (plusbs:0<= i-b)
 (plusintD:bZEt d)
 (ub1:bZO b a k R)
 (uce:bZAd a z)
 (udd:bZDb k)
 (pluspbc50:bZIR a R)
 (pluspbc8:bZIn a R i k T v o d)
 (bad62:5*k+4*s+3*a-12*d+13*o+2*z+22*i-6*b+1*yy+5*H-13*T+14*v<0) : False:=by
 obtain a2|a2:=a2
 .exact uDxX I w A P r b3 x F V h Q c4 f0 M y b7 e7 rowX63 b9 N f1 B a8 h9 d6 p f2 j L a2 old62 ub3 ubn plusboost63 plusbs ub1 uce udd pluspbc50 pluspbc8 bad62
 .exact uDxY I w A P r b0 b3 x F V c7 h Q c4 f0 d1 M y b7 e7 rowX63 b9 N f1 B a8 h9 d6 p f2 j a9 g5 a2 old62 ud9 ucp ub3 ubn ueY plusboost63 plusbs plusintD ub1 uce udd pluspbc50 bad62
set_option maxHeartbeats 140000000 in
private theorem uDxI {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (P:0<= a)
 (r:0<= z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (F:0<= k+2*i)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (c4:0<= s)
 (f0:0<= yy)
 (d1:bZAC g yy)
 (M:0<= -l+2*s-o)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (e7:bZAh T π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:bZAs a o R T g uu)
 (h9:bZF3 a o yy R g zz)
 (d6:bZ9 xr yr)
 (p:bZAC xr yr)
 (f2:bZC4 uu zz yr)
 (j:0<= 1-R-T+v)
 (L:0<= 1-rA)
 (a9:bZQZ R T v rA)
 (g5:bZKH R T rA)
 (a2:bZGp a o R rA)
 (old62:bZJu k a d o i T v)
 (ud9:0<= 1+o)
 (ucp:bZDV e o d g)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ueY:bZA1 k i m)
 (plusboost63:bZo b m k i)
 (plusbs:0<= i-b)
 (plusintD:bZEt d)
 (ub1:bZO b a k R)
 (uce:bZAd a z)
 (udd:bZDb k)
 (pluspbc50:bZIR a R)
 (pluspbc8:0<= a+2*R+i-1\/0<= k+a+3*i-2*T+2*v+2*o-4*d):
 0<=5*k+4*s+3*a-12*d+13*o+2*z+22*i-6*b+1*yy+5*H-13*T+14*v:=by
 by_contra! bad62
 obtain d6|d6:=d6
 .exact uDxW I w A P r b0 b3 x F V c7 h Q c4 f0 d1 M y b7 e7 rowX63 b9 N f1 B a8 h9 d6 p f2 j L a9 g5 a2 old62 ud9 ucp ub3 ubn plusboost63 plusbs plusintD uce udd pluspbc8 bad62
 .exact uDxZ I w A P r b0 b3 x F V c7 h Q c4 f0 d1 M y b7 e7 rowX63 b9 N f1 B a8 h9 d6 p f2 j L a9 g5 a2 old62 ud9 ucp ub3 ubn ueY plusboost63 plusbs plusintD ub1 uce udd pluspbc50 pluspbc8 bad62
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r72pb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0<=5*k+4*s+3*a-12*d+13*o+2*(a%2)+22*i-6*b+1*yy+5*H-13*T+14*v:=by
 have old62:=row_b r pr
 simp only[grade] at old62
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
 have na:=he
 subst zd
 refine uDxI (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r35;omega
 .clear * - r5;omega
 .clear * - ;omega
 .clear * - r9;omega
 .clear * - r10 r8;omega
 .clear * - r11;omega
 .clear * - r11 r9;omega
 .clear * - r15 r18;omega
 .clear * - r15 r18;omega
 .clear * - r18 r44 r6 r7;omega
 .clear * - r27;omega
 .clear * - r31;omega
 .clear * - r17;omega
 .clear * - red;omega
 .clear * - r45;omega
 .clear * - r38;omega
 .clear * - r39;omega
 .clear * - r24;omega
 .clear * - r18 r23 r44 r6 r7 r9;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - eu;omega
 .clear * - ez;omega
 .clear * - tx;omega
 .clear * - tz;omega
 .clear * - tv;omega
 .clear * - ex ey je op we;omega
 .clear * - ;omega
 .clear * - ex ey je op we;omega
 .clear * - ;omega
 .clear * - eu na;omega
 .clear * - old62;omega
 .clear * - r0 r7 r6 r5 r13;omega
 .clear * - r29 r44 r18 r0;omega
 .clear * - r0;omega
 .clear * - r3 r0;omega
 .clear * - r11;omega
 .clear * - r33 r0 r3 r5 r11;omega
 .clear * - r3;omega
 .clear * - ;omega
 .clear * - r40;omega
 .clear * - ;omega
 .clear * - r32;omega
 .clear * - ;omega
 .exact Or.inr (r64pb r pr)
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionPb72
section ProofsCompanionPbTriple72
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
private def bKD:=tree85 jP (fun i=>[jGHM,jGAhU,jGAhV,jGO7,jGAhW].getD i jGHM) (fun i=>[(wLk),((fun t=>jD (t%268435456) (t >>> 28))),(wDC),(wBB),(wJ3),(wA),(wZU),(wAB),(wDx),(wB1),(wLa),(wBm),(wC7),(wDH),(wGZ),(wHO),(wGU),(wGq),(wKC),(wRj),(wAW),(wQW),(wRw),(wJN),(wIN),(wKt),(wFr),(wSU),(wZ),(wAk),(wEf),(wAh),(wHx),(wCT),(wVk),(wS5),(wDl),(wC)].getD i (wLk)) (wLk) 6 3 6
set_option maxHeartbeats 14000000 in
private theorem uDxK {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0<= i)
 (u:0<= b)
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (b5:0<= -H+e)
 (h4:0<= a-z)
 (h8:0<= 1-z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (b1:bZAK a i R m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:bZAs a o R T g uu)
 (h7:0<= a-o-yy+R-g+zz)
 (h9:bZF3 a o yy R g zz)
 (d6:bZ9 xr yr)
 (p:bZAC xr yr)
 (f2:0<= -uu+zz)
 (c0:0<= yr-uu)
 (j:0<= 1-R-T+v)
 (e4:bZBE k s a d o z i b)
 (a4:bZIF k a z i b H v)
 (L:0<= 1-rA)
 (U:bZH g)
 (a2:0<= -2-a+o-R+rA)
 (G:bZH i)
 (a0:bZH H)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ueY:bZA1 k i m)
 (uk1:bZS xr)
 (ucO:bZS R)
 (ucf:bZZ d)
 (uiT:bZBm k)
 (ugo:bZAA a z)
 (uch:bZLF a z)
 (plusintD2:bZBZ d)
 (plusintz:bZBZ z)
 (u01:bZNa zz xr)
 (ubb:bZQ a z)
 (pluspbc110:bZLU R)
 (pluspbc127:bZGK d)
 (pluspbc129:bZGK o)
 (pluspbc58:bZIR d R)
 (pluspbc9:bZK5 a R i k T v o d)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFGK
  (jP 52 (bKD 0xedd9e6ad4eabee17dc0501a605316984a47de029e71a1602108049e713e8b969812cd69bc2005d60c16f07866e1f0f08d07c0b00057314f9c4f9394dc13f5f78320f847554f0a9e0280d3069854c1a61291cd814c71a1602108049e713e8b9a59ad378400ba02ba9aa618d3bb5b3b00bf6a2c6969326144214e26c201b8b06980729490780f1808f01a9ca9c1870e765b1d8057d86ca2e1165171daa86713bef5041a70ec0e0b) (jP 51 (bKD 0x9c23e11b78b7937d6ccd26c5b03448a73fe2efa04fe148dde5684e8560185f825155fb1d93780af466934a82a6d15639ccf86b6815a704bc0394e3c3407938ce20413048a62aaa0809ccf443123a3184c0f780602470600f1e2fc0025e20f1639df83f7a101ef0744e0b) (jP 57 (bKD 0x1e56220a3703656ced88d06e0342a0e91c4727ea36b637e0acff8b56a2015f253255170bcabc4308bc4451794ae68477248e395cc2c99412033af00f7012039211c1f7b2706bef0c7a2c1a6c4c6dc294a5377153b38fdbad2d6100cf140f70cd2e6b703656ced88d06e034348e91c42ace3fe9602c6fc159ff4de0d8bb1f613406f1538dbc68a27339bf685863099b782e47b5f78c66ce036f1636e312954dc555ce37a6cdddec80678a07b8668709adc0d95b3b62341b8a21ee3885c9c6fe0734a0b1bf0567fbd7080c6634eed6cec02fdadf1a5a1f46a614439ce874e3782ec0394a443707ecd8d516040639854e765b1db1ce6c9be1a4996610e7021caed6538af9d9817e73029c3d3bd611246f4e0f066c7bc0dc54c7f406ce97e98b01cd86d3940b8de9b0e854c160180386c6158c1b18253b22d0c6f502c614b3c6d690ad0c6021cafd04670d815be1b43b94ee85a1d05633bd11f21bfc1f62fd808a06184440ef81f616f80a0e29831a9f877c457f3a1fa471228b8c3d1bea09c5fac57e8e808af9d2d1d2b453d25369ee64e9fd22b09e0339781ee1915d2b06054e1d85b0761540239f6137c047126471108872becb329c15f795fc1d93d40b55b05b02905f784a788a784a78b70e210a78c8b89cd8e05804581102019c6fd074e8f80df4c4a09e47aa704e01815387616c1d8450d226c3984991a4409004029ce37d9e98bc164a541007e27) (bKD 0x796a856c088508560265f831101caf900448014782127d5a857f61d89be68553168daac738dfb1a9a30a045da0a3c2c8f8c6c8a202bbf25770b2e841dc4b58c19741ac6143b043b8e1f472ff5dc048e14a400b10edaba5977f0a3170d760ec26f029954cea60530b40a716c6c8e87f61344084f2953f0690fb88f8a0df0376298e8f488b5639cbf45ad3c0de899051e020891a1983eb6ad4aaa6153002863c0aa55510690f44520ab1548ddc71c737e361813bbb157c1e41cae83a00837c121e8321e8621a852c1a14f1b939bfd05479ec978347f86c0aa8f851f16f1d1b0370a30a6c08dc5b43a63a7f9e25703780d48018499a637f080179dab5553784de26f8345d088a4d086e01b89163538f46737e8b4264061abd1af076f7ae83a16f2685a1300c36854c0dc54c714e6ff41d1c43ae86fe0c9de1d9b1b8356a60e609e727fc240443004dcf28bbb11d3f900449013f81cdfc0539be8eaca3825f045ae35ede9aa535d3a29639c6fd0c581b8690dd04ba04be15b3c28a628e1a753c2148a003de0b31f0747323603479c8bc5162259808bc1a219cd862c541908c8e37da3c6b2628f75cb908bfe1157e69bdfb05a1b091a1228b8ce2fdbc142362040afe01cab181783e09c1314e48e6395eb4407647467b6384e07bc03052342c07a6bb5876b008c144c08d951b1122722c11b895d186404a4568043238ff5f5691b91bf08ab7b8ea8462241bd037314c3a1e888b2b1ce5fd165a79532a37f42b57d08d82224379cdc06e2d0e9c3a0379f4511cbfb783446f0a98e654dfd0d03e220a3748c5a4268cd3fc274e8fdb0c4d37c0180b181503fb76d9b1a6ad7e1afc0687b85b83b84408081f70c809331d96114717e53864f124e2dd440fc2129c406399f978f90f4735879787127ddace3f2fc77a53cc780fe7b03dc374f902be572819a69b8da6c05e6e8a0d4693001ec104717e6bb015c905d807014907e0f127a340560bb000028604c1e47))))
  (_zz8 (_zz7 a6 u I w A b5 h4) (_zz8 h8 b0 b3 x V c7 h Q) (_zz7 f0 M h6 y b7 rowX63 b9) (_zz8 b1 N f1 B a8 h7 h9 d6) (_zz7 p f2 c0 j e4 a4 L) (_zz8 U a2 G a0 ub3 ubn ubd ueY) (_zz8 uk1 ucO ucf uiT ugo uch plusintD2 plusintz) (_zz8 u01 ubb pluspbc110 pluspbc127 pluspbc129 pluspbc58 pluspbc9 bad62))
  (by decide +kernel)
private def bKE:=tree85 jP (fun i=>[jGAhX,jGAhY,jGAhZ].getD i jGAhX) (fun i=>[(wN9),(wDP),(wX5),(wEx),(wGM),(wXE),(wAh),(wBf),(wFf),((fun t=>jD (t%268435456) (t >>> 28))),(wX3),(wZU),(wHx),(wSt),(wSU),(wGq),(wHO),(wKC),(wDw),(wKn),(wNM),(wY8),(wBb),(wJt),(wGZ),(wIh),(wHu),(wHg),(wAO),(wFy),(wAb),(wBr),(wA),(wBW),(wRb),(wBx),(wQW),(wAy)].getD i (wN9)) (wN9) 6 2 6
set_option maxHeartbeats 14000000 in
private theorem uDxL {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0<= i)
 (u:0<= b)
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (b5:0<= -H+e)
 (h4:0<= a-z)
 (h8:0<= 1-z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (b1:bZAK a i R m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:bZAs a o R T g uu)
 (h7:0<= a-o-yy+R-g+zz)
 (h9:bZF3 a o yy R g zz)
 (d6:bZ9 xr yr)
 (p:bZAC xr yr)
 (f2:0<= -yr+zz)
 (c0:0<= yr-uu)
 (j:0<= 1-R-T+v)
 (e4:bZBE k s a d o z i b)
 (a4:bZIF k a z i b H v)
 (L:0<= 1-rA)
 (U:bZH g)
 (a2:0<= -2-a+o-R+rA)
 (G:bZH i)
 (a0:bZH H)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ueY:bZA1 k i m)
 (ucO:bZS R)
 (ucf:bZZ d)
 (uiT:bZBm k)
 (ugo:bZAA a z)
 (uch:bZLF a z)
 (plusintD2:bZBZ d)
 (plusintz:bZBZ z)
 (u01:bZNa zz xr)
 (ubb:bZQ a z)
 (pluspbc110:bZLU R)
 (pluspbc127:bZGK d)
 (pluspbc129:bZGK o)
 (pluspbc58:bZIR d R)
 (pluspbc9:bZK5 a R i k T v o d)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFGL
  (jP 44 (bKE 0xb44389e8e93780ffa3a66f0dd22a8f3a5e2c1b82ce01c871a1793de5ee55850190df034568740da16c0d81b04a60a04a71a2ce9fe81c0d8d78355bca33bc0dcadcedc14c26c26d31451d4fc5de66fe0995f9346853b0cb0d6e14ad25125246829f5275d478e3745c45c50c100cf480f70e14f3b3f78c66ce336f2616e0daa6e29cee6e6327cc047c03dc2d4fead44af48387814f1a2e153c781045862f0e02b7e1540cdce57ef3022e46d053fc1f25f660cd7316e67ef0c7a2c1a6c4c6dc294a5377153b391dbad2d5100cf140f70cd1e67703656ced88d06e034348e91c42ace47e9582c6fc15a1f2de0d8bb1f613406f1538dbc68a27339df685862099b782e3ff03a9f200890027f038ee67ee14669518cd46d8190ca9712ace3fa59b774080cea01ee189bedc6c3be06f1a985bc62873701b866422857d0878304e5fd4c1a220d8b7f83c33f58dc068f9c8be22de948be01a38d30612de8775634198731cafed5cb2434120b8dcc8bff00c32c88a04f19f6f46a94f514b1ce37ec5861b0349b184ad025f0a4be39806c0d1c745c2a7c545c03445a7c19643830106471ff72f1b78c4dab54ca0c27cd17bc2415c54fb1d93780af466934a82a6d15639cdf86b6615a704bc0394e3c342791038e001179d24240116098494c650c01744574549ce37cefa47cc26f00a2ac80824f9d28b8837c0bcabcfe0430e83a0986a1b93b7f506f997f82b23e4d1a050dc26e01057c0e2b85c3e81e1238d3c76273be761114f489e8778361f94d0740106f8243d0643d0c4350a583429e37273bfa0a953d12f0683711004388d1728b830bee36bb329f1174a72cab4cce87aee98719b317ed80f70f45fab50ba90c90c3241170044037c045f9517e0ae915d029e05bdc47614cb472fe5692afe429e52fb2d0e37f0a42728b30acc0083780892a24fe04681131441ce1b839bf785b0750a113e0e03e4a187e130fc04402d00360458b1600e3681c6c052020ce20bcd3a4397f15a4a5d2852272cb5e83d3fc2905eb0d00065384a7018161c1b03616c1d843e9f606c245c6a08ee53adf4240a1b0fbf0820f1014e532534df1a1a5a3a4459a5a1a48b6a77a34af3a7d320c033a2c0f70ec0e37) (bKE 0xc99b83ab55a0091b90d90687b888b0a64e87db029129e1dab777404196343127d0794d0742de06e56e76e0e61d0378ac75ffe0589a0885152dfc184bca39c2e711bd255386c645023428d095ce6fd7a48f0b3a955f8040563c3927e4de81b98a61d0f4445958e733e8b2d3c22126546fe8572750b3ba7490287b07616c8689b0ca677d8cc20d8e3fd1674594de49fa7646d40d96f332040393f15012322808c7e83c2053b72dc0337c2fabc0d6191f13c9b1ed253b1c7d28dc809f2c0f700e03920f89f4d61d600215e05255222244221a0a624444e737eb1f913340a7a1a45de18018cdc26e26f3b080dc46035708d830c48275fe0604f2c90e652a606fe87867300319b84dc4de76101b88c06ae11b0618904ebfc0c09e5921cca54c187d0f0ceead3ae6c153e0de06f0b783bc1604ef0917803021802660266416046338ff29ea68efc2e88b0fd5aa19a1a80683a85b952e580600e0b181630ac60d8c129d9168637a81630a59e36b4856863010e5fe823386c0adf05a1dca7742d0e82cbfc62e440c97045811614583160cc8884c6520458cff4284c61002b738ffb5e2991b8d8613b933a109d0517bc05fcc15386c1b16c3b19cdf6245834499330888723ca64cb7af815c167876ef5125cc016c70618b8604581da12283b01909814fc4a623489053806c630a011cce3fd6f570d6e3b746c2829b9c5e029e3f847f00be18ff85165a2c05681f310ac197c0858a9f0339c9a3e6eff197c8eff38fed53b5c4f7ce897c053c5e6ff4e9010e03d8ec04370586cb62b0391406cb00aef2a8ce2f4bd4216b102ce1cb5d014fb1d81869c6c365b1d805fd953868b51848824ce2f53d3236065c38679808701a9ca9c1870e361b2d8ec02bec3651708b28b8ed54338bdf7a820cf87ac780a757cabe06129c360d9362d9f200fdb1fc4d2080935808439de17b581670f57e31))
  (_zz8 (_zz7 a6 u I w A b5 h4) (_zz8 h8 b0 b3 x V c7 h Q) (_zz7 f0 M h6 y b7 rowX63 b9) (_zz8 b1 N f1 B a8 h7 h9 d6) (_zz7 p f2 c0 j e4 a4 L) (_zz8 U a2 G a0 ub3 ubn ubd ueY) (_zz7 ucO ucf uiT ugo uch plusintD2 plusintz) (_zz8 u01 ubb pluspbc110 pluspbc127 pluspbc129 pluspbc58 pluspbc9 bad62))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDxO {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0<= i)
 (u:0<= b)
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (b5:0<= -H+e)
 (h4:0<= a-z)
 (h8:0<= 1-z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (b1:bZAK a i R m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:bZAs a o R T g uu)
 (h7:0<= a-o-yy+R-g+zz)
 (h9:bZF3 a o yy R g zz)
 (d6:bZ9 xr yr)
 (p:bZAC xr yr)
 (f2:bZC4 uu zz yr)
 (c0:0<= yr-uu)
 (j:0<= 1-R-T+v)
 (e4:bZBE k s a d o z i b)
 (a4:bZIF k a z i b H v)
 (L:0<= 1-rA)
 (U:bZH g)
 (a2:0<= -2-a+o-R+rA)
 (G:bZH i)
 (a0:bZH H)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ueY:bZA1 k i m)
 (uk1:bZS xr)
 (ucO:bZS R)
 (ucf:bZZ d)
 (uiT:bZBm k)
 (ugo:bZAA a z)
 (uch:bZLF a z)
 (plusintD2:bZBZ d)
 (plusintz:bZBZ z)
 (u01:bZNa zz xr)
 (ubb:bZQ a z)
 (pluspbc110:bZLU R)
 (pluspbc127:bZGK d)
 (pluspbc129:bZGK o)
 (pluspbc58:bZIR d R)
 (pluspbc9:bZK5 a R i k T v o d)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 obtain f2|f2:=f2
 .exact uDxK a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 N f1 B a8 h7 h9 d6 p f2 c0 j e4 a4 L U a2 G a0 ub3 ubn ubd ueY uk1 ucO ucf uiT ugo uch plusintD2 plusintz u01 ubb pluspbc110 pluspbc127 pluspbc129 pluspbc58 pluspbc9 bad62
 .exact uDxL a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 N f1 B a8 h7 h9 d6 p f2 c0 j e4 a4 L U a2 G a0 ub3 ubn ubd ueY ucO ucf uiT ugo uch plusintD2 plusintz u01 ubb pluspbc110 pluspbc127 pluspbc129 pluspbc58 pluspbc9 bad62
private def bKF:=tree85 jP (fun i=>[jGAha,jGja,jGAhb].getD i jGAha) (fun i=>[(wWq),(wKt),(wJu),(wH1),((fun t=>jD (t%268435456) (t >>> 28))),(wQu),(wSU),(wZU),(wA),(wK2)].getD i (wWq)) (wWq) 6 2 4
set_option maxHeartbeats 14000000 in
private theorem uDxP {k a d o z i b yy R H T v g e m π₀ xr yr zz rA:ℤ}
 (a6:0<= i)
 (I:0<= -i+e)
 (w:0<= H)
 (b5:0<= -H+e)
 (h4:0<= a-z)
 (h8:0<= 1-z)
 (b0:0<= m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (Q:0<= g)
 (f0:0<= yy)
 (h6:0<= -d+o-z+i)
 (b7:bZBl R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b1:bZAK a i R m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (h7:0<= a-o-yy+R-g+zz)
 (d6:bZ9 xr yr)
 (p:bZAC xr yr)
 (c0:0<= yr-zz)
 (j:0<= 1-R-T+v)
 (L:0<= 1-rA)
 (a2:0<= -2-a+o-R+rA)
 (G:bZH i)
 (a0:bZH H)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ueY:bZA1 k i m)
 (ucO:bZS R)
 (ucf:bZZ d)
 (plusintD2:bZBZ d)
 (pluspbc110:bZLU R)
 (pluspbc129:bZGK o)
 (pluspbc58:bZIR d R)
 (pluspbc9:bZK5 a R i k T v o d)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebU k a d o z i b yy R H T v g e m π₀ xr yr zz rA)
   jFGM
  (bKF 0x32811244850b009ec9bc37ec18cdde1a7586777b796f34fabe0d814e01c671e19a79938a15124922f56c54848b257414f161c0d0c7a0539def3462434dcb4b8359e905378344d2881b1a4a2034ef7a91cd1bc018091a14a74f093786f0dfb66d3d8ec1a28a787c5ee80cf00e538d0b13b883283801a3a8580f2234676f86f837d29c0da22845845929b8eef5ad8e56a9c0a7010138f0d53a691210077de8dd5496f3fa7559dbe6cfe8d3e428f66de027c049ce34334e737a6c8a60d134fd1dbf8b5d84219966f027e01ca918162730dc0dc1bd0dd14c06c86de3b7f8626eb0ccb37813f00e148e0c938be76de02b6a6f3636361a515ab3c1a98de8407300e528d0b139cdf4d1ec1b06c0d0a28d59ddf6f28b06f1080e7850fce3a169e2fc3368e031bc21d94e0a7037f58b12d05bc48bc16b8a9f2d1e16a0e11def4ce81e745eab4e0f57b8520520dea4483648a4a65a22ca77bc34d6800dd140a7808024706a9dd266280501b91b1ad44d1442a429913478beba16b0044e95dc8b5e0ccf8c6166f06f06f2b012909b1d30d314260a4777d175280062124c2552e0d8be68340deba4d12992995a8b99dcfd2a9809cdc0a78523f1be0df037ab008a7a13789148a627d111dffb5989f4053c2f0e31)
  (_zz6 (_zz8 a6 I w b5 h4 h8 b0 ⟨x,V⟩) (_zz5 c7 Q f0 h6 b7) (_zz5 rowX63 b1 N f1 h7) (_zz8 d6 p c0 j L a2 G ⟨a0,ubn⟩) (_zz5 ubd ueY ucO ucf plusintD2) (_zz5 pluspbc110 pluspbc129 pluspbc58 pluspbc9 bad62))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDxQ {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0<= i)
 (u:0<= b)
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (b5:0<= -H+e)
 (h4:0<= a-z)
 (h8:0<= 1-z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (b1:bZAK a i R m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:bZAs a o R T g uu)
 (h7:0<= a-o-yy+R-g+zz)
 (h9:bZF3 a o yy R g zz)
 (d6:bZ9 xr yr)
 (p:bZAC xr yr)
 (f2:bZC4 uu zz yr)
 (c0:bZ2 yr uu zz)
 (j:0<= 1-R-T+v)
 (e4:bZBE k s a d o z i b)
 (a4:bZIF k a z i b H v)
 (L:0<= 1-rA)
 (U:bZH g)
 (a2:0<= -2-a+o-R+rA)
 (G:bZH i)
 (a0:bZH H)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ueY:bZA1 k i m)
 (uk1:bZS xr)
 (ucO:bZS R)
 (ucf:bZZ d)
 (uiT:bZBm k)
 (ugo:bZAA a z)
 (uch:bZLF a z)
 (plusintD2:bZBZ d)
 (plusintz:bZBZ z)
 (u01:bZNa zz xr)
 (ubb:bZQ a z)
 (pluspbc110:bZLU R)
 (pluspbc127:bZGK d)
 (pluspbc129:bZGK o)
 (pluspbc58:bZIR d R)
 (pluspbc9:bZK5 a R i k T v o d)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 obtain c0|c0:=c0
 .exact uDxO a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 N f1 B a8 h7 h9 d6 p f2 c0 j e4 a4 L U a2 G a0 ub3 ubn ubd ueY uk1 ucO ucf uiT ugo uch plusintD2 plusintz u01 ubb pluspbc110 pluspbc127 pluspbc129 pluspbc58 pluspbc9 bad62
 .exact uDxP a6 I w b5 h4 h8 b0 x V c7 Q f0 h6 b7 rowX63 b1 N f1 h7 d6 p c0 j L a2 G a0 ubn ubd ueY ucO ucf plusintD2 pluspbc110 pluspbc129 pluspbc58 pluspbc9 bad62
private def bKG:=tree85 jP (fun i=>[jGAhc,jGAhd,jGAhe,jGAhf,jGAhg,jGAhh,jGAhi,jGAhj,jGAhk,jGEC].getD i jGAhc) (fun i=>[(wEl),(wNM),(wRm),(wFy),(wTE),(wPf),(wJP),(wDB),(wBu),(wX),(wWm),(wFx),(wHb),((fun t=>jD (t%268435456) (t >>> 28))),(wVH),(wZk),(wBx),(wBP),(wFH)].getD i (wEl)) (wEl) 6 4 5
set_option maxHeartbeats 14000000 in
private theorem uDxR {k l a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0<= i)
 (u:0<= b)
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (b5:0<= -H+e)
 (h4:0<= a-z)
 (h8:0<= 1-z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (b1:bZAK a i R m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:bZAs a o R T g uu)
 (h9:bZF3 a o yy R g zz)
 (d6:bZ9 xr yr)
 (f2:bZC4 uu zz yr)
 (c0:0<= yr-uu)
 (j:0<= 1-R-T+v)
 (a4:bZIF k a z i b H v)
 (a9:bZQZ R T v rA)
 (a2:0<= a-o+R-rA)
 (G:bZH i)
 (a0:bZH H)
 (ub3:0<= 1-i)
 (ubd:0<= -b)
 (ueY:bZA1 k i m)
 (uk1:bZS xr)
 (ucO:bZS R)
 (ucf:bZZ d)
 (ugo:bZAA a z)
 (plusintD2:bZBZ d)
 (plusintz:bZBZ z)
 (ubb:bZQ a z)
 (pluspbc129:bZGK o)
 (pluspbc58:bZIR d R)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebW k l a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFGN
  (bKG 0x162d5a95b50366268635471550acd33e117145c1170d3c88f6117086c1170398286a71e0a3da528757d3e4e3de62e053f747b027e294b950cdbe7b06c3b23086c5b0502c27b0b0a7c757dbcf0c8c6d81bdd8409f8771ea02023b3f038516f2609438d40d387843c4eecc34708a340c22ad54b8b84ebfa95b865387c3bb8409f878ff52b5c65c150c7be1be5b16c1b098bb16c116b4e6a655e747da7a2760680df86a7f50c7be1bebb06c262ec5b045ad39a99579d1f69e89d81a037e1923aa8dea04cc4d0c47119d9db40d9ce6139893666188c20c390602be8a6e4a6aa262be9d7f4bd70f0e38ab7630e17d027e253ba80ae0b68b08b2c36532ed0a7476b870d1afb3b3cc346e2c8b9a14b4a630e06f80901c988edff74b384b387606f016b96f01db88b5b94f8347845facc89a20b61d3ffaa8275de02d7037e24b3ce504c6f6d91322450684c530532757e867681bc266705e4c813f0cd7dc4674a0163730d15301b22959905307d4293aff32ec20fa4980daa1a13206fc3a5714131bcda0680de0d16c340344fb05a85050a6341d5fd1ba9c1f674b5681bef4013f1113ea56b8cb89c5431ef86f96c5b06c262ec5b045ad39a99579d1f699a0a276039e1a9fd04cde14134141349416c142a99da93c743f67450a25a0300df8667f3aa18f7c37d760d84c5d8b608b5a73532af3a3ed334144ec073c3247a099bc0c26828269282d8285533b5278e87ece8a144b40601bf0ccfd54620b401a8e1ea0f99bfc26620d826614596661618125c0b4170d3b21a744e87b63a4e9a1b045c06fc46377a83e66ff08b883609985165998586049702d05c34ec869d13a1ed8e93a686c11701bf118dc6015c1cf7c37c914d1448951420583708b3061061d8fda56a34e3dab5ac8a037c412fa0d8dbc4c414171521b5c1ae002c4370600b910428f89064630014a9a14eafa8d27f637039e1e1395086d706b8009b06c6413b80e241964060a54d0a757d4693fbd80e78703ed9c601de9e29e0d1dcb70dc54119371dc1be866344505b9d3ec301ff70a406f8782e601de9e29e0d4dc37150464dc7706fa198d11416e74fb0c07fdc2901be1d07d4eede0ede08a0a2f1a2f09173a670267061f00d05b80f80ec319033b9d3feab822fd88a0e55)
  (_zz8 (_zz6 a6 u I w A b5) (_zz6 h4 h8 b0 b3 x V) (_zz6 c7 h Q f0 h6 y) (_zz6 b7 rowX63 b9 b1 N f1) (_zz6 B a8 h9 d6 f2 c0) (_zz6 j a4 a9 a2 G a0) (_zz6 ub3 ubd ueY uk1 ucO ucf) (_zz7 ugo plusintD2 plusintz ubb pluspbc129 pluspbc58 bad62))
  (by decide +kernel)
private def bKH:=tree85 jP (fun i=>[jGAhl,jGjb,jGjc,jGAhm,jGAhn,jGAho,jGMq].getD i jGAhl) (fun i=>[(wAo),((fun t=>jD (t%268435456) (t >>> 28))),(wMU),(wBu),(wQu),(wKR),(wBg),(wZn),(wR3),(wPB),(wIc),(wCy),(wH4),(wAZ),(wDw),(wNH),(wHO),(wJu),(wTJ),(wF0)].getD i (wAo)) (wAo) 6 3 5
set_option maxHeartbeats 14000000 in
private theorem uDxS {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0<= i)
 (u:0<= b)
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (b5:0<= -H+e)
 (h4:0<= a-z)
 (h8:0<= 1-z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (e1:bZBd s yy π₀ d o T)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:bZAs a o R T g uu)
 (h7:0<= a-o-yy+R-g+zz)
 (h9:bZF3 a o yy R g zz)
 (d6:0<= xr-yr)
 (f2:bZC4 uu zz yr)
 (c0:0<= yr-zz)
 (j:0<= 1-R-T+v)
 (e4:bZBE k s a d o z i b)
 (a4:bZIF k a z i b H v)
 (a9:bZQZ R T v rA)
 (U:bZH g)
 (a2:0<= a-o+R-rA)
 (G:bZH i)
 (a0:bZH H)
 (ubd:0<= -b)
 (ueY:bZA1 k i m)
 (uk1:bZS xr)
 (ucO:bZS R)
 (ucf:bZZ d)
 (uiT:bZBm k)
 (ugo:bZAA a z)
 (uch:bZLF a z)
 (plusintD2:bZBZ d)
 (plusintz:bZBZ z)
 (ubb:bZQ a z)
 (pluspbc110:bZLU R)
 (pluspbc127:bZGK d)
 (pluspbc129:bZGK o)
 (pluspbc58:bZIR d R)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFGO
  (bKH 0xc55b80770f26f16f253e22c62c62c915b3b9fb07f18519900209c1d6ef5ebb7057c0520e48460f99709713145f18bea6fcf783789b948b81bf06e2168253c98e9611d5f28781209bc3f9fa52080770c9be5bf5bef70dc9b56c5a2224f8141999daea75b92df049c3697c9932f019378b7ab799b81b90da8d83783401122994c9d1f148532dc04de02009221f07f70f16fe3bfaa2e714114488bbc31792660f81bc14f9d4f6ebcbc7781278771e9a8a2906e6cc1a8b987022c03808660c3343109b15213438096399f53c3502b87ac5a9a572e033b79cdc8a631b08a04c060c1530228d40e8fd306de0a7a29d0357f13830a206208993ee226613ec2d8230e999d6fd214ea037c1338a6d8a6740f1dee6cc1a8b99e2c58a70b0a910d2220c13702985140362a2e18a0b701e92bee3c212ea72be50198a531d12c2337da6e38987161cb631bcb6031f601bc5172d894f337ca933a5e4c935637bb42d014f1059db838987161c8d8e2f245c111d1706e145c917253ce9fef2be1451bd3c5ef14314053c455f2007611ad6dae45cc30fb28030804c992816193a9335e526004f4e72b3b3250299f403f4149805301202961583c708b08e1261e874fa3d0455a6714a49ccf64eab407bc2c57ac5a9c17351694e5017027dd868cd1c406c5484d25672bea37091b400c058d0b03ce02edca99a90364514685301a250d4b2b395e8a8d83e19809fc334fb179409384c78be8370d4c38b05a01f4014f891e8e3d829c176a743f08237aaa6a07a8fa2709c14ea7c293a90b72ef3751cbfc241a4a60fa188413f8093a468681f693829d4f85275216e5de3884ae3397f848343f454c0abc049d234340f58b07703cfbf15ac6b50114b6b0ad406f05ac12c2a48e97d1645e05a226f8e00f2d58413f2e3a051e80b817030a8ec7c02015c1c4bc18bd02940a8ddc0239b84b8c7700550f7000680b8c11a3b7f5505fc18e035411b0a88c171d83e2f1c0bef8699a7b836549c4068f272fe903fe6814f00c048d0bc3c6e0716f877c71618b0c5888918608b14973656ccece87f68b7f8a281300a7c3e27709dbe34fa1d2a99da92b9cafd42989b829829f00e448d0b83c5013a1ddd8007826c0000a2c180fcd1846c0986e662e74bc789c1369c13700c238d09c3e75c316f8efaec6d034462ec1b0538342a6343d79cefa796813f8643ef367712de77dd0d2d06266d0a63454e6276727ea53025f407b85e2e9ee83145fe317f886848bf12bbc48bf18b00aeef16045fc08f706a4c8a6303e015c2f1f59c9f22fd1a23063e03509282f87a8d3869c060b60ec2d82d23606c08b198030c2024ce77e6526236f06c0e59)
  (_zz8 (_zz7 a6 u I w A b5 h4) (_zz7 h8 b0 b3 x V c7 h) (_zz7 Q f0 M h6 y b7 rowX63) (_zz7 b9 e1 N f1 B a8 h7) (_zz7 h9 d6 f2 c0 j e4 a4) (_zz7 a9 U a2 G a0 ubd ueY) (_zz7 uk1 ucO ucf uiT ugo uch plusintD2) (_zz7 plusintz ubb pluspbc110 pluspbc127 pluspbc129 pluspbc58 bad62))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDxT {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0<= i)
 (u:0<= b)
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (b5:0<= -H+e)
 (h4:0<= a-z)
 (h8:0<= 1-z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (b1:bZAK a i R m)
 (e1:bZBd s yy π₀ d o T)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:bZAs a o R T g uu)
 (h9:bZF3 a o yy R g zz)
 (d6:0<= xr)
 (f2:bZC4 uu zz yr)
 (j:0<= 1-R-T+v)
 (a4:bZIF k a z i b H v)
 (a9:bZQZ R T v rA)
 (a2:0<= a-o+R-rA)
 (G:bZH i)
 (a0:bZH H)
 (ubd:0<= -b)
 (ueY:bZA1 k i m)
 (ucO:bZS R)
 (uiT:bZBm k)
 (ugo:bZAA a z)
 (plusintD2:bZBZ d)
 (plusintz:bZBZ z)
 (ubb:bZQ a z)
 (pluspbc110:bZLU R)
 (pluspbc129:bZGK o)
 (pluspbc58:bZIR d R)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFGP
  (jP 42 (jP 29 (wDO 0x36d3c29e068a906e0dc2a04626e2dc0df218c684502dceafb0f3701df) (wFx 0x1a8e2df86fcd1606f1d808a34034f1724c8b4f5f3abf4fc3781df)) (jP 43 (jP 38 (jP 29 (wFy 0x2a109ae0d7000f60d8c827701c6832c80c14a9a14ebfa8d27f1b01df) (jD 1197201 0x5558a9f0a7d0a7114c8d100a4fc6cd81854f275cda33afeffa7df05381df)) jGAhp) (jP 43 (jP 38 (jP 37 (jP 40 (jD 1062028 0x255153c29fd6b1298a2c0df0d12a3afe6f253825f) (jP 41 (jD 1053324 0x15d1bc37810c36aac91808c8a7638bd85786e097) (jP 45 (jP 29 (wBu 0xa862df0df368360d84c5d8f608b5a73532af3a5ed3d0fb01df) (jP 46 (jD 1475726 0x5a85c5860c309db8e88da114e36c7328369b33a3edfeb6a2e6025f) (jP 44 (jD 1340558 0xd41c5f41f43843146890dce53d99d9d1f45e0aec205b4c025f) (jP 23 (wI6 0xa22c2184708d8e461455a6714b29d3fc66ee6d4d817f) (jP 23 (jP 20 (jP 39 (wVH 0xda06caad0ab4461135435716ac06a76ac0c317a49ab292cc3d3adea4a11d3aba9aa46a814f) (wH4 0x6a38987061c7616806f1d80c7d806f145cb6253ccdf2a4cec7933237ab44d014f)) (wAI 0xa50b0a9f053e36e022e18a01b1e2814c161c48b89f71e1011030e9d1f9b0299e8b95104894)) (wFy 0x1a8e2df86fcda0378ec0629bc76299ad3cdbe5273a7fb3185cdead017f)))))) (jD 1053324 0x15d1bc37810c36aac04e453abc8e86585786e097)))) (jP 20 (jP 40 (jP 35 (wZk 0x1a81a50f08789dc70e6c34708a344c22ad54b8b84ecfa95786338e70814f) (wBx 0x581011dbf81c087714)) (wNH 0xa80cade16f19b914c6361140980c182a60451a81d7fa60a9e0a74)) (wPh 0x3281c5df077c36f10d0466e09482c21d3844ce16833adf28323e38341e06834))) jGAhp) jGDt)))
  (_zz8 (_zz6 a6 u I w A b5) (_zz6 h4 h8 b0 b3 x V) (_zz6 c7 h Q f0 M h6) (_zz6 y b7 rowX63 b9 b1 e1) (_zz6 f1 B a8 h9 d6 f2) (_zz6 j a4 a9 a2 G a0) (_zz6 ubd ueY ucO uiT ugo plusintD2) (_zz6 plusintz ubb pluspbc110 pluspbc129 pluspbc58 bad62))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDxU {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0<= i)
 (u:0<= b)
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (b5:0<= -H+e)
 (h4:0<= a-z)
 (h8:0<= 1-z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (b1:bZAK a i R m)
 (e1:bZBd s yy π₀ d o T)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:bZAs a o R T g uu)
 (h7:0<= a-o-yy+R-g+zz)
 (h9:bZF3 a o yy R g zz)
 (d6:bZ9 xr yr)
 (f2:bZC4 uu zz yr)
 (c0:0<= yr-zz)
 (j:0<= 1-R-T+v)
 (e4:bZBE k s a d o z i b)
 (a4:bZIF k a z i b H v)
 (a9:bZQZ R T v rA)
 (U:bZH g)
 (a2:0<= a-o+R-rA)
 (G:bZH i)
 (a0:bZH H)
 (ubd:0<= -b)
 (ueY:bZA1 k i m)
 (uk1:bZS xr)
 (ucO:bZS R)
 (ucf:bZZ d)
 (uiT:bZBm k)
 (ugo:bZAA a z)
 (uch:bZLF a z)
 (plusintD2:bZBZ d)
 (plusintz:bZBZ z)
 (ubb:bZQ a z)
 (pluspbc110:bZLU R)
 (pluspbc127:bZGK d)
 (pluspbc129:bZGK o)
 (pluspbc58:bZIR d R)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 obtain d6|d6:=d6
 .exact uDxS a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 e1 N f1 B a8 h7 h9 d6 f2 c0 j e4 a4 a9 U a2 G a0 ubd ueY uk1 ucO ucf uiT ugo uch plusintD2 plusintz ubb pluspbc110 pluspbc127 pluspbc129 pluspbc58 bad62
 .exact uDxT a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 e1 f1 B a8 h9 d6 f2 j a4 a9 a2 G a0 ubd ueY ucO uiT ugo plusintD2 plusintz ubb pluspbc110 pluspbc129 pluspbc58 bad62
set_option maxHeartbeats 14000000 in
private theorem uDxV {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0<= i)
 (u:0<= b)
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (b5:0<= -H+e)
 (h4:0<= a-z)
 (h8:0<= 1-z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (b1:bZAK a i R m)
 (e1:bZBd s yy π₀ d o T)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:bZAs a o R T g uu)
 (h7:0<= a-o-yy+R-g+zz)
 (h9:bZF3 a o yy R g zz)
 (d6:bZ9 xr yr)
 (f2:bZC4 uu zz yr)
 (c0:bZ2 yr uu zz)
 (j:0<= 1-R-T+v)
 (e4:bZBE k s a d o z i b)
 (a4:bZIF k a z i b H v)
 (a9:bZQZ R T v rA)
 (U:bZH g)
 (a2:0<= a-o+R-rA)
 (G:bZH i)
 (a0:bZH H)
 (ub3:0<= 1-i)
 (ubd:0<= -b)
 (ueY:bZA1 k i m)
 (uk1:bZS xr)
 (ucO:bZS R)
 (ucf:bZZ d)
 (uiT:bZBm k)
 (ugo:bZAA a z)
 (uch:bZLF a z)
 (plusintD2:bZBZ d)
 (plusintz:bZBZ z)
 (ubb:bZQ a z)
 (pluspbc110:bZLU R)
 (pluspbc127:bZGK d)
 (pluspbc129:bZGK o)
 (pluspbc58:bZIR d R)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 obtain c0|c0:=c0
 .exact uDxR a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 h6 y b7 rowX63 b9 b1 N f1 B a8 h9 d6 f2 c0 j a4 a9 a2 G a0 ub3 ubd ueY uk1 ucO ucf ugo plusintD2 plusintz ubb pluspbc129 pluspbc58 bad62
 .exact uDxU a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 e1 N f1 B a8 h7 h9 d6 f2 c0 j e4 a4 a9 U a2 G a0 ubd ueY uk1 ucO ucf uiT ugo uch plusintD2 plusintz ubb pluspbc110 pluspbc127 pluspbc129 pluspbc58 bad62
set_option maxHeartbeats 14000000 in
private theorem uDxM {k l a d o z i b yy R H T v g m xr yr uu zz rA:ℤ}
 (u:0<= b)
 (w:0<= H)
 (A:0<= 1-i-H)
 (h8:0<= 1-z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b9:bZm l i m)
 (b1:bZAK a i R m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:bZAs a o R T g uu)
 (h9:bZF3 a o yy R g zz)
 (d6:bZ9 xr yr)
 (f2:bZC4 uu zz yr)
 (j:0<= 1-R-T+v)
 (a4:bZIF k a z i b H v)
 (a9:bZQZ R T v rA)
 (a2:0<= a-o+R-rA)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:0<= i-1)
 (ueY:bZA1 k i m)
 (uk1:bZS xr)
 (ucO:bZS R)
 (ubb:bZQ a z)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYE k l a d o z i b yy R H T v g m xr yr uu zz rA)
   jFGQ
  (jP 31 (jP 21 (jP 20 (jP 32 (wFY 0xe8efabfc5fe0f3fc3f0e43927049f178bbe48b160360ef9e2ff87e013ff039c0a7) (jP 32 (jD 1069717 0x18027270069e53c30dad8d8d8da6ad8539174a750530f06d00af60de053) (wIp 0x14950af1478a0d8142de1bc1b8372364a41bf1809a6930028effd8c5a009fbc3780a7))) (wGZ 0x1a3fd5fc5fc1ccde0de782e1b87c7e0f72a028041fe7b79bc1cc0a7)) (jP 30 (jP 32 (wBI 0x2a100416783e8303e) (jP 32 (jP 20 (jP 29 (jD 934547 0x2009d78670cc37569d0c9968d11694d4ea99e3cdc03fa34053) (wPf 0x2a4e70163161163864a63da14e4ec6c3c68a7d839b3c3d844dc164807ea60c3c0a7)) (wA 0x82883c)) (jD 918416 0x65700cd314c9b46c8d61a3703437289453c1e980ae6c0af))) (wWx 0xd2be0e3bf1bf86f3b0229a03522e5325a14f3c9d160239bc0af))) (jD 787085 0x26e80ad8dad80ae90d4d5b5ba23c3b607f))
  (_zz4 (_zz8 u w A h8 b0 b3 x V) (_zz8 h Q f0 h6 y b9 b1 ⟨N,f1⟩) (_zz8 B a8 h9 d6 f2 j a4 a9) (_zz8 a2 ub3 ubn ubd ueY uk1 ucO ⟨ubb,bad62⟩))
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDxN {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0<= i)
 (u:0<= b)
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (b5:0<= -H+e)
 (h4:0<= a-z)
 (h8:0<= 1-z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (b1:bZAK a i R m)
 (e1:bZBd s yy π₀ d o T)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:bZAs a o R T g uu)
 (h7:0<= a-o-yy+R-g+zz)
 (h9:bZF3 a o yy R g zz)
 (d6:bZ9 xr yr)
 (f2:bZC4 uu zz yr)
 (c0:bZ2 yr uu zz)
 (j:0<= 1-R-T+v)
 (e4:bZBE k s a d o z i b)
 (a4:bZIF k a z i b H v)
 (a9:bZQZ R T v rA)
 (U:bZH g)
 (a2:0<= a-o+R-rA)
 (G:bZH i)
 (a0:bZH H)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ueY:bZA1 k i m)
 (uk1:bZS xr)
 (ucO:bZS R)
 (ucf:bZZ d)
 (uiT:bZBm k)
 (ugo:bZAA a z)
 (uch:bZLF a z)
 (plusintD2:bZBZ d)
 (plusintz:bZBZ z)
 (ubb:bZQ a z)
 (pluspbc110:bZLU R)
 (pluspbc127:bZGK d)
 (pluspbc129:bZGK o)
 (pluspbc58:bZIR d R)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 obtain ubd|ubd:=ubd
 .exact uDxV a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 e1 N f1 B a8 h7 h9 d6 f2 c0 j e4 a4 a9 U a2 G a0 ub3 ubd ueY uk1 ucO ucf uiT ugo uch plusintD2 plusintz ubb pluspbc110 pluspbc127 pluspbc129 pluspbc58 bad62
 .exact uDxM u w A h8 b0 b3 x V h Q f0 h6 y b9 b1 N f1 B a8 h9 d6 f2 j a4 a9 a2 ub3 ubn ubd ueY uk1 ucO ubb bad62
set_option maxHeartbeats 140000000 in
private theorem uDxJ {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0<= i)
 (u:0<= b)
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (b5:0<= -H+e)
 (h4:0<= a-z)
 (h8:0<= 1-z)
 (b0:0<= m)
 (b3:bZAT o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:bZDN a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:bZBl R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (b1:bZAK a i R m)
 (e1:bZBd s yy π₀ d o T)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:bZAs a o R T g uu)
 (h7:0<= a-o-yy+R-g+zz)
 (h9:bZF3 a o yy R g zz)
 (d6:bZ9 xr yr)
 (p:bZAC xr yr)
 (f2:bZC4 uu zz yr)
 (c0:bZ2 yr uu zz)
 (j:0<= 1-R-T+v)
 (e4:bZBE k s a d o z i b)
 (a4:bZIF k a z i b H v)
 (L:0<= 1-rA)
 (a9:bZQZ R T v rA)
 (U:bZH g)
 (a2:bZGp a o R rA)
 (G:bZH i)
 (a0:bZH H)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ueY:bZA1 k i m)
 (uk1:bZS xr)
 (ucO:bZS R)
 (ucf:bZZ d)
 (uiT:bZBm k)
 (ugo:bZAA a z)
 (uch:bZLF a z)
 (plusintD2:bZBZ d)
 (plusintz:bZBZ z)
 (u01:bZNa zz xr)
 (ubb:bZQ a z)
 (pluspbc110:bZLU R)
 (pluspbc127:bZGK d)
 (pluspbc129:bZGK o)
 (pluspbc58:bZIR d R)
 (pluspbc9:0<= a+2*R+i-2\/0<= a+2*R+i-1\/0<= k+a+3*i-2*T+2*v+2*o-4*d):
 0<=28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v:=by
 by_contra! bad62
 obtain a2|a2:=a2
 .exact uDxQ a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 N f1 B a8 h7 h9 d6 p f2 c0 j e4 a4 L U a2 G a0 ub3 ubn ubd ueY uk1 ucO ucf uiT ugo uch plusintD2 plusintz u01 ubb pluspbc110 pluspbc127 pluspbc129 pluspbc58 pluspbc9 bad62
 .exact uDxN a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 e1 N f1 B a8 h7 h9 d6 f2 c0 j e4 a4 a9 U a2 G a0 ub3 ubn ubd ueY uk1 ucO ucf uiT ugo uch plusintD2 plusintz ubb pluspbc110 pluspbc127 pluspbc129 pluspbc58 bad62
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uDBv (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0<=28*k+14*a-70*d+56*o-42*(a%2)+142*i-2*b+14*yy+35*H-56*T+56*v:=by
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
 obtain ⟨na,par72⟩:=he
 subst zd
 refine uDxJ (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r3;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r35;omega
 .clear * - hh;omega
 .clear * - r5;omega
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
 .clear * - r39;omega
 .clear * - r18 r23 r44 r6 r7 r9;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - r18 r25 r43;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - eu;omega
 .clear * - ez;omega
 .clear * - ez;omega
 .clear * - tx;omega
 .clear * - tz;omega
 .clear * - tv;omega
 .clear * - tw;omega
 .clear * - ex ey je op we;omega
 .clear * - previous;omega
 .clear * - pe;omega
 .clear * - ;omega
 .clear * - ex ey je op we;omega
 .clear * - ;omega
 .clear * - eu na;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r0;omega
 .clear * - r3 r0;omega
 .clear * - r3 r0;omega
 .clear * - r11;omega
 .clear * - r32 r30 r18 na;omega
 .clear * - r32 r30 r18 na;omega
 .clear * - r32 r30 r18 na;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - r32 r30 r18 na;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - par72;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - ;omega
 .have prev:=r64pb r pr;clear * - prev;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionPbTriple72
