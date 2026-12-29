import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CompanionNrFourthFlat70
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.CompanionCharge67
import ProximityPrize.SubmissionBinaryLower.CompanionNqEighthFlat70
import ProximityPrize.SubmissionBinaryLower.CompanionHaX67
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower (rL8)
noncomputable section
section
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
private def bKA:=tree85 jP (fun i=>[Fjd,jGAhL,jGAhM].getD i Fjd) (rL8 [(wJ),(wAx),((fun t=>jD (t%268435456) (t >>> 28))),(wHK),(wJ6),(wVy),(wGZ),(wHa),(wA),(wGU),(wBj),(wBi),(wAs),(wDG),(wSS),(wCZ),(wKE),(wQV),(wP6),(wDV),(wBa),(wBT),(wWB),(wDi),(wSn)] (wJ)).get (wJ) 6 2 5
set_option maxHeartbeats 14000000 in
private theorem uDxW {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (P:0<= a)
 (r:0<= z)
 (b0:0<= m)
 (b3:wc9 o g m)
 (x:0<= k+2*i-m)
 (F:0<= k+2*i)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:wfY a d o i)
 (Q:0<= g)
 (c4:0<= s)
 (f0:0<= yy)
 (d1:wdS g yy)
 (M:0<= -l+2*s-o)
 (y:0<= k+3*i+T)
 (b7:wdT R e π₀)
 (e7:wdg T π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:wdo a o R T g uu)
 (h9:wdC a o yy R g zz)
 (d6:0<= xr-yr)
 (p:wdS xr yr)
 (f2:wlu uu zz yr)
 (j:0<= 1-R-T+v)
 (L:0<= 1-rA)
 (a9:wq5 R T v rA)
 (g5:qDs R T rA)
 (a2:zM1 a o R rA)
 (old62:qeg k a d o i T v)
 (ud9:0<= 1+o)
 (ucp:wxH e o d g)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (plusboost63:bZo b m k i)
 (plusbs:0<= i-b)
 (plusintD:wun d)
 (uce:wi8 a z)
 (udd:wnj k)
 (pluspbc8:qTO a R i k T v o d)
 (bad62:5*k+4*s+3*a-12*d+13*o+2*z+22*i-6*b+1*yy+5*H-13*T+14*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFGH
  (bKA 0xb11254aa8e1a2fa8a39e44d608a030b022f771d7f053c36a3d6039c2c4f68bea28e791b582280c2c08bddc75fc14f0da8f580e70b13e142e171807f8038be15ac05892753c91bdd90010f8518f40f385142819978155defc905c2c55c17af127083abfc29c8f94f03e87de00a786cbeea46d7041adf7e1f099146c474d80d4e530b0e9f99eda8f6defe09e01fd93601fc3fbf6fb9556c110a63549275386b59444980e708adf2586cdbddc8827098b085d250185c49cea7e86bbcf0f279d0053c35af514285b23c336abca7d17d5c49eb0571592dc23edcb6e303abd9e58e8bed5f1fe01fe00538894eea5b178156f9e06060e24abc9d14c39d72bf1e3a7d34cf97f44edbd9835807fe029c419f1bee52c96c110a63549275386b59444980e70925c6617821d4de9e27089cb84e1311d41d2433030b898e753f4347837a1bdf8053c408f81e84a0191f13a140064728bd0af9920a808a18cb000324753ec7abc1170989ea3a3a2fd72932a44e147025b0441409c39ef391d3ea28f24a4e280ef0d61dc745fb25065489c0808504b50a8481786bde6667579fc335070404073870ffd17ec9419522b02021412d42a1205e1af79999d5e7f0cd41c10101ce1c3fac20eafe0097818ef69c50a151450321d122f1c23aa328102e16462223c0429c00e9793426b1d63b8014f0e1bec875161ebe0bf5439542215c2b0c3dee02789dc043a5e470b8d36b5f587b88053c426719118d3c3076a7c9840b859a83878939d3f32002cf0d5fb8014f0d17ca4187e7a70a7553270ca0584a208ee0a0560987a3adf0ef4eb4e073c3857746f71df17eaf4cc01f3ca21727c319e74fa389edfb7c0e70c13f13a1400647159107a9f1b4703fe457cab86810582b85584afbd70410c3f3a7fcc1312d1d55181cf114fcf45fd21c6c65d13d4c26aa098bc2e04f4b59f058eafac821809f1b045c3a379528898644088d49ceafc66097c172fa95ab44145ea53c3d61b6293e814122ceaf030d329c11709c9d4288a9910222180349ceafc00a012f8363f1105c1b40e504a04223901e20010853abe2c0a85b73608bc030524c351750a380c60b309462640a80887b04280104a42c01a0e4b)
  ⟨⟨⟨⟨⟨I,w⟩,⟨A,⟨P,r⟩⟩⟩,⟨⟨b0,⟨b3,x⟩⟩,⟨F,⟨V,c7⟩⟩⟩⟩,⟨⟨⟨h,⟨Q,c4⟩⟩,⟨f0,⟨d1,M⟩⟩⟩,⟨⟨y,⟨b7,e7⟩⟩,⟨rowX63,⟨b9,N⟩⟩⟩⟩⟩,⟨⟨⟨⟨f1,⟨B,a8⟩⟩,⟨h9,⟨d6,p⟩⟩⟩,⟨⟨f2,⟨j,L⟩⟩,⟨a9,⟨g5,a2⟩⟩⟩⟩,⟨⟨⟨old62,⟨ud9,ucp⟩⟩,⟨ub3,⟨ubn,plusboost63⟩⟩⟩,⟨⟨plusbs,⟨plusintD,uce⟩⟩,⟨udd,⟨pluspbc8,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
private def bKB:=tree85 jP (fun i=>[jGLM,jGAhN,jGjY,jGAhO].getD i jGLM) (rL8 [(wA7),(wFS),(wDl),(wA),(wN),(wE2),(wP8),(wbi),(wLk),(wQd),(wGU),(wCO),(wBE),(wAs),(wDG)] (wA7)).get (wA7) 6 2 4
set_option maxHeartbeats 14000000 in
private theorem uDxX {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (P:0<= a)
 (r:0<= z)
 (b3:wc9 o g m)
 (x:0<= k+2*i-m)
 (F:0<= k+2*i)
 (V:0<= -2*d+o)
 (h:wfY a d o i)
 (Q:0<= g)
 (c4:0<= s)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (y:0<= k+3*i+T)
 (b7:wdT R e π₀)
 (e7:wdg T π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:wdo a o R T g uu)
 (h9:wdC a o yy R g zz)
 (d6:0<= xr)
 (p:wdS xr yr)
 (f2:wlu uu zz yr)
 (j:0<= 1-R-T+v)
 (L:0<= 1-rA)
 (a2:0<= -2-a+o-R+rA)
 (old62:qeg k a d o i T v)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (plusboost63:bZo b m k i)
 (plusbs:0<= i-b)
 (ub1:bZO b a k R)
 (uce:wi8 a z)
 (udd:wnj k)
 (pluspbc50:qpg a R)
 (pluspbc8:qTO a R i k T v o d)
 (bad62:5*k+4*s+3*a-12*d+13*o+2*z+22*i-6*b+1*yy+5*H-13*T+14*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFGI
  (bKB 0x254e650a1228d08ca744894708e11d51940817031b1110e0214e00763c9a9378ee0047c38ef653a8b055f0af82fd50e550885702c30f5b809e277010ec791c6e34dbc3dc4023e216f18d0b950c7451e11e0fea8650111781cc421e010a79d9f2f111e9e1dc4047c39ce594ea2c157c2be0bf5439542215c0b0c3d6e02489dcecf91c6e347bc3dc4023e205f13ab7782f8be2fd5e99803e39432e0f8633cecf4753807f7c0cf0cebe2042100c7e33415541d9e07983cc1fed5128784140a120f565519d9fc8ec015d5038c0cf0ee78a541b0824424428da8144479322b852d4b1a767fc48202ba811e0678711c63226abe370dc6f498806381f4bce23d1f08ec7a64a813e008f0bdfb55f1b86e37a4c4431c0fa5e711e8f84763cf25409f404785efc514c13784616123b3fc0d311051b8998c90218f849d9fb0598882ebe3468d326346913a3266299dbf421411f8205cc0ea1f21180a4fab08d094031f4cc533b7f842823f040bcc8c20847843b5f824488281e44e91324a8980281d03a0756508502e4548e80a3b1f380781801608e2544341f32308211e10ed7e012220a07d992a23d)
  ⟨⟨⟨⟨⟨I,w⟩,⟨A,⟨P,r⟩⟩⟩,⟨⟨b3,x⟩,⟨F,⟨V,h⟩⟩⟩⟩,⟨⟨⟨Q,c4⟩,⟨f0,⟨M,y⟩⟩⟩,⟨⟨b7,e7⟩,⟨rowX63,⟨b9,N⟩⟩⟩⟩⟩,⟨⟨⟨⟨f1,B⟩,⟨a8,⟨h9,d6⟩⟩⟩,⟨⟨p,f2⟩,⟨j,⟨L,a2⟩⟩⟩⟩,⟨⟨⟨old62,ub3⟩,⟨ubn,⟨plusboost63,plusbs⟩⟩⟩,⟨⟨ub1,⟨uce,udd⟩⟩,⟨pluspbc50,⟨pluspbc8,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
private def bKC:=tree85 jP (rL8 [jGAP,jGAhP,jGAhQ,jGLN,jGIQ,jGAhS,jGAhT,FoV] jGAP).get (rL8 [(wAx),(wSS),(wHK),(wRa),(wOt),(wC6),(wB5),(wBi),((fun t=>jD (t%268435456) (t >>> 28))),(waQ),(wAk),(wGU),(wGS),(wLX),(wJx),(wEg),(wE7),(wLM),(wbi),(wD4),(wEe),(wD9),(wDq),(wA7),(wIT),(wQT),(wH3),(wJk),(wBZ),(wWT),(wLY),(wBk),(wWd),(wE5),(wP2),(wAK),(wUj),(wHe),(wJt),(wCZ),(wGu),(wMZ),(wBc),(wE2),(wZK),(wCM)] (wAx)).get (wAx) 6 3 6
set_option maxHeartbeats 14000000 in
private theorem uDxY {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (P:0<= a)
 (r:0<= z)
 (b0:0<= m)
 (b3:wc9 o g m)
 (x:0<= k+2*i-m)
 (F:0<= k+2*i)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:wfY a d o i)
 (Q:0<= g)
 (c4:0<= s)
 (f0:0<= yy)
 (d1:wdS g yy)
 (M:0<= -l+2*s-o)
 (y:0<= k+3*i+T)
 (b7:wdT R e π₀)
 (e7:wdg T π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:wdo a o R T g uu)
 (h9:wdC a o yy R g zz)
 (d6:0<= xr)
 (p:wdS xr yr)
 (f2:wlu uu zz yr)
 (j:0<= 1-R-T+v)
 (a9:wq5 R T v rA)
 (g5:qDs R T rA)
 (a2:0<= a-o+R-rA)
 (old62:qeg k a d o i T v)
 (ud9:0<= 1+o)
 (ucp:wxH e o d g)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ueY:wf3 k i m)
 (plusboost63:bZo b m k i)
 (plusbs:0<= i-b)
 (plusintD:wun d)
 (ub1:bZO b a k R)
 (uce:wi8 a z)
 (udd:wnj k)
 (pluspbc50:qpg a R)
 (bad62:5*k+4*s+3*a-12*d+13*o+2*z+22*i-6*b+1*yy+5*H-13*T+14*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFGJ
  (jP 29 (bKC 0xa902d283f55ff8e06b137ac15227e1f83f19e84d0ff87e10adcf2fe69c74bc82596027e227e011c980a7135cf22425ab8fcac3e39ddecbd89612c6f21544be68389e4ac897b2a3a5f6125fb2cf594b008e54053896e73957da82ec6bcf818185a180fc61d000007c8bce9f91c199d1301df0ddbefaaffba1699a3d93e3e1f113e390ff1f073410ba43fb3dceaf3fe9b2c435f008ee014e2335eb56ad5baca2f73f89bcc260c0c3121f37180fc400038eb78844a61679e2603be1c33d40b4c30829c8e18e97e4358a02ec7a518414930874bf04b140517fb7f8ef3260c0c3127c182981315a7c75bf85781f9e2603be182de2a273d17c12075c2df9a719319605703b10f03f1c9e87c6c69d5fc7cb77643ef700a7882af9122850a078754126cc738e16470d86c46685f8c3e795c103abd3ca3bdb6c023a12601fc3d53b5a17840eb8ef4301950084f0bf671270e1d5ff0cf04e463b11a24053c384fa42d5257379ded3100cb03e69bc87a3e11d8e552301fc014e1725c55be47201803c6700260758920b3b1e525b0077c2847ceb99b52241e22830e05b3a0ec3b1434d58698870ea792ce5d9a25dc269c80ff0d10ed6954ef531c39c23406481d19a0dc30b66c4081d1d2fd0a9f2c46cae7014f0f0fe7cb7e79f0b170331278c9c6480aa03b887c0fe1bf31f8e979d8f67e4f64fad79e029e229deb56ace027c5a531b677d9382704e44e549f33720a7a771474ba39ef798913808f40538826f8d0a1424483c216951a84240d068834b85ec881d6fc38dacd848b01fe1699da6a894cde77ba68c023607cd3dcb821d7fc08a4603fb014e1797d8abcf5c35c16500041981e0c7058ae12702f3aff702c252f350332b95d507c03f987330e02c8c0de018a8619ab815f9627d5e252e70c757a0793671ec025f640538964f484f48916a0094bbbb16e719100f17e13d4381311674fc894f981078060a4806647514285070685e054e78ef6e482e162ae0bd7893841d5fe14e67ccf99f78029e1b0ff417844aa7879cbca8860f0a3837ab8b9c28757ebc55dd3cd7de8053c381bad08e0ae2d3914f829f58029784ccc2e05709d820074bcec44e180e6a7ce9c4a7e2008a1c07f8982f286850a06160b3a8ed160b5229c680e51924eb7ac526b3292e088901fe1909c705c23ab74de1bd5528f13c0a1439133a7e4ca18d53de6dcb7c2a4d603fc3c0f9427920c18857a419d4f90d9eb01fe0d85f018c166120c4a81501103ac20eafe80938180fc0a3031414807a0540440e5d) (bKC 0x9ca2e321d893a3fcdc8a01f6fb5505d51fc7044e6277282e258248601005911e569d79560c8e97b88cf59804f5c02398029c47ab98a5e76f0b7ac13007c2f2095287808424e0074be4e2971690a06767319205227093a3f6085121405ebf7336aa40b1609d5dfcd071a77304918e2714c3148c5323bcca602bc63a5c8904f954d11f8c29c023c6029c4aabc8907ad51f921032ff7d0379d8384297453eb8eb770244ae8ac123780de5701fc3ba7b496a71f87842397cf62f6258a50bc8b45290e3961776c84bdad1d2e24225803f2a76eca580475a029c51a396b1fac3bcf7b3b162a1c962a48e67f17b573a5e00453d17a3fd6011ec05387b3f2b583f4e1cb9e3db2158aa0632a483997f15e94f3a7cad128a7e027865580ef0fe6e73556f00fe05cd4788794840e623904819ac2aa2392ad8b4fe739d5474bec8a5e4e0fa76473008fc1014e2acbcc52f3b785bd609803e17904a943c03e1273a7f2714b8948503193d4ad5aab6583bc7bcccc2c2a0c2485448e33e4202722f27048e97d063c13f2d12029e1f47e31970588ae74fdc22f055e0ac5e02a5a2d46f3582dc400fc4598c1747499d9e9e9407780509c9062479122a1eb8926c766830a00a012459103adeb293b600ff09a1ed5142850ea89666b9df9c5a22645e69c27d1f49e10eafe22e0df32e011d00a70de0e5a08f066554f42c2292c0142228a30e665c0578f60674eafce1fbc3b329e45a0fb029e233fc806fd4ef2261408b3484e8e933ade2b8370a03bc0284e442f2384e85f4d71df4e16442622f1ad0612a21f24f3ade4e486cc5d08053c367b9ae49e6f3bda18a02e091734f0f47cecf3a91ec077854ef55700ff33989c4d01166707d1d26133b1cf49e80ef00a13920c48e35))
  ⟨⟨⟨⟨⟨I,⟨w,A⟩⟩,⟨P,⟨r,b0⟩⟩⟩,⟨⟨b3,⟨x,F⟩⟩,⟨V,⟨c7,h⟩⟩⟩⟩,⟨⟨⟨Q,⟨c4,f0⟩⟩,⟨d1,⟨M,y⟩⟩⟩,⟨⟨b7,⟨e7,rowX63⟩⟩,⟨b9,⟨N,f1⟩⟩⟩⟩⟩,⟨⟨⟨⟨B,⟨a8,h9⟩⟩,⟨d6,⟨p,f2⟩⟩⟩,⟨⟨j,⟨a9,g5⟩⟩,⟨a2,⟨old62,ud9⟩⟩⟩⟩,⟨⟨⟨ucp,⟨ub3,ubn⟩⟩,⟨ueY,⟨plusboost63,plusbs⟩⟩⟩,⟨⟨plusintD,⟨ub1,uce⟩⟩,⟨udd,⟨pluspbc50,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
set_option maxHeartbeats 14000000 in
private theorem uDxZ {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (P:0<= a)
 (r:0<= z)
 (b0:0<= m)
 (b3:wc9 o g m)
 (x:0<= k+2*i-m)
 (F:0<= k+2*i)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:wfY a d o i)
 (Q:0<= g)
 (c4:0<= s)
 (f0:0<= yy)
 (d1:wdS g yy)
 (M:0<= -l+2*s-o)
 (y:0<= k+3*i+T)
 (b7:wdT R e π₀)
 (e7:wdg T π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:wdo a o R T g uu)
 (h9:wdC a o yy R g zz)
 (d6:0<= xr)
 (p:wdS xr yr)
 (f2:wlu uu zz yr)
 (j:0<= 1-R-T+v)
 (L:0<= 1-rA)
 (a9:wq5 R T v rA)
 (g5:qDs R T rA)
 (a2:zM1 a o R rA)
 (old62:qeg k a d o i T v)
 (ud9:0<= 1+o)
 (ucp:wxH e o d g)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ueY:wf3 k i m)
 (plusboost63:bZo b m k i)
 (plusbs:0<= i-b)
 (plusintD:wun d)
 (ub1:bZO b a k R)
 (uce:wi8 a z)
 (udd:wnj k)
 (pluspbc50:qpg a R)
 (pluspbc8:qTO a R i k T v o d)
 (bad62:5*k+4*s+3*a-12*d+13*o+2*z+22*i-6*b+1*yy+5*H-13*T+14*v<0) : False:=by
 obtain a2|a2:=a2
 ·exact uDxX I w A P r b3 x F V h Q c4 f0 M y b7 e7 rowX63 b9 N f1 B a8 h9 d6 p f2 j L a2 old62 ub3 ubn plusboost63 plusbs ub1 uce udd pluspbc50 pluspbc8 bad62
 ·exact uDxY I w A P r b0 b3 x F V c7 h Q c4 f0 d1 M y b7 e7 rowX63 b9 N f1 B a8 h9 d6 p f2 j a9 g5 a2 old62 ud9 ucp ub3 ubn ueY plusboost63 plusbs plusintD ub1 uce udd pluspbc50 bad62
set_option maxHeartbeats 140000000 in
private theorem uDxI {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (I:0<= -i+e)
 (w:0<= H)
 (A:0<= 1-i-H)
 (P:0<= a)
 (r:0<= z)
 (b0:0<= m)
 (b3:wc9 o g m)
 (x:0<= k+2*i-m)
 (F:0<= k+2*i)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:wfY a d o i)
 (Q:0<= g)
 (c4:0<= s)
 (f0:0<= yy)
 (d1:wdS g yy)
 (M:0<= -l+2*s-o)
 (y:0<= k+3*i+T)
 (b7:wdT R e π₀)
 (e7:wdg T π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:wdo a o R T g uu)
 (h9:wdC a o yy R g zz)
 (d6:bZ9 xr yr)
 (p:wdS xr yr)
 (f2:wlu uu zz yr)
 (j:0<= 1-R-T+v)
 (L:0<= 1-rA)
 (a9:wq5 R T v rA)
 (g5:qDs R T rA)
 (a2:zM1 a o R rA)
 (old62:qeg k a d o i T v)
 (ud9:0<= 1+o)
 (ucp:wxH e o d g)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ueY:wf3 k i m)
 (plusboost63:bZo b m k i)
 (plusbs:0<= i-b)
 (plusintD:wun d)
 (ub1:bZO b a k R)
 (uce:wi8 a z)
 (udd:wnj k)
 (pluspbc50:qpg a R)
 (pluspbc8:0<= a+2*R+i-1\/0<= k+a+3*i-2*T+2*v+2*o-4*d):
 0<=5*k+4*s+3*a-12*d+13*o+2*z+22*i-6*b+1*yy+5*H-13*T+14*v:=by
 by_contra! bad62
 obtain d6|d6:=d6
 ·exact uDxW I w A P r b0 b3 x F V c7 h Q c4 f0 d1 M y b7 e7 rowX63 b9 N f1 B a8 h9 d6 p f2 j L a9 g5 a2 old62 ud9 ucp ub3 ubn plusboost63 plusbs plusintD uce udd pluspbc8 bad62
 ·exact uDxZ I w A P r b0 b3 x F V c7 h Q c4 f0 d1 M y b7 e7 rowX63 b9 N f1 B a8 h9 d6 p f2 j L a9 g5 a2 old62 ud9 ucp ub3 ubn ueY plusboost63 plusbs plusintD ub1 uce udd pluspbc50 pluspbc8 bad62
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem r72pb (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .pb k l s a d o i b yy P R H T v):
 0<=5*k+4*s+3*a-12*d+13*o+2*(a%2)+22*i-6*b+1*yy+5*H-13*T+14*v:=by
 have old62:=qwd r pr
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
 ·clear*-r0;omega
 ·clear*-r34;omega
 ·clear*-r35;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-r11 r9;omega
 ·clear*-r15 r18;omega
 ·clear*-r15 r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-r31;omega
 ·clear*-r17;omega
 ·clear*-red;omega
 ·clear*-r45;omega
 ·clear*-r38;omega
 ·clear*-r39;omega
 ·clear*-r24;omega
 ·clear*-r18 r23 r44 r6 r7 r9;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-tx;omega
 ·clear*-tz;omega
 ·clear*-tv;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-eu na;omega
 ·clear*-old62;omega
 ·clear*-r0 r7 r6 r5 r13;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r11;omega
 ·clear*-r33 r0 r3 r5 r11;omega
 ·clear*-r3;omega
 ·clear*-;omega
 ·clear*-r40;omega
 ·clear*-;omega
 ·clear*-r32;omega
 ·clear*-;omega
 ·exact Or.inr (xI8 r pr)
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionPb72
section ProofsCompanionPbTriple72
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
private def bKD:=tree85 jP (fun i=>[jGHM,jGAhU,jGAhV,jGO7,jGAhW].getD i jGHM) (rL8 [(wLk),((fun t=>jD (t%268435456) (t >>> 28))),(wDC),(wBB),(wJ3),(wA),(wZU),(wAB),(wDx),(wB1),(wLa),(wBm),(wC7),(wDH),(wGZ),(wHO),(wGU),(wGq),(wKC),(wRj),(wAW),(wQW),(wRw),(wJN),(wIN),(wKt),(wFr),(wSU),(wZ),(wAk),(wEf),(wAh),(wHx),(wCT),(wVk),(wS5),(wDl),(wC)] (wLk)).get (wLk) 6 3 6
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
 (b3:wc9 o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:wfY a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:wdT R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (b1:wds a i R m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:wdo a o R T g uu)
 (h7:0<= a-o-yy+R-g+zz)
 (h9:wdC a o yy R g zz)
 (d6:bZ9 xr yr)
 (p:wdS xr yr)
 (f2:0<= -uu+zz)
 (c0:0<= yr-uu)
 (j:0<= 1-R-T+v)
 (e4:wkh k s a d o z i b)
 (a4:zu3 k a z i b H v)
 (L:0<= 1-rA)
 (U:bZH g)
 (a2:0<= -2-a+o-R+rA)
 (G:bZH i)
 (a0:bZH H)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ueY:wf3 k i m)
 (uk1:bZS xr)
 (ucO:bZS R)
 (ucf:bZZ d)
 (uiT:wpo k)
 (ugo:wgX a z)
 (uch:xDR a z)
 (plusintD2:whV d)
 (plusintz:whV z)
 (u01:FAG zz xr)
 (ubb:bZQ a z)
 (pluspbc110:xbm R)
 (pluspbc127:zu8 d)
 (pluspbc129:zu8 o)
 (pluspbc58:qpg d R)
 (pluspbc9:Fyo a R i k T v o d)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFGK
  (jP 52 (bKD 0xedd9e6ad4eabee17dc0501a605316984a47de029e71a1602108049e713e8b969812cd69bc2005d60c16f07866e1f0f08d07c0b00057314f9c4f9394dc13f5f78320f847554f0a9e0280d3069854c1a61291cd814c71a1602108049e713e8b9a59ad378400ba02ba9aa618d3bb5b3b00bf6a2c6969326144214e26c201b8b06980729490780f1808f01a9ca9c1870e765b1d8057d86ca2e1165171daa86713bef5041a70ec0e0b) (jP 51 (bKD 0x9c23e11b78b7937d6ccd26c5b03448a73fe2efa04fe148dde5684e8560185f825155fb1d93780af466934a82a6d15639ccf86b6815a704bc0394e3c3407938ce20413048a62aaa0809ccf443123a3184c0f780602470600f1e2fc0025e20f1639df83f7a101ef0744e0b) (jP 57 (bKD 0x1e56220a3703656ced88d06e0342a0e91c4727ea36b637e0acff8b56a2015f253255170bcabc4308bc4451794ae68477248e395cc2c99412033af00f7012039211c1f7b2706bef0c7a2c1a6c4c6dc294a5377153b38fdbad2d6100cf140f70cd2e6b703656ced88d06e034348e91c42ace3fe9602c6fc159ff4de0d8bb1f613406f1538dbc68a27339bf685863099b782e47b5f78c66ce036f1636e312954dc555ce37a6cdddec80678a07b8668709adc0d95b3b62341b8a21ee3885c9c6fe0734a0b1bf0567fbd7080c6634eed6cec02fdadf1a5a1f46a614439ce874e3782ec0394a443707ecd8d516040639854e765b1db1ce6c9be1a4996610e7021caed6538af9d9817e73029c3d3bd611246f4e0f066c7bc0dc54c7f406ce97e98b01cd86d3940b8de9b0e854c160180386c6158c1b18253b22d0c6f502c614b3c6d690ad0c6021cafd04670d815be1b43b94ee85a1d05633bd11f21bfc1f62fd808a06184440ef81f616f80a0e29831a9f877c457f3a1fa471228b8c3d1bea09c5fac57e8e808af9d2d1d2b453d25369ee64e9fd22b09e0339781ee1915d2b06054e1d85b0761540239f6137c047126471108872becb329c15f795fc1d93d40b55b05b02905f784a788a784a78b70e210a78c8b89cd8e05804581102019c6fd074e8f80df4c4a09e47aa704e01815387616c1d8450d226c3984991a4409004029ce37d9e98bc164a541007e27) (bKD 0x796a856c088508560265f831101caf900448014782127d5a857f61d89be68553168daac738dfb1a9a30a045da0a3c2c8f8c6c8a202bbf25770b2e841dc4b58c19741ac6143b043b8e1f472ff5dc048e14a400b10edaba5977f0a3170d760ec26f029954cea60530b40a716c6c8e87f61344084f2953f0690fb88f8a0df0376298e8f488b5639cbf45ad3c0de899051e020891a1983eb6ad4aaa6153002863c0aa55510690f44520ab1548ddc71c737e361813bbb157c1e41cae83a00837c121e8321e8621a852c1a14f1b939bfd05479ec978347f86c0aa8f851f16f1d1b0370a30a6c08dc5b43a63a7f9e25703780d48018499a637f080179dab5553784de26f8345d088a4d086e01b89163538f46737e8b4264061abd1af076f7ae83a16f2685a1300c36854c0dc54c714e6ff41d1c43ae86fe0c9de1d9b1b8356a60e609e727fc240443004dcf28bbb11d3f900449013f81cdfc0539be8eaca3825f045ae35ede9aa535d3a29639c6fd0c581b8690dd04ba04be15b3c28a628e1a753c2148a003de0b31f0747323603479c8bc5162259808bc1a219cd862c541908c8e37da3c6b2628f75cb908bfe1157e69bdfb05a1b091a1228b8ce2fdbc142362040afe01cab181783e09c1314e48e6395eb4407647467b6384e07bc03052342c07a6bb5876b008c144c08d951b1122722c11b895d186404a4568043238ff5f5691b91bf08ab7b8ea8462241bd037314c3a1e888b2b1ce5fd165a79532a37f42b57d08d82224379cdc06e2d0e9c3a0379f4511cbfb783446f0a98e654dfd0d03e220a3748c5a4268cd3fc274e8fdb0c4d37c0180b181503fb76d9b1a6ad7e1afc0687b85b83b84408081f70c809331d96114717e53864f124e2dd440fc2129c406399f978f90f4735879787127ddace3f2fc77a53cc780fe7b03dc374f902be572819a69b8da6c05e6e8a0d4693001ec104717e6bb015c905d807014907e0f127a340560bb000028604c1e47))))
  ⟨⟨⟨⟨⟨a6,⟨u,I⟩⟩,⟨⟨w,A⟩,⟨b5,h4⟩⟩⟩,⟨⟨⟨h8,b0⟩,⟨b3,x⟩⟩,⟨⟨V,c7⟩,⟨h,Q⟩⟩⟩⟩,⟨⟨⟨f0,⟨M,h6⟩⟩,⟨⟨y,b7⟩,⟨rowX63,b9⟩⟩⟩,⟨⟨⟨b1,N⟩,⟨f1,B⟩⟩,⟨⟨a8,h7⟩,⟨h9,d6⟩⟩⟩⟩⟩,⟨⟨⟨⟨p,⟨f2,c0⟩⟩,⟨⟨j,e4⟩,⟨a4,L⟩⟩⟩,⟨⟨⟨U,a2⟩,⟨G,a0⟩⟩,⟨⟨ub3,ubn⟩,⟨ubd,ueY⟩⟩⟩⟩,⟨⟨⟨⟨uk1,ucO⟩,⟨ucf,uiT⟩⟩,⟨⟨ugo,uch⟩,⟨plusintD2,plusintz⟩⟩⟩,⟨⟨⟨u01,ubb⟩,⟨pluspbc110,pluspbc127⟩⟩,⟨⟨pluspbc129,pluspbc58⟩,⟨pluspbc9,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
private def bKE:=tree85 jP (fun i=>[VDj,jGAhY,jGAhZ].getD i VDj) (rL8 [(wN9),(wDP),(wX5),(wEx),(wGM),(wXE),(wAh),(wBf),(wFf),((fun t=>jD (t%268435456) (t >>> 28))),(wX3),(wZU),(wHx),(wSt),(wSU),(wGq),(wHO),(wKC),(wDw),(wKn),(wNM),(wY8),(wBb),(wJt),(wGZ),(wIh),(wHu),(wHg),(wAO),(wFy),(wAb),(wBr),(wA),(wBW),(wRb),(wBx),(wQW),(wAy)] (wN9)).get (wN9) 6 2 6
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
 (b3:wc9 o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:wfY a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:wdT R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (b1:wds a i R m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:wdo a o R T g uu)
 (h7:0<= a-o-yy+R-g+zz)
 (h9:wdC a o yy R g zz)
 (d6:bZ9 xr yr)
 (p:wdS xr yr)
 (f2:0<= -yr+zz)
 (c0:0<= yr-uu)
 (j:0<= 1-R-T+v)
 (e4:wkh k s a d o z i b)
 (a4:zu3 k a z i b H v)
 (L:0<= 1-rA)
 (U:bZH g)
 (a2:0<= -2-a+o-R+rA)
 (G:bZH i)
 (a0:bZH H)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ueY:wf3 k i m)
 (ucO:bZS R)
 (ucf:bZZ d)
 (uiT:wpo k)
 (ugo:wgX a z)
 (uch:xDR a z)
 (plusintD2:whV d)
 (plusintz:whV z)
 (u01:FAG zz xr)
 (ubb:bZQ a z)
 (pluspbc110:xbm R)
 (pluspbc127:zu8 d)
 (pluspbc129:zu8 o)
 (pluspbc58:qpg d R)
 (pluspbc9:Fyo a R i k T v o d)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFGL
  (jP 44 (bKE 0xb44389e8e93780ffa3a66f0dd22a8f3a5e2c1b82ce01c871a1793de5ee55850190df034568740da16c0d81b04a60a04a71a2ce9fe81c0d8d78355bca33bc0dcadcedc14c26c26d31451d4fc5de66fe0995f9346853b0cb0d6e14ad25125246829f5275d478e3745c45c50c100cf480f70e14f3b3f78c66ce336f2616e0daa6e29cee6e6327cc047c03dc2d4fead44af48387814f1a2e153c781045862f0e02b7e1540cdce57ef3022e46d053fc1f25f660cd7316e67ef0c7a2c1a6c4c6dc294a5377153b391dbad2d5100cf140f70cd1e67703656ced88d06e034348e91c42ace47e9582c6fc15a1f2de0d8bb1f613406f1538dbc68a27339df685862099b782e3ff03a9f200890027f038ee67ee14669518cd46d8190ca9712ace3fa59b774080cea01ee189bedc6c3be06f1a985bc62873701b866422857d0878304e5fd4c1a220d8b7f83c33f58dc068f9c8be22de948be01a38d30612de8775634198731cafed5cb2434120b8dcc8bff00c32c88a04f19f6f46a94f514b1ce37ec5861b0349b184ad025f0a4be39806c0d1c745c2a7c545c03445a7c19643830106471ff72f1b78c4dab54ca0c27cd17bc2415c54fb1d93780af466934a82a6d15639cdf86b6615a704bc0394e3c342791038e001179d24240116098494c650c01744574549ce37cefa47cc26f00a2ac80824f9d28b8837c0bcabcfe0430e83a0986a1b93b7f506f997f82b23e4d1a050dc26e01057c0e2b85c3e81e1238d3c76273be761114f489e8778361f94d0740106f8243d0643d0c4350a583429e37273bfa0a953d12f0683711004388d1728b830bee36bb329f1174a72cab4cce87aee98719b317ed80f70f45fab50ba90c90c3241170044037c045f9517e0ae915d029e05bdc47614cb472fe5692afe429e52fb2d0e37f0a42728b30acc0083780892a24fe04681131441ce1b839bf785b0750a113e0e03e4a187e130fc04402d00360458b1600e3681c6c052020ce20bcd3a4397f15a4a5d2852272cb5e83d3fc2905eb0d00065384a7018161c1b03616c1d843e9f606c245c6a08ee53adf4240a1b0fbf0820f1014e532534df1a1a5a3a4459a5a1a48b6a77a34af3a7d320c033a2c0f70ec0e37) (bKE 0xc99b83ab55a0091b90d90687b888b0a64e87db029129e1dab777404196343127d0794d0742de06e56e76e0e61d0378ac75ffe0589a0885152dfc184bca39c2e711bd255386c645023428d095ce6fd7a48f0b3a955f8040563c3927e4de81b98a61d0f4445958e733e8b2d3c22126546fe8572750b3ba7490287b07616c8689b0ca677d8cc20d8e3fd1674594de49fa7646d40d96f332040393f15012322808c7e83c2053b72dc0337c2fabc0d6191f13c9b1ed253b1c7d28dc809f2c0f700e03920f89f4d61d600215e05255222244221a0a624444e737eb1f913340a7a1a45de18018cdc26e26f3b080dc46035708d830c48275fe0604f2c90e652a606fe87867300319b84dc4de76101b88c06ae11b0618904ebfc0c09e5921cca54c187d0f0ceead3ae6c153e0de06f0b783bc1604ef0917803021802660266416046338ff29ea68efc2e88b0fd5aa19a1a80683a85b952e580600e0b181630ac60d8c129d9168637a81630a59e36b4856863010e5fe823386c0adf05a1dca7742d0e82cbfc62e440c97045811614583160cc8884c6520458cff4284c61002b738ffb5e2991b8d8613b933a109d0517bc05fcc15386c1b16c3b19cdf6245834499330888723ca64cb7af815c167876ef5125cc016c70618b8604581da12283b01909814fc4a623489053806c630a011cce3fd6f570d6e3b746c2829b9c5e029e3f847f00be18ff85165a2c05681f310ac197c0858a9f0339c9a3e6eff197c8eff38fed53b5c4f7ce897c053c5e6ff4e9010e03d8ec04370586cb62b0391406cb00aef2a8ce2f4bd4216b102ce1cb5d014fb1d81869c6c365b1d805fd953868b51848824ce2f53d3236065c38679808701a9ca9c1870e361b2d8ec02bec3651708b28b8ed54338bdf7a820cf87ac780a757cabe06129c360d9362d9f200fdb1fc4d2080935808439de17b581670f57e31))
  ⟨⟨⟨⟨⟨a6,⟨u,I⟩⟩,⟨⟨w,A⟩,⟨b5,h4⟩⟩⟩,⟨⟨⟨h8,b0⟩,⟨b3,x⟩⟩,⟨⟨V,c7⟩,⟨h,Q⟩⟩⟩⟩,⟨⟨⟨f0,⟨M,h6⟩⟩,⟨⟨y,b7⟩,⟨rowX63,b9⟩⟩⟩,⟨⟨⟨b1,N⟩,⟨f1,B⟩⟩,⟨⟨a8,h7⟩,⟨h9,d6⟩⟩⟩⟩⟩,⟨⟨⟨⟨p,⟨f2,c0⟩⟩,⟨⟨j,e4⟩,⟨a4,L⟩⟩⟩,⟨⟨⟨U,a2⟩,⟨G,a0⟩⟩,⟨⟨ub3,ubn⟩,⟨ubd,ueY⟩⟩⟩⟩,⟨⟨⟨ucO,⟨ucf,uiT⟩⟩,⟨⟨ugo,uch⟩,⟨plusintD2,plusintz⟩⟩⟩,⟨⟨⟨u01,ubb⟩,⟨pluspbc110,pluspbc127⟩⟩,⟨⟨pluspbc129,pluspbc58⟩,⟨pluspbc9,bad62⟩⟩⟩⟩⟩⟩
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
 (b3:wc9 o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:wfY a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:wdT R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (b1:wds a i R m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:wdo a o R T g uu)
 (h7:0<= a-o-yy+R-g+zz)
 (h9:wdC a o yy R g zz)
 (d6:bZ9 xr yr)
 (p:wdS xr yr)
 (f2:wlu uu zz yr)
 (c0:0<= yr-uu)
 (j:0<= 1-R-T+v)
 (e4:wkh k s a d o z i b)
 (a4:zu3 k a z i b H v)
 (L:0<= 1-rA)
 (U:bZH g)
 (a2:0<= -2-a+o-R+rA)
 (G:bZH i)
 (a0:bZH H)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ueY:wf3 k i m)
 (uk1:bZS xr)
 (ucO:bZS R)
 (ucf:bZZ d)
 (uiT:wpo k)
 (ugo:wgX a z)
 (uch:xDR a z)
 (plusintD2:whV d)
 (plusintz:whV z)
 (u01:FAG zz xr)
 (ubb:bZQ a z)
 (pluspbc110:xbm R)
 (pluspbc127:zu8 d)
 (pluspbc129:zu8 o)
 (pluspbc58:qpg d R)
 (pluspbc9:Fyo a R i k T v o d)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 obtain f2|f2:=f2
 ·exact uDxK a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 N f1 B a8 h7 h9 d6 p f2 c0 j e4 a4 L U a2 G a0 ub3 ubn ubd ueY uk1 ucO ucf uiT ugo uch plusintD2 plusintz u01 ubb pluspbc110 pluspbc127 pluspbc129 pluspbc58 pluspbc9 bad62
 ·exact uDxL a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 N f1 B a8 h7 h9 d6 p f2 c0 j e4 a4 L U a2 G a0 ub3 ubn ubd ueY ucO ucf uiT ugo uch plusintD2 plusintz u01 ubb pluspbc110 pluspbc127 pluspbc129 pluspbc58 pluspbc9 bad62
private def bKF:=tree85 jP (fun i=>[FU9,jGja,jGAhb].getD i FU9) (rL8 [(wWq),(wKt),(wJu),(wH1),((fun t=>jD (t%268435456) (t >>> 28))),(wQu),(wSU),(wZU),(wA),(wK2)] (wWq)).get (wWq) 6 2 4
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
 (b7:wdT R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b1:wds a i R m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (h7:0<= a-o-yy+R-g+zz)
 (d6:bZ9 xr yr)
 (p:wdS xr yr)
 (c0:0<= yr-zz)
 (j:0<= 1-R-T+v)
 (L:0<= 1-rA)
 (a2:0<= -2-a+o-R+rA)
 (G:bZH i)
 (a0:bZH H)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ueY:wf3 k i m)
 (ucO:bZS R)
 (ucf:bZZ d)
 (plusintD2:whV d)
 (pluspbc110:xbm R)
 (pluspbc129:zu8 o)
 (pluspbc58:qpg d R)
 (pluspbc9:Fyo a R i k T v o d)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebU k a d o z i b yy R H T v g e m π₀ xr yr zz rA)
   jFGM
  (bKF 0x32811244850b009ec9bc37ec18cdde1a7586777b796f34fabe0d814e01c671e19a79938a15124922f56c54848b257414f161c0d0c7a0539def3462434dcb4b8359e905378344d2881b1a4a2034ef7a91cd1bc018091a14a74f093786f0dfb66d3d8ec1a28a787c5ee80cf00e538d0b13b883283801a3a8580f2234676f86f837d29c0da22845845929b8eef5ad8e56a9c0a7010138f0d53a691210077de8dd5496f3fa7559dbe6cfe8d3e428f66de027c049ce34334e737a6c8a60d134fd1dbf8b5d84219966f027e01ca918162730dc0dc1bd0dd14c06c86de3b7f8626eb0ccb37813f00e148e0c938be76de02b6a6f3636361a515ab3c1a98de8407300e528d0b139cdf4d1ec1b06c0d0a28d59ddf6f28b06f1080e7850fce3a169e2fc3368e031bc21d94e0a7037f58b12d05bc48bc16b8a9f2d1e16a0e11def4ce81e745eab4e0f57b8520520dea4483648a4a65a22ca77bc34d6800dd140a7808024706a9dd266280501b91b1ad44d1442a429913478beba16b0044e95dc8b5e0ccf8c6166f06f06f2b012909b1d30d314260a4777d175280062124c2552e0d8be68340deba4d12992995a8b99dcfd2a9809cdc0a78523f1be0df037ab008a7a13789148a627d111dffb5989f4053c2f0e31)
  ⟨⟨⟨⟨⟨a6,I⟩,⟨w,b5⟩⟩,⟨⟨h4,h8⟩,⟨b0,⟨x,V⟩⟩⟩⟩,⟨⟨⟨c7,Q⟩,⟨f0,⟨h6,b7⟩⟩⟩,⟨⟨rowX63,b1⟩,⟨N,⟨f1,h7⟩⟩⟩⟩⟩,⟨⟨⟨⟨d6,p⟩,⟨c0,j⟩⟩,⟨⟨L,a2⟩,⟨G,⟨a0,ubn⟩⟩⟩⟩,⟨⟨⟨ubd,ueY⟩,⟨ucO,⟨ucf,plusintD2⟩⟩⟩,⟨⟨pluspbc110,pluspbc129⟩,⟨pluspbc58,⟨pluspbc9,bad62⟩⟩⟩⟩⟩⟩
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
 (b3:wc9 o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:wfY a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:wdT R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (b1:wds a i R m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:wdo a o R T g uu)
 (h7:0<= a-o-yy+R-g+zz)
 (h9:wdC a o yy R g zz)
 (d6:bZ9 xr yr)
 (p:wdS xr yr)
 (f2:wlu uu zz yr)
 (c0:bZ2 yr uu zz)
 (j:0<= 1-R-T+v)
 (e4:wkh k s a d o z i b)
 (a4:zu3 k a z i b H v)
 (L:0<= 1-rA)
 (U:bZH g)
 (a2:0<= -2-a+o-R+rA)
 (G:bZH i)
 (a0:bZH H)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ueY:wf3 k i m)
 (uk1:bZS xr)
 (ucO:bZS R)
 (ucf:bZZ d)
 (uiT:wpo k)
 (ugo:wgX a z)
 (uch:xDR a z)
 (plusintD2:whV d)
 (plusintz:whV z)
 (u01:FAG zz xr)
 (ubb:bZQ a z)
 (pluspbc110:xbm R)
 (pluspbc127:zu8 d)
 (pluspbc129:zu8 o)
 (pluspbc58:qpg d R)
 (pluspbc9:Fyo a R i k T v o d)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 obtain c0|c0:=c0
 ·exact uDxO a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 N f1 B a8 h7 h9 d6 p f2 c0 j e4 a4 L U a2 G a0 ub3 ubn ubd ueY uk1 ucO ucf uiT ugo uch plusintD2 plusintz u01 ubb pluspbc110 pluspbc127 pluspbc129 pluspbc58 pluspbc9 bad62
 ·exact uDxP a6 I w b5 h4 h8 b0 x V c7 Q f0 h6 b7 rowX63 b1 N f1 h7 d6 p c0 j L a2 G a0 ubn ubd ueY ucO ucf plusintD2 pluspbc110 pluspbc129 pluspbc58 pluspbc9 bad62
private def bKG:=tree85 jP (rL8 [Fl6,jGAhd,jGAhe,jGAhf,jGAhg,jGAhh,jGAhi,jGAhj,jGAhk,VT0] Fl6).get (rL8 [(wEl),(wNM),(wRm),(wFy),(wTE),(wPf),(wJP),(wDB),(wBu),(wX),(wWm),(wFx),(wHb),((fun t=>jD (t%268435456) (t >>> 28))),(wVH),(wZk),(wBx),(wBP),(wFH)] (wEl)).get (wEl) 6 4 5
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
 (b3:wc9 o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:wfY a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:wdT R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (b1:wds a i R m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:wdo a o R T g uu)
 (h9:wdC a o yy R g zz)
 (d6:bZ9 xr yr)
 (f2:wlu uu zz yr)
 (c0:0<= yr-uu)
 (j:0<= 1-R-T+v)
 (a4:zu3 k a z i b H v)
 (a9:wq5 R T v rA)
 (a2:0<= a-o+R-rA)
 (G:bZH i)
 (a0:bZH H)
 (ub3:0<= 1-i)
 (ubd:0<= -b)
 (ueY:wf3 k i m)
 (uk1:bZS xr)
 (ucO:bZS R)
 (ucf:bZZ d)
 (ugo:wgX a z)
 (plusintD2:whV d)
 (plusintz:whV z)
 (ubb:bZQ a z)
 (pluspbc129:zu8 o)
 (pluspbc58:qpg d R)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebW k l a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFGN
  (bKG 0x162d5a95b50366268635471550acd33e117145c1170d3c88f6117086c1170398286a71e0a3da528757d3e4e3de62e053f747b027e294b950cdbe7b06c3b23086c5b0502c27b0b0a7c757dbcf0c8c6d81bdd8409f8771ea02023b3f038516f2609438d40d387843c4eecc34708a340c22ad54b8b84ebfa95b865387c3bb8409f878ff52b5c65c150c7be1be5b16c1b098bb16c116b4e6a655e747da7a2760680df86a7f50c7be1bebb06c262ec5b045ad39a99579d1f69e89d81a037e1923aa8dea04cc4d0c47119d9db40d9ce6139893666188c20c390602be8a6e4a6aa262be9d7f4bd70f0e38ab7630e17d027e253ba80ae0b68b08b2c36532ed0a7476b870d1afb3b3cc346e2c8b9a14b4a630e06f80901c988edff74b384b387606f016b96f01db88b5b94f8347845facc89a20b61d3ffaa8275de02d7037e24b3ce504c6f6d91322450684c530532757e867681bc266705e4c813f0cd7dc4674a0163730d15301b22959905307d4293aff32ec20fa4980daa1a13206fc3a5714131bcda0680de0d16c340344fb05a85050a6341d5fd1ba9c1f674b5681bef4013f1113ea56b8cb89c5431ef86f96c5b06c262ec5b045ad39a99579d1f699a0a276039e1a9fd04cde14134141349416c142a99da93c743f67450a25a0300df8667f3aa18f7c37d760d84c5d8b608b5a73532af3a3ed334144ec073c3247a099bc0c26828269282d8285533b5278e87ece8a144b40601bf0ccfd54620b401a8e1ea0f99bfc26620d826614596661618125c0b4170d3b21a744e87b63a4e9a1b045c06fc46377a83e66ff08b883609985165998586049702d05c34ec869d13a1ed8e93a686c11701bf118dc6015c1cf7c37c914d1448951420583708b3061061d8fda56a34e3dab5ac8a037c412fa0d8dbc4c414171521b5c1ae002c4370600b910428f89064630014a9a14eafa8d27f637039e1e1395086d706b8009b06c6413b80e241964060a54d0a757d4693fbd80e78703ed9c601de9e29e0d1dcb70dc54119371dc1be866344505b9d3ec301ff70a406f8782e601de9e29e0d4dc37150464dc7706fa198d11416e74fb0c07fdc2901be1d07d4eede0ede08a0a2f1a2f09173a670267061f00d05b80f80ec319033b9d3feab822fd88a0e55)
  ⟨⟨⟨⟨⟨a6,⟨u,I⟩⟩,⟨w,⟨A,b5⟩⟩⟩,⟨⟨h4,⟨h8,b0⟩⟩,⟨b3,⟨x,V⟩⟩⟩⟩,⟨⟨⟨c7,⟨h,Q⟩⟩,⟨f0,⟨h6,y⟩⟩⟩,⟨⟨b7,⟨rowX63,b9⟩⟩,⟨b1,⟨N,f1⟩⟩⟩⟩⟩,⟨⟨⟨⟨B,⟨a8,h9⟩⟩,⟨d6,⟨f2,c0⟩⟩⟩,⟨⟨j,⟨a4,a9⟩⟩,⟨a2,⟨G,a0⟩⟩⟩⟩,⟨⟨⟨ub3,⟨ubd,ueY⟩⟩,⟨uk1,⟨ucO,ucf⟩⟩⟩,⟨⟨ugo,⟨plusintD2,plusintz⟩⟩,⟨⟨ubb,pluspbc129⟩,⟨pluspbc58,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
private def bKH:=tree85 jP (fun i=>[Fzo,jGjb,jGjc,jGAhm,jGAhn,jGAho,jGMq].getD i Fzo) (rL8 [(wAo),((fun t=>jD (t%268435456) (t >>> 28))),(wMU),(wBu),(wQu),(wKR),(wBg),(wZn),(wR3),(wPB),(wIc),(wCy),(wH4),(wAZ),(wDw),(wNH),(wHO),(wJu),(wTJ),(wF0)] (wAo)).get (wAo) 6 3 5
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
 (b3:wc9 o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:wfY a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:wdT R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (e1:wtX s yy π₀ d o T)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:wdo a o R T g uu)
 (h7:0<= a-o-yy+R-g+zz)
 (h9:wdC a o yy R g zz)
 (d6:0<= xr-yr)
 (f2:wlu uu zz yr)
 (c0:0<= yr-zz)
 (j:0<= 1-R-T+v)
 (e4:wkh k s a d o z i b)
 (a4:zu3 k a z i b H v)
 (a9:wq5 R T v rA)
 (U:bZH g)
 (a2:0<= a-o+R-rA)
 (G:bZH i)
 (a0:bZH H)
 (ubd:0<= -b)
 (ueY:wf3 k i m)
 (uk1:bZS xr)
 (ucO:bZS R)
 (ucf:bZZ d)
 (uiT:wpo k)
 (ugo:wgX a z)
 (uch:xDR a z)
 (plusintD2:whV d)
 (plusintz:whV z)
 (ubb:bZQ a z)
 (pluspbc110:xbm R)
 (pluspbc127:zu8 d)
 (pluspbc129:zu8 o)
 (pluspbc58:qpg d R)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFGO
  (bKH 0xc55b80770f26f16f253e22c62c62c915b3b9fb07f18519900209c1d6ef5ebb7057c0520e48460f99709713145f18bea6fcf783789b948b81bf06e2168253c98e9611d5f28781209bc3f9fa52080770c9be5bf5bef70dc9b56c5a2224f8141999daea75b92df049c3697c9932f019378b7ab799b81b90da8d83783401122994c9d1f148532dc04de02009221f07f70f16fe3bfaa2e714114488bbc31792660f81bc14f9d4f6ebcbc7781278771e9a8a2906e6cc1a8b987022c03808660c3343109b15213438096399f53c3502b87ac5a9a572e033b79cdc8a631b08a04c060c1530228d40e8fd306de0a7a29d0357f13830a206208993ee226613ec2d8230e999d6fd214ea037c1338a6d8a6740f1dee6cc1a8b99e2c58a70b0a910d2220c13702985140362a2e18a0b701e92bee3c212ea72be50198a531d12c2337da6e38987161cb631bcb6031f601bc5172d894f337ca933a5e4c935637bb42d014f1059db838987161c8d8e2f245c111d1706e145c917253ce9fef2be1451bd3c5ef14314053c455f2007611ad6dae45cc30fb28030804c992816193a9335e526004f4e72b3b3250299f403f4149805301202961583c708b08e1261e874fa3d0455a6714a49ccf64eab407bc2c57ac5a9c17351694e5017027dd868cd1c406c5484d25672bea37091b400c058d0b03ce02edca99a90364514685301a250d4b2b395e8a8d83e19809fc334fb179409384c78be8370d4c38b05a01f4014f891e8e3d829c176a743f08237aaa6a07a8fa2709c14ea7c293a90b72ef3751cbfc241a4a60fa188413f8093a468681f693829d4f85275216e5de3884ae3397f848343f454c0abc049d234340f58b07703cfbf15ac6b50114b6b0ad406f05ac12c2a48e97d1645e05a226f8e00f2d58413f2e3a051e80b817030a8ec7c02015c1c4bc18bd02940a8ddc0239b84b8c7700550f7000680b8c11a3b7f5505fc18e035411b0a88c171d83e2f1c0bef8699a7b836549c4068f272fe903fe6814f00c048d0bc3c6e0716f877c71618b0c5888918608b14973656ccece87f68b7f8a281300a7c3e27709dbe34fa1d2a99da92b9cafd42989b829829f00e448d0b83c5013a1ddd8007826c0000a2c180fcd1846c0986e662e74bc789c1369c13700c238d09c3e75c316f8efaec6d034462ec1b0538342a6343d79cefa796813f8643ef367712de77dd0d2d06266d0a63454e6276727ea53025f407b85e2e9ee83145fe317f886848bf12bbc48bf18b00aeef16045fc08f706a4c8a6303e015c2f1f59c9f22fd1a23063e03509282f87a8d3869c060b60ec2d82d23606c08b198030c2024ce77e6526236f06c0e59)
  ⟨⟨⟨⟨⟨a6,⟨u,I⟩⟩,⟨⟨w,A⟩,⟨b5,h4⟩⟩⟩,⟨⟨h8,⟨b0,b3⟩⟩,⟨⟨x,V⟩,⟨c7,h⟩⟩⟩⟩,⟨⟨⟨Q,⟨f0,M⟩⟩,⟨⟨h6,y⟩,⟨b7,rowX63⟩⟩⟩,⟨⟨b9,⟨e1,N⟩⟩,⟨⟨f1,B⟩,⟨a8,h7⟩⟩⟩⟩⟩,⟨⟨⟨⟨h9,⟨d6,f2⟩⟩,⟨⟨c0,j⟩,⟨e4,a4⟩⟩⟩,⟨⟨a9,⟨U,a2⟩⟩,⟨⟨G,a0⟩,⟨ubd,ueY⟩⟩⟩⟩,⟨⟨⟨uk1,⟨ucO,ucf⟩⟩,⟨⟨uiT,ugo⟩,⟨uch,plusintD2⟩⟩⟩,⟨⟨plusintz,⟨ubb,pluspbc110⟩⟩,⟨⟨pluspbc127,pluspbc129⟩,⟨pluspbc58,bad62⟩⟩⟩⟩⟩⟩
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
 (b3:wc9 o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:wfY a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:wdT R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (b1:wds a i R m)
 (e1:wtX s yy π₀ d o T)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:wdo a o R T g uu)
 (h9:wdC a o yy R g zz)
 (d6:0<= xr)
 (f2:wlu uu zz yr)
 (j:0<= 1-R-T+v)
 (a4:zu3 k a z i b H v)
 (a9:wq5 R T v rA)
 (a2:0<= a-o+R-rA)
 (G:bZH i)
 (a0:bZH H)
 (ubd:0<= -b)
 (ueY:wf3 k i m)
 (ucO:bZS R)
 (uiT:wpo k)
 (ugo:wgX a z)
 (plusintD2:whV d)
 (plusintz:whV z)
 (ubb:bZQ a z)
 (pluspbc110:xbm R)
 (pluspbc129:zu8 o)
 (pluspbc58:qpg d R)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 exact IntSum67.sumFalse
  (ebX k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA)
   jFGP
  (jP 42 (jP 29 (wDO 0x36d3c29e068a906e0dc2a04626e2dc0df218c684502dceafb0f3701df) (wFx 0x1a8e2df86fcd1606f1d808a34034f1724c8b4f5f3abf4fc3781df)) (jP 43 (jP 38 (jP 29 (wFy 0x2a109ae0d7000f60d8c827701c6832c80c14a9a14ebfa8d27f1b01df) (jD 1197201 0x5558a9f0a7d0a7114c8d100a4fc6cd81854f275cda33afeffa7df05381df)) FkH) (jP 43 (jP 38 (jP 37 (jP 40 (jD 1062028 0x255153c29fd6b1298a2c0df0d12a3afe6f253825f) (jP 41 (jD 1053324 0x15d1bc37810c36aac91808c8a7638bd85786e097) (jP 45 (jP 29 (wBu 0xa862df0df368360d84c5d8f608b5a73532af3a5ed3d0fb01df) (jP 46 (jD 1475726 0x5a85c5860c309db8e88da114e36c7328369b33a3edfeb6a2e6025f) (jP 44 (jD 1340558 0xd41c5f41f43843146890dce53d99d9d1f45e0aec205b4c025f) (jP 23 (wI6 0xa22c2184708d8e461455a6714b29d3fc66ee6d4d817f) (jP 23 (jP 20 (jP 39 (wVH 0xda06caad0ab4461135435716ac06a76ac0c317a49ab292cc3d3adea4a11d3aba9aa46a814f) (wH4 0x6a38987061c7616806f1d80c7d806f145cb6253ccdf2a4cec7933237ab44d014f)) (wAI 0xa50b0a9f053e36e022e18a01b1e2814c161c48b89f71e1011030e9d1f9b0299e8b95104894)) (wFy 0x1a8e2df86fcda0378ec0629bc76299ad3cdbe5273a7fb3185cdead017f)))))) (jD 1053324 0x15d1bc37810c36aac04e453abc8e86585786e097)))) (jP 20 (jP 40 (jP 35 (wZk 0x1a81a50f08789dc70e6c34708a344c22ad54b8b84ecfa95786338e70814f) (wBx 0x581011dbf81c087714)) (wNH 0xa80cade16f19b914c6361140980c182a60451a81d7fa60a9e0a74)) (wPh 0x3281c5df077c36f10d0466e09482c21d3844ce16833adf28323e38341e06834))) FkH) jGDt)))
  ⟨⟨⟨⟨⟨a6,⟨u,I⟩⟩,⟨w,⟨A,b5⟩⟩⟩,⟨⟨h4,⟨h8,b0⟩⟩,⟨b3,⟨x,V⟩⟩⟩⟩,⟨⟨⟨c7,⟨h,Q⟩⟩,⟨f0,⟨M,h6⟩⟩⟩,⟨⟨y,⟨b7,rowX63⟩⟩,⟨b9,⟨b1,e1⟩⟩⟩⟩⟩,⟨⟨⟨⟨f1,⟨B,a8⟩⟩,⟨h9,⟨d6,f2⟩⟩⟩,⟨⟨j,⟨a4,a9⟩⟩,⟨a2,⟨G,a0⟩⟩⟩⟩,⟨⟨⟨ubd,⟨ueY,ucO⟩⟩,⟨uiT,⟨ugo,plusintD2⟩⟩⟩,⟨⟨plusintz,⟨ubb,pluspbc110⟩⟩,⟨pluspbc129,⟨pluspbc58,bad62⟩⟩⟩⟩⟩⟩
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
 (b3:wc9 o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:wfY a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:wdT R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (b1:wds a i R m)
 (e1:wtX s yy π₀ d o T)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:wdo a o R T g uu)
 (h7:0<= a-o-yy+R-g+zz)
 (h9:wdC a o yy R g zz)
 (d6:bZ9 xr yr)
 (f2:wlu uu zz yr)
 (c0:0<= yr-zz)
 (j:0<= 1-R-T+v)
 (e4:wkh k s a d o z i b)
 (a4:zu3 k a z i b H v)
 (a9:wq5 R T v rA)
 (U:bZH g)
 (a2:0<= a-o+R-rA)
 (G:bZH i)
 (a0:bZH H)
 (ubd:0<= -b)
 (ueY:wf3 k i m)
 (uk1:bZS xr)
 (ucO:bZS R)
 (ucf:bZZ d)
 (uiT:wpo k)
 (ugo:wgX a z)
 (uch:xDR a z)
 (plusintD2:whV d)
 (plusintz:whV z)
 (ubb:bZQ a z)
 (pluspbc110:xbm R)
 (pluspbc127:zu8 d)
 (pluspbc129:zu8 o)
 (pluspbc58:qpg d R)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 obtain d6|d6:=d6
 ·exact uDxS a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 e1 N f1 B a8 h7 h9 d6 f2 c0 j e4 a4 a9 U a2 G a0 ubd ueY uk1 ucO ucf uiT ugo uch plusintD2 plusintz ubb pluspbc110 pluspbc127 pluspbc129 pluspbc58 bad62
 ·exact uDxT a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 e1 f1 B a8 h9 d6 f2 j a4 a9 a2 G a0 ubd ueY ucO uiT ugo plusintD2 plusintz ubb pluspbc110 pluspbc129 pluspbc58 bad62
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
 (b3:wc9 o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:wfY a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:wdT R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (b1:wds a i R m)
 (e1:wtX s yy π₀ d o T)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:wdo a o R T g uu)
 (h7:0<= a-o-yy+R-g+zz)
 (h9:wdC a o yy R g zz)
 (d6:bZ9 xr yr)
 (f2:wlu uu zz yr)
 (c0:bZ2 yr uu zz)
 (j:0<= 1-R-T+v)
 (e4:wkh k s a d o z i b)
 (a4:zu3 k a z i b H v)
 (a9:wq5 R T v rA)
 (U:bZH g)
 (a2:0<= a-o+R-rA)
 (G:bZH i)
 (a0:bZH H)
 (ub3:0<= 1-i)
 (ubd:0<= -b)
 (ueY:wf3 k i m)
 (uk1:bZS xr)
 (ucO:bZS R)
 (ucf:bZZ d)
 (uiT:wpo k)
 (ugo:wgX a z)
 (uch:xDR a z)
 (plusintD2:whV d)
 (plusintz:whV z)
 (ubb:bZQ a z)
 (pluspbc110:xbm R)
 (pluspbc127:zu8 d)
 (pluspbc129:zu8 o)
 (pluspbc58:qpg d R)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 obtain c0|c0:=c0
 ·exact uDxR a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 h6 y b7 rowX63 b9 b1 N f1 B a8 h9 d6 f2 c0 j a4 a9 a2 G a0 ub3 ubd ueY uk1 ucO ucf ugo plusintD2 plusintz ubb pluspbc129 pluspbc58 bad62
 ·exact uDxU a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 e1 N f1 B a8 h7 h9 d6 f2 c0 j e4 a4 a9 U a2 G a0 ubd ueY uk1 ucO ucf uiT ugo uch plusintD2 plusintz ubb pluspbc110 pluspbc127 pluspbc129 pluspbc58 bad62
set_option maxHeartbeats 14000000 in
private theorem uDxM {k l a d o z i b yy R H T v g m xr yr uu zz rA:ℤ}
 (u:0<= b)
 (w:0<= H)
 (A:0<= 1-i-H)
 (h8:0<= 1-z)
 (b0:0<= m)
 (b3:wc9 o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (h:wfY a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b9:bZm l i m)
 (b1:wds a i R m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:wdo a o R T g uu)
 (h9:wdC a o yy R g zz)
 (d6:bZ9 xr yr)
 (f2:wlu uu zz yr)
 (j:0<= 1-R-T+v)
 (a4:zu3 k a z i b H v)
 (a9:wq5 R T v rA)
 (a2:0<= a-o+R-rA)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:0<= i-1)
 (ueY:wf3 k i m)
 (uk1:bZS xr)
 (ucO:bZS R)
 (ubb:bZQ a z)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 exact IntSum67.sumFalse
  (jYE k l a d o z i b yy R H T v g m xr yr uu zz rA)
   jFGQ
  (jP 31 (jP 21 (jP 20 (jP 32 (wFY 0xe8efabfc5fe0f3fc3f0e43927049f178bbe48b160360ef9e2ff87e013ff039c0a7) (jP 32 (jD 1069717 0x18027270069e53c30dad8d8d8da6ad8539174a750530f06d00af60de053) (wIp 0x14950af1478a0d8142de1bc1b8372364a41bf1809a6930028effd8c5a009fbc3780a7))) (wGZ 0x1a3fd5fc5fc1ccde0de782e1b87c7e0f72a028041fe7b79bc1cc0a7)) (jP 30 (jP 32 (wBI 0x2a100416783e8303e) (jP 32 (jP 20 (jP 29 (jD 934547 0x2009d78670cc37569d0c9968d11694d4ea99e3cdc03fa34053) (wPf 0x2a4e70163161163864a63da14e4ec6c3c68a7d839b3c3d844dc164807ea60c3c0a7)) (wA 0x82883c)) (jD 918416 0x65700cd314c9b46c8d61a3703437289453c1e980ae6c0af))) (wWx 0xd2be0e3bf1bf86f3b0229a03522e5325a14f3c9d160239bc0af))) (jD 787085 0x26e80ad8dad80ae90d4d5b5ba23c3b607f))
  ⟨⟨⟨⟨⟨u,w⟩,⟨A,h8⟩⟩,⟨⟨b0,b3⟩,⟨x,V⟩⟩⟩,⟨⟨⟨h,Q⟩,⟨f0,h6⟩⟩,⟨⟨y,b9⟩,⟨b1,⟨N,f1⟩⟩⟩⟩⟩,⟨⟨⟨⟨B,a8⟩,⟨h9,d6⟩⟩,⟨⟨f2,j⟩,⟨a4,a9⟩⟩⟩,⟨⟨⟨a2,ub3⟩,⟨ubn,ubd⟩⟩,⟨⟨ueY,uk1⟩,⟨ucO,⟨ubb,bad62⟩⟩⟩⟩⟩⟩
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
 (b3:wc9 o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:wfY a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:wdT R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (b1:wds a i R m)
 (e1:wtX s yy π₀ d o T)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:wdo a o R T g uu)
 (h7:0<= a-o-yy+R-g+zz)
 (h9:wdC a o yy R g zz)
 (d6:bZ9 xr yr)
 (f2:wlu uu zz yr)
 (c0:bZ2 yr uu zz)
 (j:0<= 1-R-T+v)
 (e4:wkh k s a d o z i b)
 (a4:zu3 k a z i b H v)
 (a9:wq5 R T v rA)
 (U:bZH g)
 (a2:0<= a-o+R-rA)
 (G:bZH i)
 (a0:bZH H)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ueY:wf3 k i m)
 (uk1:bZS xr)
 (ucO:bZS R)
 (ucf:bZZ d)
 (uiT:wpo k)
 (ugo:wgX a z)
 (uch:xDR a z)
 (plusintD2:whV d)
 (plusintz:whV z)
 (ubb:bZQ a z)
 (pluspbc110:xbm R)
 (pluspbc127:zu8 d)
 (pluspbc129:zu8 o)
 (pluspbc58:qpg d R)
 (bad62:28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v<0) : False:=by
 obtain ubd|ubd:=ubd
 ·exact uDxV a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 e1 N f1 B a8 h7 h9 d6 f2 c0 j e4 a4 a9 U a2 G a0 ub3 ubd ueY uk1 ucO ucf uiT ugo uch plusintD2 plusintz ubb pluspbc110 pluspbc127 pluspbc129 pluspbc58 bad62
 ·exact uDxM u w A h8 b0 b3 x V h Q f0 h6 y b9 b1 N f1 B a8 h9 d6 f2 j a4 a9 a2 ub3 ubn ubd ueY uk1 ucO ubb bad62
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
 (b3:wc9 o g m)
 (x:0<= k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<= 1+2*d-o)
 (h:wfY a d o i)
 (Q:0<= g)
 (f0:0<= yy)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (y:0<= k+3*i+T)
 (b7:wdT R e π₀)
 (rowX63:bZN a i m π₀ e)
 (b9:bZm l i m)
 (b1:wds a i R m)
 (e1:wtX s yy π₀ d o T)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (a8:wdo a o R T g uu)
 (h7:0<= a-o-yy+R-g+zz)
 (h9:wdC a o yy R g zz)
 (d6:bZ9 xr yr)
 (p:wdS xr yr)
 (f2:wlu uu zz yr)
 (c0:bZ2 yr uu zz)
 (j:0<= 1-R-T+v)
 (e4:wkh k s a d o z i b)
 (a4:zu3 k a z i b H v)
 (L:0<= 1-rA)
 (a9:wq5 R T v rA)
 (U:bZH g)
 (a2:zM1 a o R rA)
 (G:bZH i)
 (a0:bZH H)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (ueY:wf3 k i m)
 (uk1:bZS xr)
 (ucO:bZS R)
 (ucf:bZZ d)
 (uiT:wpo k)
 (ugo:wgX a z)
 (uch:xDR a z)
 (plusintD2:whV d)
 (plusintz:whV z)
 (u01:FAG zz xr)
 (ubb:bZQ a z)
 (pluspbc110:xbm R)
 (pluspbc127:zu8 d)
 (pluspbc129:zu8 o)
 (pluspbc58:qpg d R)
 (pluspbc9:0<= a+2*R+i-2\/0<= a+2*R+i-1\/0<= k+a+3*i-2*T+2*v+2*o-4*d):
 0<=28*k+14*a-70*d+56*o-42*z+142*i-2*b+14*yy+35*H-56*T+56*v:=by
 by_contra! bad62
 obtain a2|a2:=a2
 ·exact uDxQ a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 N f1 B a8 h7 h9 d6 p f2 c0 j e4 a4 L U a2 G a0 ub3 ubn ubd ueY uk1 ucO ucf uiT ugo uch plusintD2 plusintz u01 ubb pluspbc110 pluspbc127 pluspbc129 pluspbc58 pluspbc9 bad62
 ·exact uDxN a6 u I w A b5 h4 h8 b0 b3 x V c7 h Q f0 M h6 y b7 rowX63 b9 b1 e1 N f1 B a8 h7 h9 d6 f2 c0 j e4 a4 a9 U a2 G a0 ub3 ubn ubd ueY uk1 ucO ucf uiT ugo uch plusintD2 plusintz ubb pluspbc110 pluspbc127 pluspbc129 pluspbc58 bad62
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
 ·clear*-r0;omega
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r34;omega
 ·clear*-r35;omega
 ·clear*-hh;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-r15 r18;omega
 ·clear*-r15 r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-r17;omega
 ·clear*-r45;omega
 ·clear*-r0 r13 r15 r18 r44 r5 r6 r7;omega
 ·clear*-r38;omega
 ·clear*-r39;omega
 ·clear*-r18 r23 r44 r6 r7 r9;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r18 r25 r43;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-tx;omega
 ·clear*-tz;omega
 ·clear*-tv;omega
 ·clear*-tw;omega
 ·clear*-ex ey je op we;omega
 ·clear*-previous;omega
 ·clear*-pe;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-eu na;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r11;omega
 ·clear*-r32 r30 r18 na;omega
 ·clear*-r32 r30 r18 na;omega
 ·clear*-r32 r30 r18 na;omega
 ·clear*-r32;omega
 ·clear*-;omega
 ·clear*-r32 r30 r18 na;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-par72;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·have prev:=xI8 r pr;clear*-prev;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionPbTriple72
end
section
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
private def wdv:=tree85 jP (rL8 [jGD5,jGOa,jGOb,jGOc,Vqz,jze,jGABH,jGABI,jGABJ,jGABK,jGae,jGaf,VKA,jGABL,jGag,jGABQ,jGABU,jGABV,jGABW,jGABX,jGABY,jGABZ,jGABa,jGABb,jGABc,jGABd,jGABe,jGABf,jGOe] jGD5).get (rL8 [(wDc),(wDG),(wEZ),(wBk),(wBj),(wGT),(wB4),(wDk),(wCO),(wAe),(wQQ),(wAL),(wE7),(wBY),(wCV),(wAK),(wBU),(wS),(wA1),((fun t=>jD (t%268435456) (t >>> 28))),(wPj),(wS6),(wCC),(wLc),(wQy),(wO7),(wHR),(wSE),(wTY),(wDQ),(wCK),(wC),(wBt),(wAJ),(wCc),(wAY),(wJV),(wIM),(wAM),(wM),(wAn),(wBQ),(wBH),(wFM),(wEa),(wFE),(wB7),(wAS),(wAv),(wCw),(wBN),(wU),(wBa),(wV),(wCh),(wA2),(wT),(wEI),(wBL),(wb8),(wak),(wYB),(wE)] (wDc)).get (wDc) 7 5 6
set_option maxHeartbeats 140000000 in
private theorem uDwe {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE exc rJ sec:ℤ}
 (L:0<= i)
 (V:0<= b)
 (F:0<= -i+e)
 (c2:0<= 1-e)
 (j:0<= H)
 (c3:0<= 1-i-H)
 (b2:0<= a)
 (d9:0<= a-z)
 (a0:0<= z)
 (h3:0<= 1-z)
 (e2:0<= m)
 (a9:wc9 o g m)
 (h:0<= k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<= 1+2*d-o)
 (I:0<= 1-y)
 (a5:0<= g₁)
 (A:wdu a o i y)
 (c8:0<= g)
 (k1:0<= s)
 (a1:0<= zd)
 (G:0<= yy)
 (q:0<= -d+P)
 (x:0<= d+P)
 (r:0<= k+3*i+T)
 (b8:wdg T π₀)
 (a8:bZN a i m π₀ e)
 (t:bZm l i m)
 (c1:wds a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZP a d o R g g₁ i e m)
 (D:wew g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:wdo a o R T g uu)
 (E:0<= a-o-yy+R-g+zz)
 (g2:wdC a o yy R g zz)
 (d8:bZ9 xr yr)
 (b9:weW xr yr)
 (a3:wdS xr yr)
 (f0:wlu uu zz yr)
 (C:bZ2 yr uu zz)
 (M:0<= 1+w)
 (Xh:bZL k l s a d o z i b P)
 (e5:0<= rB)
 (W:0<= 1-rB)
 (U:0<= 1-rC)
 (v:wmF w yr rB zz rC)
 (g0:wli xr rB)
 (c7:wej d)
 (d6:bZH i)
 (d0:bZH g)
 (L5:bZH s)
 (p9:bZH R)
 (j9:zff d o)
 (I8:FcT k z rB)
 (m7:zGi yy g rC)
 (old62:bZ6 k l s d o i P R H w)
 (score62:bZ0 k l s a d z i b P R T w)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ucI:0<= 1+o)
 (plusbsec72:0<= sec-g₁+rJ)
 (ubZ:bZi P d g g₁)
 (uch:zHv R T)
 (plusintA:whV a)
 (plusnsec:0<= sec)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (plusrJ0:0<= rJ/\0<= 1-rJ):
 0<=5*k-6*l-6*s+6*a+13*d-1*o-5*z+24*i-2*b+4*yy+7*P-4*R+11*H+5*w+23*sec:=by
 by_contra! bad62
 exact IntSum67.sumFalse
  (ebi k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE exc rJ sec)
   jFB0
  (jP 58 (jP 57 (jP 51 (wDc 0xe74e40c038202051cdfc17f3) (jP 49 (wdv 0x27361e35422a381d1d395616389c0b792e0183b31be3b86025c64fc3f3d012c07f88648c6ffc8f89405fa4bee6f99070883f01df148bec76ec705ff698ccaf0bf85c2843f9dd260618ec470b46fff686904327f1ef77f078a28302e03be2715caad291bc5bc83893b1f3c0341025a70d38980a4a2a75a8099ec4b6c41448237ff0683e720f05384d7e29c58282001ef1709e81e75e562763cc040e28854148ecc0e84cd13c91f4e0ff507933b8afed204fe1f91dc0e8e9cc74721118f3bbb9b13ec3a602d2e4c940187dc247db685d0a05a297379e79f4ae9f309b0f3031f1207ead191918d589d03191918d589902556c64646294ae11d1c863b6eec4b1b8d502a1f0f3509129686cde79b06c36bd6409fc311b9d1d4fd1e083d744678defad44309e5ad4603c0ef84a2f563a64a910231dbb041f7278001350ca91e02f4745b0f85b1caf98aa27ace04fe1b09e3232323232304479dbdde27b2c30154c8362bc3ec24796652e4a9f14fc751bef25f19b53dc7949b609fc480f8d121638f3bdf6cc4fd944602ea31052912c0c03ef091f9318cd425ba5d2670bcf3f17e54c1c79d252e09fc510bc76df189677ba02284147c3c45d5397b13628cdf7b64154e3528c13f8700f024b) (wdv 0x36271e381d1d3984171c4f029fdc38c01cfdc2ec2988a0064a6bc3f9e908978bb16b0c71bff23f0c4045d1f78f74cd42307f01df1612f6389ddd75600cfd85d3240307486f07e7e44458ba241ce0fba7ec0a821229e3d809ffe03be2523caad8c8c8c52961063b773b13625c585422521987cea081298f88dcdefb8ecf602557f1b49a2c07bc414398eddd0c4d88f161530008721f3286448625648e6f7dc6a7b011aa78d818f87a7f03191919191918a389bbdc5d8cb013e8d8a23b08be144bf12190acdefaaf40652f119c753a04fe201dc6890a31dbb381fc4d9071635200147e1f412955a58def95dd810553c6d3604fe1d9bc63b777f13641c58d480051f87d04a4fe2565637beebb020aa78da6c09fc3b3781ed62d61a106612723c1e700e12081a254e57a15170b031f0bcce23))) (jP 50 (jP 26 (wdv 0x86623e3a3a562018d4ce629b72aaf1da6c1e86fcea1a8221c8a41b0aac262a1bcffc08ff25eae61d8ac069f00c451a1493e4389029fa203f0301a970918999a05000180104c3224103100de792011c5c5987c4e035e242fd7c0423c62b878478e3333df0a1f1fdf06ef1e6706fc0a47f04d7e09c9c1c9837703770166838f85df8941f824236fff9f9e3efa32118672715f8d0062586c7d4f9f8017f1a7fc717f849fc5503c9fc313f3ce831e0ca24347f1fb83ee0c98192248b41ee0d5fc15e0fa9bdfefd193fc6bc192d8a3da00b3b0d0e29f3a3a2c389cf59e48fd82e8e002783280781789982585102183684838a31bdf964764768b1e1cc23da1356e61db98e011798291cc0a82d80f013c0f113c3302c0981604ae703eae89913477c29e2534242bddc758f902db472538894dcc849813808c223bf910c804b487f218c2a4721319bdfee8253c129c08fb43c483644c06bc5f53a71f2b1d1d602dceb714e8e6357c3b8330fa03301a017f1d60d60460d816625e07816e6f3fbbdebe3b47f01dc2d1a0072b0d0b49f1301cb9dcb8a9d1e31aef87dc1941f801d402d80cfe0a3e09706c41b10b382e3128783c82df379ff07bddf1d48fe40d1f17034012761b1b53e602dceb714e8e6357c3b8340f8038015017f1d20d215414e0d614e06c151dbcff0f7af8f11f60770b06801cac342da7e6a8498a7cac7474605bbadca775a294d5f1dc331f40cc0d017f3ac358230d82cc9783c16e6f3f77047f696be769fc0ee2d00d3e01caa382fa7c981cbbb972a77548ae4d77c7dc3287e00ea02d819fc28f84b86c43622ce17192878790b7cde7f83823fa92ddf3a93f9068f97001a7c049d474724fe05bbadca7762284d5f1dc341f00e00a817f3a4348aa14e1ac53836151dbcfe1c11fe25af9e27d83b8b0034f8072a8e0be9f9aa1262b1417a29) (wdv 0x10cc4a07d087474ad9457819cf35ce3e73d215af8b8643a38b82f183b78a219abc02d18abaf3926192608964e864c4fc28d52d266f3fd9c141f81ff90e0e2e5bc62bc68af1c7338abc01a7c06294788b4f91e0267e369e1e67f0d9e142f1f678359c79360c9002d78550f83b18118c19ce0ce7021b89a7c4b17c1e182b566f3ffe6075f4367a341787b185241a00c530d8fe9f1f876ff427f1110e4fe19f1ca423f02d8147f1db836e041825a211c829c157f02782a237bf3f027d027f8a7824e7d175ee9809f9a573a7e7de08b6eb872d18e2ab345062c39e6e31418f5c1461e2e1381b737bfb706780ffeba68fc5392280d3e024ea343327ce8eb1b991022d20e38cc343ac504c30444c3b98e393319070c6194623014c6f7e2a069c8380d4193869e83006bc5b779f1d1d422b65363a0ec361015c38804f0e05304b88a4c3409101287dc69e14f0379a1c4edc1406ffc6c11e021f0e553129a1ac31e21a01af191ceee3ac7a12bc9dc03fc9ce4af122797d900c24802638538477e64e1270127d88be522f07a1bff770113dc95f04af81f7c4f849fe448035e3737d6e0843fa10f043fcb8d07089e01ffcb8dcb29069284647063b09ba1ce426778973e30f8d291a52bd1d29f78f2431bcdefc8ef043e838797023f210ccb9f52380d3c06a90748a4fff004ff1a3fe393fe127f8ab23c9fe189fcf2b060c058c0938c347f8f9e0f3c1c38b225835e0d5fe0cc0311bb7bfdfd193fe39f064971419a00c430d0f09f3a3ac76eec000080afe8744c6000008c7c821f118c940c30e2037de68d46a350ae222001af119af1db630400bfc86c4c610211d0381685113938e4021c62237dec625128d46f15a42035e2333cee3ac7c816da3929c44a6e6424c09c046111dfc886437087f21dc2a4712601319bdfee8253c129c08fb43c483644c06bc6163a71f2b1d1d61ba2780e5f3b97c54fa3c78d77f0fbe0c563ce406c606a605b6067fc76383638b2d83998557f06b01545dbcfecbf7bbf8e571fcb07df0a726802d2c343b27eca855a27cac747586ea781cbeee5f2a7dd2b8b3735dfc7df0c5679c81b1835305b60cff9d8e1b1cb2d8733155fc3581545dbcfd97c11fcae5bbf9cae7f2c3ef8a72034f80b4a8e0f89fb2a1568b1417a37)) (jP 41 (wC 0xc5e852864) (jP 67 (wdv 0x15a21a8e8e8d8e83815f9f084822cdabc5fc2989a50f8f361e126061e0564130b3940c6f7e4d204395e5326d5e32bee4c077c5aebece83815f3e212116dabcbf8a6004fa51f1e24c987961e0ad04c59d40c71f811caf532dabccaf017e4c0778adcfe3b7815fac21027363c630aa9b83cf3598acc0b348504088ddf9ae7f9566c78bfee901df1238efc74751d1c5c8e16b9055793843d06ea63cdc7210b264bd884198aa0e9ad856115ec66046f3f631eb63aa52a83964e63cdc5575eb603be326fc7c3b51902ae4a10a025c6f385e6644001e3b38571d25613a09706551379e521cac7b92a486b8f3e76cac077c58c394e279601dceebacaf2472e4fa14cb7e11cc4bec51bced323b4fd71b7d7595e5e017c8e077895b78e8e5c8e16b9055793843d06ea63cdc7210b264bd884198aa0e1ad956115ec66046f3f633d529541cb2731e6e2abaf5b01df1822ef876a32055c9421404b8de70bccc88003c7670ae384aca7412e0caa26f3ca47dc952435c79f3b65603be2a55d471365b8ee5d32bc48e2e27c85316f811d622f98a379ed3a7d5c36f974caf17ac8e077c47d794e279601dceebac972472e4ca14cb1f44b2c51bfe945bd71b1d7592e46017c8e077889a76c66703a3a2c713817f241d98ef17cc11350a9e558732041c48839460046f3f351b68d3b9de3baf301df12a7e58713dc903b18ef0be30426a0a9e0cc1ac6081c4441c518008e3fcdb234e73bc3b979ba23e7ca9d1d4747371d07c885653134cd670acc229234401a2484091e9d32488d7b1bcf8b8fa63379906c69e09172299acede980ef8b79734741c92ec4d385330c040843817e8b939091688599a371e459ae36cc81939f33b5701df1227f9adc0af9c9365395c4a4bd5b063c97cbc411c1eab72f63a90138bfc4dd2aca731805f9781de25e3e3a386e3a0f910aca62699ace159845246880344908123c3a68911af6379f1739bcc83634f048b914cd676f4c077c58c3b4741c92ec4d385330c040843817e0ba39091688599a371e45bb6640c9cf99dab80ef88a1fc6b702bf3893329c570944bcad818e12f8bc208e0faadc729009c2ff09b92a6538c6b9781df12efe576b833243da40afad08b05e345e304259380363924f1489d04841dc71fde51b22fbc169a2f149c14f89777dab389c0af824ed9f89f14089009a530de011cd045376d3c6ef8342eddc63845ea0b3f02be245bdb0e8e8aed00cc601c0060e37e03b3a985aff41fb395da0198388040c1c6fc6f530b5fe83b5f2acd347c072025ea421905fcd4e63620b5089c272839c6eac229c1daccbd66eff6adc68b38c3526a7314e7053e2b55e65bc300ef324b19cac52864689dd99c99c27d18d21f088e775949c4d8ce76053c41a7b31d1d380b1c4e05fc907673bc1f3044d43789471cc81071220e518011bcf55e8db469dcef1dd7980ef8973f6a7c6b7ec1e1056578a4cf02614e1574e385fc674210603a15180c018206f3e43e97c5b0e55e68131573b8301df1668ed91d1c37c741fc03700055b2b13e33f17038b099524190060252d037f2633253c333b1bcf84e3689ebec85a381bb726566e2edc6603be33cbcb5c7059ec61e105300bbbaa7cf0c6043130a780e489c5e0b5f227b930203bc6438af379fc363d07519a7927bfcc31b53dc077c66938c6b763b89e533a9c2e1510bebb03c92f42f884707d567d794009e2ff047954ca7123dcbc0ef8991fd2e02c713817f241d9cef07cc11350de0cc2a3b041c48839460046f3cefa36d1a773bc775e603be25cfda9b8d41ec090815933082010b3b6fc22614ca6a816f8202231d898ed45a16d0e1fb6ce9062b9794cccdbf14b7dc04077c5f9bb6474737c741fc03700055b2b13e33f17038b099524190060252d037f0633453c333b1bcf84e3dbeafb2168e06edc9959b8bb71980ef8cd2f2d71c167b1878414c02eeea9f3c31810c4c29e0392271782d7c09ee8c080ef190e2bcde7f0d8e03d4669e49eff30c6d4f701df19a4e31add8ee2794cea70b85442faec0f04be0be211c1f559a9e500278bfc11e55329c48f72f03be2647f4b8243da40afad08b05e3c5e10425938032c5abc522741210771bcf8be9e54fbc169a2f149eec80ef89d0f6ace34abd825081ec8ec20301e73acde109851d4d04167c646b891aeef8197f1bcf593f648f18dc11d9966f1387edc101df1862e58e2702bf0420c0ecf1c08c28089802491c0bd0081046dcccc6f3e3aad897f28268ed7e03be25c3ce8eb2d6174890eb60a144b04c6820a0410852270272404820707d9c07fff84996c50ed4077c4783e5ac2e9121d6c1428960981448228210a44e04e4809040e0fad80ffff0932d8a1da80ef88f0765ac2e9121d3c142896098d04504214884084901e081c1f4f01fffe1264f137b501df1150e5d) (wdv 0xd0f94158e8e84c072e772e2a7478c6c2e1f726940e302d80d4035b8ee01b80e181df060c2b6e0ea0bccde7f41ef85c3364d210fb854ad0049d868694f8980e5cee5c54e8f18d91c3ee4cf81c606a016c06e707b857c0df07180e9831e15b706905ce6f3fb8f7c8e1b327c81f70a7da0093b0d8d89f9e072fbb97ca9f74ae2e3cd77f1f7c3159e7206c60d4c16d833fe76386c72cb61ccc557f0d6055176f3f65f043f2b9aeff7e587df14e4069f016951b1e13f08747479370380f7701e90e60817767f9f4dc1a6e9a741e6f9e1fc78ae194b15a6f0c820c97827bcde7eb5c1cde05bfa6e2d37451bf08f3051b8a9d00d3e0356a323da7c53c0f17dde2fa453045f74a4f895bf3510729fcf5207520608867e864188e2215b5f0da02d906f3fc3c135fc19fd5bf89056176bc32b8aa201a7c75f7d80cf8c871f3f39813b9fe07c789c36024714be09fc5306604c49bc98382a114aede7f2f828fb7c2f9157867f159a008230d8c89f3015e30c3d78a74731f70372680330af1a312706b0aae0e82a3b79ffe076b6e16e451c3b85434137be787475f40c0b3b5bbaced6e908a7821cdf6c47ba090a59e3c2bf4d2f2e3fd03cd318f8a50701c8ef961705686a4ad71f1574133d59bdfe47660931d0c19fce15ff17d038313e60697f62a5e5c0d3e0522a304f27e3c0677cecefce1781b3c8b623c760633816bc2c7e06ff1689853583d3e04b706c5f0d63060d9bcffa781d7d9ec6451f028681bfc28ced06ef38a701e2f3bc5e2846843103a391c9c997a061b0b4f8d5ac28d81f1503988373786f1836e4de7f51382803cd93e8a9e053a03c5852f5a00c530c0e69f3a3afbe05a8fdd6a3f486ac1053b6273048adf1e63a69981fefe68e1c5b51874370de0e2aaa7c26260d8ae6f7f92f824e37067f398fc5f7e0a2f3c35af15330069f020d5182193e23c0677cecefce1781b3c8c1a3c480633816bc2c7e06ff0a2d8316c0a26161206838365c2b17c71dcde7fd3c0ebecd06e88ce0569e0dfe1467680314c343da7d4c078b9de2e284508600e8c8e4c99780c342d3c6ad42b4c3e2809741b9b82480b25379fd44c1401cd93d153814eb078a14bcd005a58606d4ff1503c3a3ad7013679d3678a27830acffbe448bf4d0603138329bc1d7c6c1e15430e40b83f3834a3c335b43918de7fc5daa2fe8b73e0dae07570a833401aa6181d93e4780cef9d9df9c2f0367919c4782c0c9702d783d7c0c7e06ff1689854183d3e063706c5f0fd306859bcfe81fd538e8c7fc16740dfe1497683879d301af8c6c3ebe2a7478c8f726500e3068b833c6db0a743e3029786db868087d0de7f5bf577d1b3c16a07b8528d0049d860624f9d1d6b809b3ce9b3c513c18567fdf2245fa6830189c194de0ebe360f0a41b86e38390c2a51e1a0c0e46379ff176a8bfa2dcf82b5f83ab85419a00d530c0ec9f8f019df3b3bf385e06cf23388f058192e05af07af818fc0dfe2d130b520340c1b36158be192e0d0b379fd03faa71d18ff82cef06ff0a4bb41c3ce26035f18d87d7c54e8f191ee4ca01c60d170678db616987c6055836dc3280fa1bcfeb7eaefa36782d783dc29468024ec303127f89f282b1d1d302ddd6e53bad1666af8ee198fa0660680bf9d61ac1186c1664bc1e0b7379fbb821fb4d5fbf03b8b4034f8072a8d8b89f130397772e54eea91719aef8fb8650fc01d405b033f851f0970d886c459c2e3250f0f216f9bcff07043f526bbf7e41a3e5c0069f012751c1bd3e302ddd6e53bb11666af8ee1a0f80700540bf9d21a4550a70d629c1b0a8ede7f0e087f1357ef60ee2c00d3e01caa362ea7ce8e8605bbadca774a2ccfb8370c47d83303405e68c380b10c22fc1e0b5379fab821f94db8b74781dc5b01a7c039546c5b4f9c05bceb78a7a39c7de06f27503640ba05f03d812c48e0e70b003182abc1b42b86f3fbdefbc2de46d07d85a9a008330d0c09f1816eeb729dd48b33ee0dc321f20d80b8179a30dc28c378b706c2fcde7ece087e936e2dd1b077164069f00e551b16d3fc540f0e8e940438d163c38ab47d228e9e42a98371a861f40a03f40e41c1879065379fe1f58f475c160147172d050ef8a033c6431f3c55a3e91474f2154c1b81472d0c3e81407e81c83830f20ca6f3fe7eb1e8eb82c028e2e5a0072b0c8b69f501b8d4476e28b8cea28d32c2a904b9ab433a0881ce82a038218d0c7379fedeb1d1d60860518a5b400e061815d3e7474808468878451633914533055012cd40338128738580709bcff0eb1a3a82c8288a6680180c2c25a7d0198c80f98a2c67228a660aa0258289680670250e70b00e1379ff3d6347505905114cd0030185c4e4fa806f1a8c76f1568fa451d3b055306e356c3e81787e81d03831dc6f3fdbeb1e8eb83b028e2d9a0072b0b8a89fe245))))) (wE 0xc2ac60c24874))
  ⟨⟨⟨⟨⟨⟨L,V⟩,⟨F,c2⟩⟩,⟨⟨j,c3⟩,⟨b2,⟨d9,a0⟩⟩⟩⟩,⟨⟨⟨h3,e2⟩,⟨a9,h⟩⟩,⟨⟨p,e7⟩,⟨I,⟨a5,A⟩⟩⟩⟩⟩,⟨⟨⟨⟨c8,k1⟩,⟨a1,G⟩⟩,⟨⟨q,x⟩,⟨r,⟨b8,a8⟩⟩⟩⟩,⟨⟨⟨t,c1⟩,⟨c,⟨c0,D⟩⟩⟩,⟨⟨b1,a7⟩,⟨c4,⟨n,b3⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨E,g2⟩,⟨d8,b9⟩⟩,⟨⟨a3,f0⟩,⟨C,⟨M,Xh⟩⟩⟩⟩,⟨⟨⟨e5,W⟩,⟨U,v⟩⟩,⟨⟨g0,c7⟩,⟨d6,⟨d0,L5⟩⟩⟩⟩⟩,⟨⟨⟨⟨p9,j9⟩,⟨I8,m7⟩⟩,⟨⟨old62,score62⟩,⟨ubT,⟨ubU,ubW⟩⟩⟩⟩,⟨⟨⟨ucI,plusbsec72⟩,⟨ubZ,⟨uch,plusintA⟩⟩⟩,⟨⟨plusnsec,ub1⟩,⟨ubb,⟨plusrJ0,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uDBp (r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nq k l s a d o i b yy P R H T v)
 (exc:ℤ) (exc0:0<=exc) (exc1:e=1->i=0->H=0->0<a->1<=exc)
 (sec:ℤ) (red72:g₁=0\/zd=0) (s72:g₁-g₁%2<=sec)
 (rootLoc:(R-T)%16=0)
 (common67:zqR d g g₁ P)
 (strong67:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m<=1)
 (pole66:e=1->i=0->a=1->h=0->m<=1):
 0<=5*k-6*l-6*s+6*a+13*d-1*o-5*(a%2)+24*i-2*b+4*yy+7*P-4*R+11*H+5*w+23*sec:=by
 have old62:=zgu r pr
 simp only[grade] at old62
 have score62:=wwi r pr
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
 have rGG:=r.g1
 have rZD:=r.data.denominator
 have nsec:0<=sec:=by clear*-rGG s72;omega
 refine uDwe (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) (exc:=exc) (rJ:=((g₁)%2)) (sec:=sec) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-r34;omega
 ·clear*-r35;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-r15 r18;omega
 ·clear*-r15 r18;omega
 ·clear*-r13;omega
 ·clear*-r28;omega
 ·clear*-r6 r7;omega
 ·clear*-r27;omega
 ·clear*-r31;omega
 ·clear*-r17;omega
 ·clear*-yr0;omega
 ·clear*-r43;omega
 ·clear*-r44;omega
 ·clear*-r38;omega
 ·clear*-r24;omega
 ·clear*-r23 r6 r7 r9;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r18 r25;omega
 ·clear*-r18 r19 r41 r8;omega
 ·clear*-r18 r19 r42;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-tx;omega
 ·clear*-ty;omega
 ·clear*-tz;omega
 ·clear*-tv;omega
 ·clear*-tw;omega
 ·clear*-nb;omega
 ·clear*-nonzero;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-nd;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ex;omega
 ·clear*-;omega
 ·clear*-old62;omega
 ·clear*-score62;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r0 r7 r6 r5 r13;omega
 ·clear*-s72 nsec;omega
 ·clear*-common67;omega
 ·clear*-rootLoc s72 r32 r30 r18 r45 na nb nc nd ne nf ng;omega
 ·clear*-;omega
 ·clear*-s72 nsec;omega
 ·clear*-r40;omega
 ·clear*-;omega
 ·clear*-;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end
section
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
private def wcZ:=tree85 jP (rL8 [jGK,jGARM,jGARN,jGGj,jGQr,jGARO,jGAs,jGARP,VOD,jGfS,jGARQ,jGARR,VPs,jGARS,FwP,jGART,jGARU,jGARV,jGQs,jGAK,jGARW,jap,jHV,jGARZ,jGKM,jGARa,jGfU,jGfV,jGfW,jGfX,jGQt,jGCW,jGfY,jGQu,jGKN,jGA1,jGARb,jGARc,jGEb,jGARd,jGARe,jGfZ,jGARf,jGARg,jGARh,jGARi,jGfa,jGKO,jGARj,jGARk,jGARl,jGARm,FSy,Fyy,FXm,jGARt,jGARu,jGARv,VZ3,jGARw,jGfb,jGKP,jGARx,jGfc,jGEc,jGfd,jGARy,jGfe,jGff,jGARz,jGAR0,jGAR1,jGAR2,jGAR3,jGQv,jGAR4,jGAR5,jGCX,jGfg,jGAR6,jGAR7,Vc1,Fpd,FNq,Ftr,FEw,jGASA,jGASB,jGASC,jGASD,jGASE,jGASF,jGASG,jGASH,jGASI,FwR,jGASK,jGASL,jGASM,jGASN,jGQw,jGASO,jGASP,jGASQ,jGASR,jGQx,FJ0,jGAST,jGASU,jGASV,jGASW,jGASX,jGASY,jGASZ,jGASa,jGfh,jGfi,jGfj,jGASb] jGK).get (rL8 [(wEC),((fun t=>jD (t%268435456) (t >>> 28))),(wKE),(wCY),(wU),(wLi),(wAl),(wAB),(wB3),(wMr),(wRp),(wZQ),(wHo),(wAv),(wBU),(wGE),(wOH),(wT1),(wH5),(wbs),(wAQ),(wIC),(wF1),(wHQ),(wCB),(wEn),(waN),(wSO),(wNK),(wKX),(wNk),(wCX),(wTz),(wMT),(wEw),(wC2),(wQQ),(wS),(wIY),(wVL),(wGH),(wBt),(wJ7),(wYO),(wIy),(wHI),(wAO),(wT0),(wLA),(wDb),(wJ5),(wQ6),(wGU),(wAL),(wBN),(wLC),(wCJ),(wAI),(wAc),(wAm),(wX),(wV),(wCD),(wHU),(wLb),(wDI),(wCv),(wLc),(wAi),(wCq),(wOc),(wNC),(wCV),(wAY),(wFZ),(wR5),(wD6),(wCP),(wBn),(wKi),(wA5),(wHj),(wVr),(wFm),(wKm),(wa7),(wEX),(wDe),(wBd),(wCj),(wMy),(wM6),(wBr),(wL6),(wHJ),(wFu),(wBK),(wVp),(wXC),(wIg),(wNj),(wBI),(wCm),(wBi),(wE7),(wHN),(wAJ),(wEZ),(wAf),(wAV),(wbU),(wAH),(wA4),(wEM),(wAR),(wHR),(wLE),(wCc),(wAD),(wHk),(wUB),(wAp),(wDz),(wH6),(wNr),(wAS),(wBJ),(wMp),(wB0),(wAN),(wCa),(wNi),(wAC),(wCC),(wVu),(wA2),(wJU),(wAM),(wAG),(wQ9),(wT),(wFD),(wL5),(wEi),(wGg),(wF5),(wFM),(wLG),(wGx),(wIL),(wPy),(wHH),(wAr),(wCS),(wBj),(wYP),(wAu),(wZl),(wFd),(wIN),(wCe),(wO7),(wX4),(wFp),(wAE),(wGw),(wBO),(wKU),(wJQ),(wAb),(wA3),(wKS),(wSo),(wB5),(wEO),(wA1),(wJl),(wGN),(wCG),(wK),(wDK),(wGK),(wFa),(wBT),(wSJ),(wXr),(wJG),(wC4),(wNX),(wOB),(wBp),(wD0),(wGv),(wEK),(wTB),(wDG),(wI0),(wIa),(wVV),(wC7),(wDD),(wFk),(wGI),(wNc),(wA),(wKT),(wJy),(wAF),(wGb),(wLo)] (wEC)).get (wEC) 7 7 8
set_option maxHeartbeats 140000000 in
private theorem uDwj {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC Pay rem67:ℤ}
 (M:0<= i)
 (j4:0<= b)
 (U:0<= -i+e)
 (d0:0<= 1-e)
 (a4:0<= H)
 (a0:0<= a)
 (j:0<= a-z)
 (d1:0<= z)
 (N:0<= 1-z)
 (d4:0<= m)
 (a9:wc9 o g m)
 (Q:0<= k+2*i-m)
 (w:0<= -2*d+o)
 (e2:0<= 1+2*d-o)
 (f3:0<= y)
 (b9:0<= 1-y)
 (b0:0<= g₁)
 (b1:wdu a o i y)
 (b3:0<= g)
 (a1:0<= zd)
 (n:0<= yy)
 (x:0<= -d+P)
 (rowX63:0<= d+P)
 (c5:wkf i R g P a o m y)
 (p:0<= k+3*i+T)
 (s3:wdT R e π₀)
 (L:wdg T π₀)
 (d6:bZN a i m π₀ e)
 (a3:bZm l i m)
 (b8:wds a i R m)
 (c1:wpG b a k i m)
 (c:bZG s R zd T g₁)
 (b4:bZP a d o R g g₁ i e m)
 (A:wew g a d i e m g₁)
 (c7:bZq k a R H xr)
 (b7:bZj k a R H xr)
 (b2:bZl l a o R g yr)
 (B:bZh l a o R g yr)
 (J:wdo a o R T g uu)
 (a8:wdU a o R T g uu)
 (c8:0<= a-o-yy+R-g+zz)
 (r:wdC a o yy R g zz)
 (c4:weW xr yr)
 (a2:we3 uu zz yr)
 (C:bZ2 yr uu zz)
 (q:0<= 1+yy+v-g)
 (K:we1 yy v g zz)
 (c0:weT yy v g xr yr zz)
 (F:bZL k l s a d o z i b P)
 (e1:wej d)
 (c2:bZH d)
 (g5:zAx k o i T)
 (l6:jZE k z uu)
 (ubc:bZC a e i m k z)
 (ubT:0<= 1-i)
 (ubU:0<= 1-b)
 (ubW:bZs b i)
 (ub5:wf3 k i m)
 (ufx:qx5 k i m)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucm:bZS R)
 (ucf:bZZ g)
 (ucI:0<= 1+o)
 (uei:wpo k)
 (ubZ:bZi P d g g₁)
 (pluseq67b22:zu0 P d)
 (ub1:bZO b a k R)
 (ubb:bZQ a z)
 (plusrcap:0<= Pay-R+T+rem67)
 (plusrhi:0<= 4-rem67)
 (plusrootb156:qEr R T rem67)
 (plusrpair:zHu rem67)
 (plusrr4:0<= Pay-(0)\/0<= (-4)-R+T)
 (plusrr8:qFe Pay R T)
 (plususer64nr:0<= 17*k-3*l-19*s+4*a+7*d+1*o-4*z+60*i-8*b+8*yy+1*P-1*R+4*v)
 (plususer65nr:0<= 74*k-8*l-92*s+24*a+38*d+6*o-24*z+265*i-56*b+50*yy-3*R+25*v)
 (plususer66nr:0<= 161*k-26*l-188*s+42*a+86*d-42*z+568*i-68*b+68*yy+18*P-6*R+34*v)
 (plususer69NrFourthRoot:0<= 7*k-1*l-8*s+2*a+4*d+2*o-2*z+30*i-9*b+6*yy+2*P-1*R+7*H+2*T+3*v+1*Pay)
 (plususer70NrFourthRoot:0<= 9*k-1*l-10*s+2*a+3*d+5*o-2*z+36*i+3*b+10*yy+2*P-4*R+12*H+4*T+5*v+2*Pay)
 (plususer70NrRoot:0<= 3*k-1*l-4*s+1*a+2*d+1*o-1*z+18*i-7*b+2*yy+2*P-1*R+5*H+1*v)
 (plususer71NrFourthRoot:0<= 3*k-5*s+3*a+2*d+2*o-3*z+12*i-2*b+6*yy+3*P-1*R+2*H+2*T+3*v+1*Pay):
 0<=16*k-2*l-17*s+6*a+10*d+1*o-6*z+60*i-9*b+6*yy+7*P-1*R+16*H+6*T+3*v+3*Pay:=by
 by_contra! bad62
 exact IntSum67.sumFalse
  (ebf k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC Pay rem67)
   jFFb
  (jP 73 (jP 71 (jP 32 (wcZ 0x6266367a24b9134b8f8f975f0a3f0ca78adcefaaa748798538871327808aae317613290486de3afbf8671021d1536df230f85b9ded415194eea43f9f01fcfc738831155dc082d65c7b01e11009f1f21a3e60a7e048c82848268304f1c61c12cdb7f0736ab83c118d0d3b86e07c1a01727a24b8173c3c1f1f43434343430e733007ece0a789591181437a03e68e6c6e3b8b3b47c24722bc0bf304776037c3e02e31228a4430c41108047a19787886868686861c9f1f0a6a00fe6c14f2276512bb225edacb8dc7b19b6d7a4b83cc0bff06b6e67605f87e05c6a01188b4f8f85225008843a190a971f1f3494114c05fb8006b197cbf5185568507d25007ace07b10976824cf04a9ea394558d7306dbe3f050af97da93bfc1032c090fb1d0a07eb2b81062cb0ec03c22013e3e11f6086d022f0086e8a976fa9162ae503f3083af62f2882363b1c094c708a36df197a852eded35a59d595013f480d59637280cced37020c5951c80783402093e3e631458a92ee8e06314ca4f844570a6d90c6c2636141f143002044761c7f375f2570a4bd74de043e043f03ff15c038140255) (wcZ 0x6266367a24b9134f8fbc378eefa8d2604004a61c805361dc71f09141702c36dff82ef69e4b04a0043c606c4307e5c1106805c9e892e05cf0f07c7d0d0d0d0d0c39c331d9c14fc429088c02258621f868e1f1b8fb82ce34749682dee40238e5b0f41b8c48a5110c310442011e865e1e21a1a1a1a18727c7dc3e3b3c147f00c9e3f047e34784466e3e1f0b3c68f35088153b84408f393ee1f02f1a804622d3e3e2889402210e8642a7c7c7c37c749ea3a410568798053a7c08ef1c7e121c178158db7ff05276a42585284087c76b6240272e0883402093e3e22560823e18406298f8ee209c6111522b2843049c2692192cf106cf106d7b0c0e20b141061a3f0aeb6371fce0c131f1eac4f3c0bad00badf03ff022e5951ec07814024d)) (jP 51 (jP 42 (jP 27 jap (jP 33 jHV (jP 44 (wcZ 0x1a240f8fa0a520159c0bbf01af47f9bf30f81fc4de40312f0529cefc4ee26701790bfcedfc2c06e3d07c2fd086ef8df63e1df410f8c3f9af0dbc05fc631fec7942f2895f012bfbc7807ffae167c5c59c940f5ea7ac929868b0ce5f06f86e3c73fc99137711e8c69fd700e2f894c24a7cc94195df02fe378f76a6a6a39c42f409c027017fe399760cf8a829abacf8e2a6869a16e969a28a3cdd788bee5f78138e8b79197635432ec2283c19762d8781ff1a477bb3b31170c093ecc207131d42cf3b13098a2f35b85087e6d7c7e16d3f911d08230b410ea042287351b00bf89c39cc78a178a257c0257fbeb82cf85c58e4a02e61df29834583397c0df05998dafc73fb97278b8f10e178722797d700717a2530494f8c940caefdc721bf57c110e130562562aac46101180e9b9f9c1e03487441a7486809117309037e01c29302280f2e3d6bc0bc05fd798380f88d9ed0555cd78893c477c87fcef8cb7c07a4bf8dafcf742f908fa18fb070b7414f890f9da19b017f1906bb19416587821e03bef5099c4673c442e176219890cc8cde6411befc0cd644cb36de1b6f65c9c633d0115b0cf4223c494e711195dc0bf8d833d2014047eb99904a260e6faae28c31850266e77d9f066d7c705a731d69f24a4a95188cc87141d230b99be06fc5818e7d46a03a313b3b2250ad4d4d58d812ff136419f120a38a9238969b8fe0e0e52751d0e435141a4e0e92514703fe208bf409f4f275705d71c11da6be6398581789490c0881638af86f848908b8830c4f132a6dfda7c14f66a62c36c5869a6e019799001bf1745ba3af5c1ae02ffae62304789f489c2322eb888dc48dc4d486be79de294232426d7e7be0fbda7ec543ec8c3f6807011284c799900df8d22bc71b812fdb84b8bb18cedc95c55c5487e71e6e66dbfc1e0f2a7818e11bc16f52e11e07fc4714eececc4713c3c20164d831ec065154104834620b7081b8fb0381c5e013590b89ca2615e08622bb1044f986c0b02afb82e249dc151d8a7129c5676f83e067c059373f701c0728bf81153e9b0cd03b8a3e05393806fc5412e6d3489e30a564400d00024053e34a98bd94016145889162761f05fcae4a01045ec422d088b42ccb2175ace491604979371fdab413c4f000a98b1a0c3ee2e9b7361f00df90623c580b64a77dc1b85710e118159d42390609c183c1c089736dfb80f01e28bec580b205f408e147c666c5110e65009f1f4131170bca803da069a8c42262269c0f7c5941165122c8f5b20b8ddec214ba0a3566462588ab43564180c1ca6ebc89a762125f4500914349d22ca18b2a08c4b149ffceb64385280bf8116a4d12403ca178224582347820b98daff9a4b59f4f3828d1848d1881bf843e602b973c5aab02a1b0289c7035cc375fd7fd353cc0837c1a79c68d1c88acc14567c63e6067717dc08b96648a01fc6e8f73807fb81cee260a1c4c8471238a7d85e28f01c9baff311f0c52f4f511c51e6c037e2487fe374780ef958b89c9c210cfd199204c2a1cf0f1179b7ff327e50291e82318f3101bf1103ba8c017122d147014f0da4960259fd84a7b158f2ba71de877a10287d82c185161c77377f47013f1283a864bb2e9c0ff8bc1bc027c7cad28c45312f34184f1c339b9f9ea0161f96040abe118673c3cc0329c0734dc0a7b80e160e863f117c2be83b0eb84acdbfcdeb003185c5900cd160af83dc487b1342f986c0594700ef5c0b84d1d00aae117c83b84770a0e613c0f01bf0686e7ef502147e4983b20470a3e029c486c550ae96f02bf82a3d2e4e072772063c09f99ebc109e27e93ad507915c67ac04a0e027e6cbf224739f6d7811009b8ffa7015f371386587f4d05aae36abe6b54037e3e84f2e9300f08358df0667c604614624c2646129c4e3852b0a56184198431c3939bafcea22023a823d4e381ff8a611c0259) (wcZ 0xf8f959d9d98900b9c0ebb82ed47cdc86f0b85ea5068e69f2689a52f9bfc0c38fecf23fa11c76e86f0ba7201821e6a1b405fc5222e3aee0b80bfdc86f0b85ea5068e69f2689a52f9bfc0c23f9c4f67923d08e3b743785d3900c10f350da02fe2a91715de3400840b2029e6ad72829c0ed862b0d10250e4790be95cd414f76610cb242f28b375f8cd6a57cdff501a92ba2829c0ed860129435b4047902cc3cc8f233c8b817f2184790a031fa72320c8a253e8a6309418c99f66ebcbd55e0ba8c8321a590cc0ff87a55cf0f20128c06d29eb129cc543b0d88c44c4575a00e053111b8f1017fc74b54051c134a806fc4629e611601651e01ee5e12e39e1080a6e1bc1bc22dc25b855734602e029e0786e7e3af6f92f2a3051f014e211b150a3a00f09e9bc17b5f4be4fc0f84f56c166e427c05f914f129e447cc4f995f014271ff0fb9976fc0fa4bf836033e7b00df8ba4ff83b00573e25c572e8438fffbaedc1d2c1c8006fc2826ee099826a4a9e7c678137fe13c579c80c4ede87d0e66fc0c829f124cdc7be727d4c9729dff017f11851f32006fc4d25eeced0480e8c48990301af47959360584ea485fcd3c93453460dae0381fc28373eb05c172ecc847da3c0b4f830e6901bf14093c650dd5ac44e44028c70588989314edc28c20dd7b3200ffae8d5428cc00df87a47d89c1d7705da8f9b90de170bd4a0adcd3e4d0b4c5f37f8d0703cdebf011c552c974f82e9c8220879a806fc5122e75dc17017fb90de170bd4a0adcd3e4d0b4c5f37f8d02a937de6f5f808e28f64ba7c174e411043cd4037e2a1171ad605b48f2b20c47114821182673788b2259159b5c0702bc2e383fb34515b418568f050e6601bf13c8bb1ee105f658431c4a799cb29632c631f1ae6ebc7ba7d4ed8218699611c0ff87a43d225c2f18f9dbc0ded8f49792bc05e13f5480609cf7c469e247e453e7be343f02dd29f1c4fb9f73e767f017a4ffc517ce4068602fe328afed8438c605e047f7460a1b08a98823cea20147e73ba3173f879fc5ed635c319b8b8799083fc6dbd64db190ee58bec30e0a1b008fa0a21c6b2c6a203b3b017f1f883b826609a92a79489940239)))) (jP 27 jap (jP 33 jHV (jP 65 (wcZ 0x1a0f8f9e8f1bcf1044077cfe2f52030ba33bbdc23e1a152cdb7b4e9f3d1c7c1547d04718f9a006fc473cf00e9205c62e04debe117511be269ee41ae1e51b8f2f03558355abb832048d650e6a5e020417a0d43ae3237037e2a1df1400c01b4604ebf081698003dc63899fd3698e92b76e219d80b4a5751d3ff12e31175b378261103a3cc6e3e7133cc9b63cd69345da620364d46c8782b21fc633b1b024f59722807a04a2b17383535351c37030fa806198c462101413d347858cdbff1c1e74484cc47f48023cf2b87875c5c32e04dfee4bc0058258c9a26105382d782a0dc7f780bc7ee4426250c0ec00a91a01af1966c4c39e7d46c22e5a9a9a8d01a0107a6a6404fd91952056aa70cae589df36ff93c069b5f3064dd2c4fa92d9acd04440504a7737605fc5638e2860a18107e4d0adf90f1f38d43bc2a10a6c84f08c9e31b7926c6dfc50f63afc0e2f6619091f0d3a0f1fac00180f3c68c4c02fe339bf3ea361172b59318bc20b01bf129f39c339e64a42d8f39cace1b386fa14f0ba23fdf156868636df8b3b39b298f673c87c06603b781ff180dbab2c4abd6134cd101c4000d8c08fd8a37c18a37e69e710c51be555261aa9309343f8b6b9804bf83d1be38ad731300500d4c8db7901c3c1b035b11ed0f3146fc850c80743c04439e07fc09c12609501e5d08acc971ae7bc1780efca15d4305d39dc27199362885af118260df78ed4410fb4a02ae4d706bcc61b602fe281af7c9429d030e411d5d871602a97bd6e8daf8a0be76da80bf8047b51ac0ff0dcd3a754aa7e33a7001180e78659e5b784b6f94ce224df396de51fa181d1a2f0917b9f4cf333b1b6fc1735f282b74d058e96df5ff607fdee0de02fe3719f62982e18a28804537bf5c079a2801433d419708ccbca0ae01711f9ebc15e029e368674eb2c9c624e3154d96b0f0c271f373e6df814b8199499ea6629d7810f1938193c0ff8ba63f2f405018980010071010250c401b8fc7805786910623065c02056603701f28acf8ad846454a9542794e20e0c145d841af01bf3f8cf47e1c28fc3cfd64417eee747e1c893e58927cb19ccc3f5908db0b9d0657375e4319dc7dcbb22621ea3f0f478c5c1e317b9453f02fe049c92e4600f564e9e47850c78815380127811fb254f064a9fc47f3cd92a7955850d5850c2532061109395b1c84be6e7cb5afc020f053ae2a9f073254fab72e02dcbee9977c0bf8127a4b10a03e4063145a91c0ae794c904db62105b5ea12f9453e1303818fe0ca373f12b8126e049b949b60585ac4da0b88843c243f1a16c6130e64f0838c208b0829cd263014f0bda126de6e804edcaa4ba171f0e4662b96f04808dd7c98cc936e134910f3d126d01850047d2021480f03fe3817f87082c073748c84974a5690acc929e1a10684141b0a568cfc14b0261c66de6dbe42e749761258319394f03ff160bb8055a40f8fb1e50bc053f8f0691fe253e2cfa8940c48fa1d8e907bc4f1b8b1ff06f86e7c4af8303f0607ea577f1599831a7d20e1be1e2530929f325006fc712de227062c89b017e570d7340239c1eb8369791917946f927849e38dc026120f4a4c3b239bae44f8579c2bcf7d1015e70780bf46f81fe3516700dcf802ec61ea72223f0b4855a950714f21c53b3a02e39831cc1077083981b302b341eee0dc43c884c6e3c888ec53dbdb4139c53c15f8d657cba51) (jP 31 jGK (jP 31 (wEC 0x51026840d6263327486f4908646f709c784e3c39c1e815f0788319e0d2373f14738d3b4b663a416f703ff) (jP 43 (wcZ 0x409070586a6a6a74380d7a3e6e43785c2f51c35f34f9382e094e003fc0a373f7017c0bea6f6885c22fc7c1749ec61e6701bf1508b975c70476b5f31c8a78470af392265e6ef94f0cf09108b35fe384703d4f6d6148c91f8be08e9e60440cbc0ff8b07df80e033e6fef89ea22afc4f0bc27240cdbe0ad373ef01c072fd123269884df56c0502fcc8a06fc4d44ebd46b535353a1809781d1e6c86e16175186bcd3c982c1243f810dcfd80bc0bd4dda02e22f8f01bc9e8c39980df89c87eeb8e08ed6be63914f08e15e7244cbcddf29e19e1221166bfc708e07a9edac291923f17c0a7cf3022065e07fc583ee701c067cdfdf13d4455f89e1784e4819b7c15a6e7de0380e5fa2464d3109be0fa7602817e645037e282175ea3561d1d9d98913818147f2700aec2cefc8dc9b967d60e0de306e7b8787afb389bebf9e015c9cafb601be2320f428e049eb93702e13d4985fe69f2382704525c1002ff3f86dbd705e0bcbb969022147dbe05d3e861e6980df8aa7fcbbaee0b80bfdc86f0b85ea5056e69f22089025270320bfc0c22c9c5f238a3efe0ba7201821e6a1b405fc5222ec7e50bf023f717f0577f167f382e0870c25fbe6e2fe53b419da0bd7900b824d4238ffe675c36de4affc523e3c7ebcff02bbfcac480788094fe63863577f02fe3f84f7476766244e06051fc9c02bb0b3bf23726e59f5838378c1b9ee1e1ebece26fafe787804f272bed806f89081d0a38127ae4dc0b84f52617f9a7c8e09c114970400bfcfe1b6f5c1782f2ee5a408851f6f8374fa1879a6037e2a9ff2e75dc17017fb90de170bd4a0adcd3e4411204a4e06417f81845938be47147dfc06f9c8060879a86d017f14c8bb1f942fc08fdc5fc15dfc59fce0b821c3097ef9b8bf94ed067682f5e402e093508e3ff99d70db792bff148f8f1faf3fc0e2ff2b1201e20253f98e18d5dfc0bf8fe13da9a9a982f85faaf80bf9f21f01f66a0931bf1530d309725fe36c2bf832229f9b8fbe6bebadc579cfa53813823f3d4037e2c9f75ea3663880bf9954422930e187900083f19e4caba35d378a013f8e0cdd794dd7baa37c3d5ec2f607fc4d3de35) (jP 52 (wcZ 0x1a9a9aa418a7d7200a00e131787f285fab095ca55dcefb144389443959b027402522fd7f8cc71b9f2f0f65a07b498f0fbe01f6f71f7f0ce683fff14bef03fe39a37b6220c6b0c2539bf70408ee0771b07117af51a09) (jP 32 (wcZ 0xb0f8fe04bf1b84163f3bc95b9c6e4ef8bbe370bc4b092631f9baf1fdd3fca00c168dc1b7a97c23f03fe28a6f8074627030d8137c7d4411142050547470d1b8ff1c9c06e54d0d18f8446f401f811c623b10133c827c82f827f54e237e8790d4bb48ea15c6bf88f21a846dbc8f829f053eae7d9e58ebf32a658fd8dfcf0f0dbe63c80df8bc97c55f8964c42e600a7007fecb01de43474297633a265eda43232193095b42f7de0dc6dffb2d8c57f8a90ae3900b88d57d4a5e015cf85e32de03fc0834e5c7a01e75947c2e8427869e3cf813ef4f809e3910957cce60b6850a00f849fc767c69e36bf57e760e381f19f2d6782cf9c0971512bb116359ee0b80f7c40b51906f8299b5c4c1c0dafc0dcce68336ca88030a2d2eb35835ccc3d80bf89893ce373f83c07bfc0e7a5b0c5862ef1a20fc51e6e7d9f04f0b0adccc31c74f5a5c11e07fc4648ead84642eb1acf705c077fe10a08385cf42b332f9b5cd636bf15b559062dbe023c9ac1aeee017f114f3aa54a5cc950a5c66800700017641b2d6e30ea08f24a8b206b0a1c450edf01a60c064dcfdc20b4e057c8f2032593cf80fbc0ff8b463ce3ee2f86e3b1e764936a1a1a1631b28f375e3ee9e07365ae3f72e11e07fc3c47e1f) (jP 44 (wcZ 0x100e8eccd704cb535354813897028fdc1bb341d6a53322a815f8a45371e23c0a7814f539ea3bc0aa8b5f2632261b70ee83862dbc0ff8acb3c471e104d0752c00621ca02f42f94826849c139a9541a550c1ac6bde5846a8e05ed1b8f9405cca2bf073a147923999e7c11e003a03c0ffc08316547501e813e9e650b9f211f1be7fc1f80f7fe07cef8800b2ec384716e33fce3f12444d136becfba7e7f8ca7dfd71823f30006fc5135ed4d4d46367e0e03dfc0ce56acd1aa14713a6dff3bbb0a2e3da8963ab80823b9502fe1f2c776766241680e1b5fae75cc980d2013c3fd418b700a158d0a007940515f07da172c8494055048c122890c8a20b107892580cf9b9f49d8b1af010a38d16a08111d330913500bf80b2a4c8be03e2463062849c707fbc776345e0b635b455803042218e5c049d6343401ee099148101efc0ab42308e9b6709b5f57895002692f1aa0ae78c017f0d15f9f51ac9f8df9ff83f80ff974130960b9bc89f8b8f98ff9a3f88a688e69b5f2ffb5ea2b70eff75e98e047f32c39e02fe2c2b7847b694764a5c9302e49814fcde43071c88dbec2379023e80205731ca007db7e2211b02a0b9b6ff9d3a2b24e42de7f3a5d010d012d91b7f508c0423781ff1e957b261172b562767688889adc13aac14bec004646cf7c0cf7d71c4c62e6403c8ca81601849ec63899f9d3f81cf41b8fda962a159e25bf1cadf6927abf90b99052ad20d56302d6203c23e38161b022e59923007b535351878f819d9f81999e71c244dbff140939514f8c9930720c8202381ff870a9ca616b4c5822c05fe3ca1613b55386a39c788e82746b8e791c2d86e3dbcb2e25cf6abcdf4a1608346e01a81f1ce9c06fc6053e7d468f23830c7082a60049c5193bc0327782afd80814361de515f8f212f076e826b68dafc50bf2cb1424d3fcbec324fda7792fc6060c805b978ec04d8116aca8f603c78382e2f0803eaeddc9d538a0b30593e556f01b1cf8f54e10ccc1199847030d1afe3a98f834b4371f2d17a12a5e54b27bc166067cc849ff819e6057a3c75bc6c08356648701e89313951299006b6c8f0c8f027e0184c582a16f8c104c118c7ade51b910d1b7f522011d409ed20804f207b01fcad0418f81f5bb62c01be372976ec323c108c5a0c0a0ceecc51c521c0272c155dcc882851050bde662bac37cf80ba9371f87c84d6dffadbcf410ac9e372db18d47b535353b3b311c4f0f04399fb780850e6190359e8094031a821b04373f40c0c5c0254000f94485701a21b0c53fb04da6976210a6428a385f5585b9b0593baf51a4f) (wcZ 0x40353535385d71c11dad7cc7229e11c2bce489979bbe53c33c24422cd7f8e11c0f53c359ed3247e14f08e9e60440cbc0ff8b07ddc093ee43785c2f3a097734f97c3f094a113fcea36df739bc06747918c5a63785d26f01021e07fc4e44ee8eccd40b810153036b7dc4d58bc50302499880ee0b9c1fe681eca98ea6040bcf00df876b7c75ae05c05fd726e05c27a910fe34f940180229380a417f9a44df7ee68c28f26d1b8174b204410f34406fc553fe7d46bb3b311c4f0f33edec49c12571345a31683b375e9f00c43f4d491b87c9206fc325ae613018147f89ce6220b38b87c47e27e2eed607037860dcfb9dc03ffbd3d5e15f0372201bf11c3b9b4d21b))))))))))) (jP 32 (jP 61 (wcZ 0x3e3e36567226c8322a383b3b411ac35204094383cccc2d862a7a8b843331c7a9baff801920648a9368ae13d005b18ccc09ce981b037f81ff8ac5dda0b86ae33fc223949078120fd0bcc6da0913e1e013a2f23c3dd5f0dcff13c0703fc32928f231026244c171029ff023e54fc153f99e03f0c05fc6f2df0108d4d4d4a400d5e41e5b2c048ac05c4aa54b7ad589f1417d6a5e25f4dfff900c2a1552fa250ea5435252984a703fe2ab976032b81cd378d200232f80bd8dbc092703fc98b13184902e92f02f8c647d70f533b948bc37ac0015532cf425c2eb957202d9f89171f1722b17022ba6e7e4a380d9f01b3e567c8589c4b938084b4f5e4a2ce08b3c77206853dc6d71f4052ac0b5188631797a83054e707e66090244a089470010e7ea390399c96e1eb87380767e051946429bbae1506206f9bafbc04f02796603a91235017a2ae0af03ff105bf8cf9a14f12365b5242258b66ebe05c1751f1319b10e64b05c0ff868ddc518c05be292950c4ec6524302af6387375ed0501448035652240e860c733611607fc446de99767668746a035020f17444842d52c17a251e021f79c6586e3dac0cf419ecb0d1bf04b71e91a2058bb8ba52b84af39601bf169b3c1358d48204049e6662d8c4f3a5c216b9c7a9ee0db7f80324192549b83818b0085dcb5c122e606c1bfc0ff8a8d7cb9c308f803aab82b80a7a01472b6e50d7119c75a1a7ef9801bdfae65b4a49079db70a696d436b71802fe273572025606a24362cb3e7b9c1f96045c0814340074c092982739770cc0f8d7a3c0564a5b19142d9baf41835a234cb14d990864b05c0ff864d3c93d15112c5cb011c0e8df3e36de81415749228ce88333284207fc3568e5ce16a6a6a84303570701ffa803cf84c217789714e6f7fa5b9171282f2bc2fbf017f0e19f8a05020fc436489e077d00a0538df408e6dfec04d026a40d1da37d8b336407322d02dbb940bf89891d602ca780f750e238ef0748d7c2f069e3c79b6f9cd80894e29b8ae321c0674a3c11f1e832fdc4b66e2f9b9fe0d3862f93608b2f18f281f01ef31e5fc6143ea57c17dfccc798d5932f8f1ff34de36df2bc0a2f828bf363c283c970f12bef3f8c0c23cf8703c3e6af86aef817f1c5938860e001a4734b4305d2b644a1462ae3e7226ebf2c86500e5a807e47c1540ff87ec7dbb048a74010814bbe02da0af215f449021c800010140caf3f14ddf976c2c9a8c315175cafa2c40af03fe283179500193c09869f4002ea82bc1239091b015943c01be888080041110f101d192b186e7c69d852dc1c54175c91e82dc05cce01bf016249e1b407b40a3e01a3003884d54077c674f48e043c7202446df64944c291ccade101215368f5239a408db7d3280a79aa02f24f48ea5e6e179bc0ff8d8c3dc89ac838c0108027eb240268069d68b006a3806a0f31bc4dd7acb0106002041db45c003fe21b072e906ea88341bc4a813360f90040259be45804084b9e2200e6e3cda0d75240d67e9b0e4c3140bf8050a5009e03d1a04bf184741e3100040c18479c660db7eb06aae08d1d2211ba605fc3857f20d9727086868686861ce1b238147c822a001138d826e71f1a3840dcff888e93b04cdd808e317d874bfc62d51adc013b8605f1e35e051f0eb8202607df60de5c04a384faf25fac085401cd1f377f8d789e0724baa06318445da4faf03ebe18099b01ed5951c4078847ea0102309a72d7e0abc8583c380ae38a03d093021ba1b8e725c67f2dc7c38dcf96bfa54f66893c0de9a1e7012f1ba0f063224e06fc6b5ee5c49e18bf04178d8bd412eac5f0ef58848406e3c296c2dba002207a387fbf9bbfe2f292b876a4538e908b01dbf1c5f0cdf2e312ef18e285c6257b51e30cd5d287c100c62189c407049e2069024771e3fcddfc95eab987de612a021fc7a50cad7716173b44025d) (jP 31 jGK (jP 31 VZ3 (jP 27 (wcZ 0x31483241559e1e0f0f360c6c9a27bc4bcc24145466d80d129733e016a1a0185cdd7ca706e06e56ee52e0a9c48aec4904f017e91043609f31000605a262086106002417e16c128c0412bf8ad0700607375fd408c08ca87e01970f8cbfd8a851c7093820f32984c46014188f86c0646f2f0b19148b049c73421cdbf978783d59a043cd6de66206fc4f73ef9727abc5da13) (wcZ 0xace520e078794178786831657a7b8973080e81a984da03094b4a0c30b0e86e3e5306c0d95b09eb9a582e169b11a0bcf4333913096c119683a074e16381e26dc44f32fc35f0e86e3e4706c0d9b2b06bf1b71e9b10a07cd55208c6604dfc13625a22704031ce86dbdce9cdc6e583f016ccb08e07fc3680e5dc04d84db756a4231626196a8bc491b01b40821c79d1b6f8bbe724cc67ab8d8028587462c073da4d9f0367e07fe2e3ff806470942580bc0a69b305980ef96850c4b4cdb2081cc247c634279b9f351c9c748d66934f51fbb1682d53c602cb81ff160c7cc6535ac0b017f5952138989572d816399ee3e73af36bef4ece8e8402bb24194dc10e07fc447ee80ca00e8a02a0e208d66a2160a21603beabc441ccc239113a32c499a7dcdd75a477b0d6550f8f7f373fa37c047fa90908f02baaf101c894c77b011def03fe049e92c4200f2580bc0a69ab05580ef96850c4b4cdb2103934fa718e13cd79cdb783a0f0f0d6425bd8b416a9e302cb81ff158efc1213e2c6851020f5cc8b0c42484b533c6502005dda0cd566ebe938c2fc0f8c52de65d862a59852c0ff896fbe51918f0407be03264940ce67389b9f2c82b02bab59c2207fc2d7cef0f0d847018f30ee25d44b91570bc32a04216743ef24fc4ff81c373e29e92f8cff20cabec3a3a957a4c1b81bb988037e2e3dfb030d08414bc05edaa010fb702db1a14fcac48634b66ebf30e94a56e1dc58455074d5b7623c81ff13debb8064f022fbcb788df07c2ba1a0c5f4590b710c29f8fe371f79cdf02ec57f1484d1f4b4c6fd1ae0f821f36806fc5679f3164583004bfc182003fd038c0cccce0ecdb78d4051c372f06518401ff0d1e3b535351db08e3182f2d2b052b01df21a12a623b493ee64543e11c8261902a060b78cc31b8f0ce7166badc24d16c4340ed502a8130c0565c0ff8d8efe5b296dc21709442292b3c0cf68af6043f6a0da89b47b40603b2599d165f72d1cf86b021d4dcf9017026cd168e54afaed43b552cbe76801bf1b077bc3c4804001582f62f84f9845919b3860e80dbe6ebf395d835688ef2a4a0edcff92180d581ff890ede4b20e019888890c75a9a9aa622c0a7db13699fe88754051f8be371f181b03624047396e17c5001af23848a37dd0708b6e07fc4e25f198ac46a6132c40b9ffb01df8c444984844ace1ccc03ab33b1cd5e2038dcfff669646638007139a5448f1881094e76070c07fc5f75f0d84c83e618c0dd066a20c8e5dbc0e7ff20fe5ca99c4eb884100fe4645ddff908e071c5566258dbf976fa332f2ce1ff957f2042be07fc6474e4f))))) (jP 33 (jP 49 Vc1 (wcZ 0x120ac7c7cb12397f80d004c20000d100a00f36723c3ca0b42880cfa9d972ae27c0184b30419433b1f47b86972831558ca371f481b036da0bd247d94b05c5280df8a71be72a90928d0d4d4d571ae7bc1780f7ae02ce00051efd572d20bc93875e2db1946d7ff3bbf3742eb681af03fe23c67767657e01ac52980ef8fa97c4099ab200b776abda5d711224c75b733464dafae5e057fb2f66c637aa58a01d1e675e400c83cf2001bf19dd7916600bd80b46305181279235c4d46a8fb10b4bf030f2ea4c2d8271a7505555a6dbf13ed8c77a9775c2f167555845368561f863bc0760f38fb00df8ed17c7700580502c804fea6029412848ddd4cb743ad31bc0c3b9bcd9b5f4230f6322fb22dac59c29ae1c10fe646e06fc5b8ae3b4271185c097d52054a8cc287622b2c8266237854c194b13308b386dbcb2611f047c8a4d86449e61c0a87a9b15966661037e32c4f1f1be04deb85f558179c88f73c938e3f0684779b6ffc0f81f215f88f8567fd46f84608fcec01bf13897b1f142fa9c7c0258af99e033f284a02ff5cac7c5e2e1ac9f0ec7071ff869e0dbfff7804afccaefda4d5d0743c0a83d294c04a7e3128d8d911ca70134009a9404080b660319c824a48eb48d415c64a8043023268341061ff1f086dfdb501ef24a42bc41d460d581abf31a806fc6787ed0e92e00be014e051e8c9c443ab37911d7ba30b52c1e2982c2bb87ea8dc7967045d708bae880fdd90cae6744c305d34486f01640b2e3cde037e37bbf9410c10c083eba26791f364602065df418bdbc49f8331b6f39e043d96fba1357203e77cf37bc27827f81ff1521390c0c0290e30419016fa12a29798a0bc3fca858d20ab042c02b75bdb33c84802bbc101cbe2604036ff690679ffb721909cbc3fc0d6dd06b8de02ac60ab1f182ac00df813824b91803cb8e0871010defa0a1a44142087c1b86f0d6482aa274009b0001784283dafe1134a91ba426f9dafc17f31076002e58220a11d49b8f89e41d5b0756e93a9335fc125347f4c01d403a9c68ddd80d02cc0ea03dc9c1e1e0f0f2bb017edc11d82ec04994a00703713f10300323f064309ba01c21cb3e43479baf91e0bc0bcab0c47fe6c31fed8a50bc3359868a40a4067e6816951a3b89d995110993b0b5f7542aa106192e6ebe981038207027e50fdd3dc2d7c0ff8a509c0248e5fe0364c20641f36727a3e3e9aba4024d563e3e4a81830c009869f4005c5ad048e4246ca882186022b4044004001210b31f03256380dcf8d3f705b8e48f252e0b005ccc201bf016649e1b0078fd08008c88492800f11e9cd80a78bf9455af12ad73267c338bb049330d06739e63008180ccf91edf866ebc084829cdb906236ad7a7b098683380ff8117a4b0fc03c027c7c78de8f80a78ceaf057cb040094c7202982becee71f12285c161b7ffb8f2b03abe55e10043cc0037e28227aa805c8f8f9e9eb517a74d34027c7cea0a000a6400e2482372f0008c83c951d40489aad9ab0e93460341b498f20804ce806d40a1d3b698520b20a7d046dff25473ab248bcce8c02416009059e36cd5b604e2b2c4480f2ea4834025f)) (jP 61 (jP 31 jGK (jP 31 FSy (jP 27 (jP 72 (jP 57 (wL5 0x16d868c4001c3e61503fab42c3cd206a727db049cd8fcc30cc100808089c6dff984a6e21f9e154e249800983c742db) Ftr) FXm) (jP 42 (wcZ 0xac5cc8e0d4d4d4b1c06bd1f3721bc2e17b23e5b027d5a13785ccff1519b8fbacbe86322f89c12f53785d50043dcc02fe28227701af478151730c0f13531f2d82e568ae6b78a8cdc7dd6cf72f8d404f5187698021ee6017f12927f5dc176a3e6e7589650849a9b05cad093cee675f0409c5f4fa3cca262103bdee98021e64d3300bf89e85d791019000950863e370091862440c934869e8bd38379f85b81b8f91b6b2fc48f02371c4f89ca690db86c5497eb02af8a03ea295f9d8dc16c71103fc19fe0cdf82636432f03268e24b3f02d7f9d12bc674fe3931f0d6b0dc7c80fe0c55a2f7f0b9afca9ade0cff2a7ec09fbf1b2f36414b71e035e8fcde61c0f89b3ac18dc8df0bc6efb97e76f870373f7adf217e45793fea3877486087cd601bf148d79c6b14c02980a78122aaceaa8955284812342cd796120aacac494a9b39cbc48a3371f2bad65743e3d28107f67aad2f081e1f323466200bf8df2bdc89b203f01af20f81cc541c57e75f12f9cb899e0bf2b581b9e82ef357f889d4dc7df80dae06d7969bca17c33bef7e9850217ccb866a02fe34ca78888bcdd71f142f8c4afda8fc077028cf54df0252c926de523be3c7fe1bfc373f257e3a0e3291f1f071490b8037a287c043fe337c1cdb5c6693f082bbe2853e2f160071606e3be78d820ad7e13440388240ad78222bbc824d43825c18e9c1e341c32550dc7c8ee18a65721460b11b040d1049412c0412fc620907d81ae045cb324580f9067120485143377f404464d12032770764bc3434343430e4f9f2877cc2edfe9f7c06f02927d02e17908fc34cb38a7824a2b91f3d94f70dc9c34d2f8de586e7c5dbf4f0f94b97f023e2e1780a65f2a7b014f7e629e195ebe05fc08b52648a01f8e505cd2bb5c701f8fcdc84cf13584a2c854590c6749c2fb126f0ccce2948dcfcae4320d5f7f023edc835949280253dca2702fe33c3f1a932037400354c4fbbeee9e60ced16fa88b750970892672c7ee701a924ac7cffbe8faea7377e4fbba7efa50bcc047edf502e12aac7ce44ff817f022e4961f0078cb88118e4c7f639087704a410270c0d033507830d97184a0879072d07827088a373f263c84c7963f46390149241400a70c0d0ca37b8d723c42b05cc92719be02df43a4d7276e035c2b7a8a50d2bca4b0247d6050bee352f9e2fc7cf1b8fa5d6ddf981c0fef5b7c06ba9940653cca51a0402fe36c877226c80e0380cf8de028efc4f5089f07ccafa5c66f8e86e3de02dc0b7935e4cf097d7eb580bf3100df8989bee30d0d0d0d0c39b48c7282e029ee380c43d38bc0aef133cfec10b719c5ec7a874324de163fc5291b8f95ca8dbac25f2c9999f015df44a0094f72bbc0bf8d50fecb6110973249c66f80b7d0e935c9db80d70adea29434af292c091f58142fb8d4be78bf1f3c6e3e975b77e60703fbd6df076ea650194f329468100bf8db21dc89b20e0380cf8de028efc4f5089f07ccafa5c66f8e86e3de02dc0b7935e4cf097d7e0fa9602fcc4037e2747fb6c3434343430e6d231ca0b80a7b8e0310f4e2f02bbc4cf3fb042dc6717b1ea1d0c937858ff14a46e3e572a36eb097cb26667c0717d1280253dcaef02fe3543fb2d84424f) (wcZ 0xace9088eb823870c3fea5f7da4098355704fdcf123ac8e4e87a4d07a720c2f5e117d2cdc7c6b0f31b3ae41e75c46074e5a4c01a4de3aabb6045ab283880f687226974832412c101af472a4d0284d4815a4c04f7637e284dc7a814829561c12d34024ba05528219a00df88f43c6035e8f366103a884534ed7237f16d371f60610614d0299e4930ab008c09d7d64a10e64206fc4c29f8119c027019f1abc086d85f9cbe81b845855f965e04cfd3ee3317c768371f0f0120e0483ca2cf260784a3eebf4b0c061f98b0697017f1a877c4445e6ea6d1f1001bc00c7f18a3afdab81e03a690a356ea9e040246c64951eb949ad3c7b47fe1ca641b9f9475f8eaa7c657c5f1fa1b8a4da8f2472d011cb7c678101d47aae04e0b2c4480f90824c61602de8e0e440b957c236a1e28b9bfd1d6145a6e3cbc1fe0ff23c305d6753e0bc1768374bd83cc63c3df017f16e83e044022180c35a091260824310dc480805c0809e03810b0c800371f1aa848402d110100308c4318dc041166c5501f20d4d4d480ef98c26e7c024740841055e0ccff3f623724375fc0c9c7c0c8781ee1b0767bb95e1e0b81af6bc91d81602fa1c0d7c94e0473cbbc3cefe0aa373e47067833e47e0cb67180fc0bee73069d65cc7006fc599de5c0d7b5e48ec0b017d0e06be4a7023b32d21e77f0551b9f23833c19f23f0cbb38c07e05f739834eb2e638037e2ccef7a2c6e7f0009008708406a05a73b913608606854b426d6009b3905ec0ef82a8815528961fe70c4c21cb48461738f0589355cdcf905ed8be72648f3312bda01500532ae156a112f81522cd12c06fc7a9bec880124c02614c46be07da83bc894c0643036030950f0c00b7c09d00883c621551c458848c00dc791ad85fac0013f4000a1b981e8116045f3a037e03069423e80f5875ae05da8f95c9b81709e7004185b16e04fb4248c2585fe328566717f535a6dc0ba90043cc301bf13e37ca410c1c011803e0d9c731240c4903df808301538ac9388b2d89701da9c5feb18b7cdafc0330eafb53f2c6b0b6021c05271786d7e6e280df8d90fcb8ce3ce733e067c0f7db06753c59fb0a645ce2ac3d3c5268ac536bf0be059ac3b1c76b61e69e80e9e6f07f805fc5972f08e038f813ff033e011afaf28d8311f9c78919b7f7f01f64f727133beb1108f03fe1fa3f6a6a6a580623818798071cfdc40eedfe3262e66d7ebc2e66f7d876257029ee07781ff0fe6bc040d3e8202dad0d91ee384dafd70631e7c16c46844a02f18d86533da0905c0cfb84c301be0642968c4650d371c7bc53c2bd4ba44958b813ee0c842ecc3037c0494e504e01e5c678107ae5f82fab209f26b9a021be70f85e227cdb7ee774c92891e4a8cfc03f662045e790cd302fe291afd103455a3068dbb532ad086f285a486027fc90dbdc498e6dfd026e97d02a198e2c683a1bc087f30f043fcc8635ad817f18263c15f562b0e44d2e901c06bd1f3721bc2e17a8a15196c09f5682642f9bfc49e311b6fb809604b955c96dbe0baa008799466017f1548bdc4af3846d4184b4029e8b6395fe7045d6c52225080416c3c6aff3b33b24805c31fd0678ad190686e3c836fb8fac65a1facd046911408badd20160402fcc4021a2eb605fc08b92648d01ee44d2e90e035e8f9b90de170bd450a8cb604fab413217cdfe24f188db7dc04b025caae4b6df01bea008799466017f1548bdb4af3846d4184b4029e8b6395fe7045d6c52225080416c3c6aff3b33b24805c31fd0678ad190686e3c836fb8fac65a1facd04691140aff3d20160402fcc4021a2eb605fc08b92648d01e4f))))) (jP 31 jGK (jP 31 VZ3 (jP 27 (wcZ 0x31324155241a411fb11b184803f457e8a7e216146be026e26cc21f8320a2e4824c05b1c1021b9fcf4059f02cff1fa44081b7f1ac2ec60a7ee4f578b9381e1e57641e1e20236978105106c4b3a81ce14e0139587f9bafd80e0395fc4af3fc0015361cd370cbd4be0270c1ba7c53e20f0078ccc1d00af384efc67c154f3c8046b435be6ebe3def2db00d899ba2a9e03ff1686c58a5f21597aac6101180f825004bf6e25b529d35c636e3e264341a764a74f7d9b70db7ec2f8469cdf0496ece266a740df8a949de1e1dc02700dc0bd2cd887981e613c8e22f21e3d868f1d58c045f373f202ad240a6d8949654ac83e165f307cc822f862fe3117ec64a3e20f85280bc2159816f99343a5d40ea23a39c0667c280725c072380cec73375e42fd8f82663220771d42eaa998cce03037e31517901a18810fdc9712409110e8f3248608bb2d85f64833998fc6e3ca61b06d463230e242944434b34781bf1490bbc5da23) (jP 42 (jP 52 (jP 66 (jP 64 (jP 44 (jP 43 (jP 57 (wCP 0x4c35018fc9c4b6acc15b18864a784bf1bfcdf72e91d3342cdd78ef6979b0e843816ac4985ff6fb81ff) (jP 72 jGCX (wJQ 0x6d08bc063d46de3264e308c8556146231a1a9b1dc01d0071732a9ce61f785ddcdd7d24119e119fb2a6a743271838bce343a3678d01bf))) (jP 50 (wcZ 0x240f0f07380c300d6c1d5e16302c612c473dd8ed80718785884f108f81da386c8371ff98047008e35713b18363209e219e3833fa23ddec67b1ef8f0f101800067cc5e96888c285348de6587450cdd7f03034178adc2986ba91e2d8501ef102c3b535350d8518107af2af15701309751332f677762c0c55c5249b8fa606e06e821e279d88389e90c56b5d5482a5c3000f78b75ff12dc28e041ebe55f157809c25e8a00cd71f72a8f941e2abc5939b8fa703781bd087c546b45f10b357a94c34bc02c540037e30a9f1b0a3020f5e55e2ae02612e858153cbd9e37441cd5717e371f4c0dc0dd0878b1ad802938646b5d54834b9ac01bf16cfbb93c3c4067af85d00a03de78232c618c51811410a2fd8e00d88bbca162d98c566e3ca70e41ca9ed273f634c61a5cc85037e2c0c770787880c1495802ff3b082928d16d869375e9c9444a306c05d2207fc2caee19787880e0302af5038912ce5e72f6b0cb9baf74184c2be66e90650ca97c0ff86f5be22220a43098eb535350c36051ee235ab919ec2c630e882f9b7fb0381cd4170e1b58b4ce940938300f788029f131588bc3c3f4abe08895c877358518cdd7d01af0284b0d4b81a07bc2bacf04f9e045e2fa8be46f87c37478347d2c84b8cc29f8a3e6e3c5f0f83e537c0fb14fc5d98e98dfa3dc61f047cbc037e2c897729cc4441b861809814f971173b80cafa21f0cdc57f9b8ffe0b60b6238e46bc1f857862ac92775e838e2efc2b89c00df8b0e5cc08fec963713a68c8dd21c90d0bcefc54cdc7d81c0e2473251f0a9c423d50e08e07bc4514ed4d4d426258147d41b141355d0b6b013ce3f1b8f11c360d8a0239c961f98e1212d6a110e0e116dc1af03de2847f8cf005005c0cfe8026d8e30371e4109109a0cb61906e3e4180f00f36911e87324432383208dbd89609e22250ea02c09fcf7124447b881ccddcb268d130a063e18d866e3cb30fc1f950b4b864b363dc11f84c335988037e2cbcf729abc3c614e80bc082a1ffd2916169ee0ee27698ff22db743962a51c6f377e3ff44ae13270382ddc3dd532607fc51abed4d4d486404281ad102c72e3c0f785e00bc4d925eef12c2c2a3393e1335dbdf31786cdcf971f68a195843465c19a460a0d9512f852ff03fe3543f140102caf02aff060050f22770b02fc50c1636fff29782c8903c33a06b8f9b0faaba5805e0299566051f21077c3b200a0cb204c01aee1fc045c6dff6650d8799c7b366940198165c7bed8a353c54c2cb105ce3fb81df49892695487f612304344c1e7ce2873bb8dbf8fef42db87f45cd188da049010cf2749c03c31aa406fc6437e51) (wcZ 0x3c3c3535353e4a2a1910822ee06e6b8010f3b60ad8cf4908a26d32da095da318a5736fe7a6d838273a570941daab5d89b40ff8af67cbe7800838071f840878005baaa211f5065b11cfdeeb1d4199d7cdcfc8ccf4d890194ce664cc41acd114cc412663c0ffc08b96446701e787821ccfdbc04287b03068410517805ed55007fae425b12e126992252a11e524268118c846e3d98a22b8c38d21111059720b8a88f212101ef18627957d0108263168466ebe90060d058a829102b80df05365e5b2947027f8221e19c9348dcf3ac0b373e3c0731e51ac3546701bf0c9bb8a82d34087c1112f90ee30a319c3f8a05e53586a5c0ff8050a4a06803dda17118b94cc06603df520a912a26dbe4b3b456590998b863bf31b639b8f295c2404ed8f349b5a90d4a959607fc5b31e13))) (wcZ 0x2b39480da11780c7a8dbc64c9c61190aac28c463435363b803a00e2e65539cc3ef0bbb9bafa48233c233f654d4e8671708ca71a1d1b3c680df8d951e6a986a031f93896d5982b6310c94f097e37f9bee5d23a66859baf1ded2f361d08702d5aff09aedf703fe2926f72901b422f018f51b78c9938c23215585188c686a6c77007401c5ccaa73987de1777375f4904678467eca9a9d0c9c61194e343a3678d01bf1b2a3cd530d4063f2712dab3056c621929e12fc6ff37dcba474cd0b375e3bda5e6c3a10e05ab126135dbee07fc524de0b)) (wcZ 0x1599251c04b017814d3660b301ef43021890ce344db2259c49e679714a1b7f357c9ccc8bae92ad32108c5de1d06e0330165cc6806fc62b5e6b2c0580bf96604038924d226c058d0e4092f1c5cdc66d7e74e878c6587f32a09548703fe24befc8e3650a301ff1c04e04a5a030577226026d1290a9f232903af03291123468932b7364d36dfc50b3e5cd0527153f675e07fc5fb4e09)) (jD 2684057 0x7f57004d7029b718d0728bc97c05e4bfbca7c043f65b8365b8b65b9d486051224e417e2f8718e319b278dc9f0c670bc114d0e0792d2bf5b2da4365bf010d5f03b060306df9a90c01bf)) (wcZ 0x80642e56827c9458702008a4812d22f4c495089304cea1b868b373e73940925d39aa6759a900100ee6201bf114f792049ee91160e853516161944063df639f9d0cdb7ba7881108b22cd1a06254583a98c0582a66580df8a37de2221c34ad4d4d5d6300c05fee6381e2526ee5705d83155cde36df33fc472a3c8c600091d521aa0c630f03fe24a4fdaca763ad84d4b86974241bf8cd7e20ffcda478348f6e0fe959fcab3f88b3f4d7ac1392ae544f8167f30ab3f42eefe7ad1fc05e589b8f242bf0870ff7f133acfe928bde063180d2bf9d7ac037e049c9324680f3b7e11c7e305fe5b27e0b27e03bfd9dc254fc4bcdce4f18301ad3677c0893cc66dc328cfc46530587069bff2831e28bb7e50a1a19f782f37a0c938048180acbf993c61acef017f024f49a25407f6f08e3c60bf2b91c0e4701df23e78953c5419386503f4b4876c1d2f342ec36b2f1630054b826dbd00e7293781339ec6528ec980a0cf256501597cc328307680bf90423d61c3aee0bb51eed0a486f0b85e132161239a7d7652f9b1c2a385e7522ba70d320594b617490c61e6b1b405fc54bdedc093e9c8c3c29c2dea390c4f2eb045f54d2a771130eff3c2e6dbe9d15e77de94e04febbe0a74c980b01dbcce464c02fe30a9f7075dc176a3dda1490de170bc2642c24734faeca5f36385470bcea4574e1a640b296c1172431879ac6d017f156f78dc093e9c8c3c29c2dea390c4f2eb045f54d2a771130eff3c2e6dbe9d15e77de94e04febbe061f32602c076f33919300bf8c4a7e10e823061000882cc02cdb222b04b0e38270c5308384189383a030c4650defc6cded21700700a78c70ed5c54bcf28acf98182452014dec74090db0d4a2618821568e0a6d7ecf3afc2b30c0570b3c94a53bf6e225df4bf02ff053f028f3bbb8c3f10fa8dcf01106cee7e47608a78d483c6b00653726dbc2cfec67e714fc58bffbe565a0d88e07d4787ae075602cbf99e001bf020b498204078a50b74013021f579275613aba1604405a859d84f580e102a333a3e9b6fe4999fe2e23d851b4eae57802681b166201c92c0bf8cb13f238d842f280c8012a46b8235c06f218c0f736cd1789349a7abd38de7e6eb802c7c499dcbab01df3480ff01aa39115407ac4835353520100cfa9eb12b2d9582cd08a66ebd4120931884f01535aa031c0ff86f6ffc06bd1f75e67e02e13e12e8d012e2de0de6864a1c71853f09d4dcfaf02fe0bfb32755f80b02d36f5430c3e7a006fc5dbae4b044ec64c75d8cdf00ba09bc12e913b05cfc31a0150066cda0805c013fc2201b8fb8c05df02efc5ea402e0034366ca8d031ae39db635dcf701af47bae67c0584f0968502df2dc1b8d9e5d9231a7c3e1b9f5c0bf05fb4aa4b80a08cdba870c3cd401bf158ffb94d5e1e076c238c60bcd64c073d5388a9b25e89677054e3565e6e187297361e36ff64d5f4c0a7592a42dd032a762b2e07fc5bb8e280c0aad69bac4acee3c02059b4c8c799bbfd53b0e70a6b67303fe1b5bf9780bf029eab3c073e1f121ea2c8366718ec099821f311e4b2c26186bbe6e58dbfd9ea5cf8430266d90faacb0d97ccb201bf192dbb8413c6743231f142fa9c7cf402f0b3f284a02bcc231e39dcf94e6bc2aebe063ff0d3c1b8f895f98783c08d5e383bf24d848c9a5cf9fcb4a60129f8c4a3603d6b2e3c00f8290cce5463e50be049e887c59f899f9c4a051fb918f39d8f5e9e1589e1f7fc69e0606c9b6f257eea27c081896cfa71f1910f9cfe94a604a7e625006fc7177e4d)) (jP 66 (jP 65 (jP 43 (jD 2012308 0x1d34259c634406fcd41d15ec115ef9190c4cfbc515ecd3e1cb0c98a89476ebcc821cdb795e9b915e99f4dcedb3a2bdda7c381ff) (jP 72 (jD 1741972 0x1f30ab4426395fe053cd0825fc84bfbf9848e50c1920a921d477b3375e5b015fec25f9948f244392ff70501ff) (jD 1674 0x3239bcfc01000d102a))) (wcZ 0xd0b0e0301af477b378142e1543059c5426f661d0a78149b9fb3959afa4799008c6f46e30e6c037e2494f905e036021eeec5ee0ec6f44ec023ba0c17b3e7ca88562e48daa49b6fca1a21a2a7cec5517458e86c31f380ae57a1d029ddba00df19f1bb09607b18c08a71cbfc0afc5acc52f7822d42297b8a2d506f70c257e276fb89918e6914fc93da63431f9b714e6dfc72ffa4ecbd15297322d0283863231ea9ce037b82395f337b80df8116a4d93003e00b9f1e1e192522221c34ad4d4d5c9daca763ad70d2e87224a05c14814fc20854b93066616c2aeccd39b6f166fe009a9bbf740076c349a887a11e0b81659ae037e292cfe0b53535380679225f02fe0a7d37582eb01efb1c10fa90bd437cf4b93d173aefcf6ef36df599cbff253c079b86472d8e38176721fe912f1b2fcd0bd037e3643fe29b0c6041f796f12604c2ba3d0a8647ba52e4a5a7e355ce8b36de53c1024bf82e6cf78420d8c57e52e7e80df8aef3da9a9ab7bb9e291a04de3c5561459f4233a66dbf3001a05c5380f72e1a74e046780df8718bdf251e1e0e3c047e03ef2486f8086ff91680cbca4309e7d060cf8325057b5cdafd6939dfb785dbb86803853179d0c01a686cbe510c70c31f1a180ea07dc72c4fc12f1af3df05f01ef5205ea34c2dec44c5af9d0736bea5dd278aa7182e340e68100d7d5ac2d7ccd0e17817f156cfe45a9a9ab7bb971f023f81f7c0a3ce8c24be81ff08c275225cf5866cfb0a0cfc4461a3159536de21bf848add2c79c10c4e97eabc7013f810c7e6309d3c07017f1cd5788c8137f095309534233866dbd9a0300b89782e0d2d2c08cd8f80bf86f87dc1e33a1990cce555a41e1e1a9a9a98a2201a016c6282e02e51124ec45dcfc7849b0b1e0674dcfe703703728bb344e032c118eb381c752ee322762ac2f701af4783cd72dc4f03c2b41545ee2305dc7f14f8106e7ee05f82fd764799ee0749be0be30f32a81bf1490b8b035ed6e46a4642e02e2230523764a6996f626ee0fa6e7c8c214216424195a9c0d0099d44296b2cca40df8ad85c62285538812cf6603331494a66619f0b1f9baf895823811c42c502c09355ce6402a74672894c0ffc50c1fb8638107df2df1270270af4360cb3908bbef246b891389578e0b9b8f14f02ff02ff5d64d617477889f09ff81b7152f36c037e32e07729abc3c615750423860a468c2a0545e32959a4686c0d7de315e36ff8c2322aa376206526200e2bf74ff980ffc06ad6445601e5484ca2059ffa03be4911252540acc2ca41249e71c50cd7636fffd311b4eda07f0a16412008c749a6a61708ca8037e2f44f72903f01af47f0bc35f953c48e07f0afa0a145fdc71c1ee06f323991bc53fc4c86e3efc0bfe0bffafee8b686f01bfc10f8c3f994281bf1a457cd5bc2148415016f80ce719a1fe0823127c238b28f0cb1cd85e44891e6e7e58dd7a72beec6bc34aa011e1e58e111a985e07fc62bfe5f)) (jP 74 (jP 65 (wAr 0x4b80d6041d2e60399bc0011faaa92c1cb0912edcbca84609a2c70666e7f9c8aa8d24b2a14155e38804b02f2e69601bf) FwR) FJ0))))))))))) (wcZ 0xd908f8f86cd3007ff87e029cb05d5742c0b5ecf0221c666282ee0536fc0a273b81c91e48f36dec704fd9191de0037c56d1ef5d5722697747b2f5cd2b802e11f8f5e057a83694d8718125700f86160858767c495c7c7c28cc3e236dfaf2f43f7278e31b142a7b13d1f1f09413a4f1038a8540a62d311480a4521237216c00f0614078600a1aaf01404af8d2187982bc6dbf29d655d786372d8bba1fabcd72269f1f4c33c7ac0ad41412c42cbb836824f809131e49a89463cf87507b1b6ff9de8338f1b4d88b9fcbba3d9e402900bc983020d410492468420141490a4c108065b8d779b6fc19ef0ce868c4b03ff11b3bd14f8fa589d804fe30e3014e5614eb4e8a60a6b147fa5b207a6160f0e02cd57c14829015fb4873fa29236de53c14f7877fa037c60cdef5d52e72708888318a16292b8095dbc6c8e006617e84a260310529cc3602c784484c7f0fe8dc7c95c84deb4dbc2538ff5b150bbde6203300098a46dc046dda431fb5082343607ea0cd3049e824f43230e2e9e1de7f0d421b8f91b7234a28e0805e7f134c3a84d8cd27e1a1a1a1a187245c32cc102c5a4c0a4d40952d40010452a0c0458285babe10d927375fa4c4afc041bd241682893c216e07fe2bcbf18c4344400d99c9a01260adbe1be04fcb0d7c8bfc0b8c9b1c87d88705c9ccb95f1b8fbea44602b96d818f266be037c50cbe2155101862030101d44c513102400927c42245010032200980962f705ba1d3787c41451b6f901acf0c79c0129e2443f10c95718f2bf458a1a1a1a1a187231e282f1657812bcd23e3067481c07014543fc165c6e780107063b878ff86028dc7e578a5c854e9d701d143fc701434dbee31aef1b0050951f703738b194648e0802146b80404ff9ce9906285199bafee2b832c27e9ff03ff12727de6203300098a46dc046dda431faaa059a602207013d049e86461c2dc40e9e1de7f0aa81b8f91b72de4174d9648be334c35501a207b8d711c4d0093056df0df027e8266ab26048fbec0701a82e4e65c9a8dc7df5223a50e02ff9808f93335332f02fc54c8e21c45028a95012a688c026d9418945469b050f048ae122b8505618a888e04c7e6ebe952c8eeb8e1c61e03ff1571fbd7352960460d7003dd9c93f8093fd014b8198acc432019251f38919e8022e8998d1f3c48dfc753ec28f9c2265cdb7c93faf45ff69598d1f3ec071d6607501e49))
  ⟨⟨⟨⟨⟨⟨M,j4⟩,⟨U,⟨d0,a4⟩⟩⟩,⟨⟨a0,j⟩,⟨d1,⟨N,d4⟩⟩⟩⟩,⟨⟨⟨a9,Q⟩,⟨w,⟨e2,f3⟩⟩⟩,⟨⟨b9,b0⟩,⟨b1,⟨b3,a1⟩⟩⟩⟩⟩,⟨⟨⟨⟨n,x⟩,⟨rowX63,⟨c5,p⟩⟩⟩,⟨⟨s3,L⟩,⟨d6,⟨a3,b8⟩⟩⟩⟩,⟨⟨⟨c1,c⟩,⟨b4,⟨A,c7⟩⟩⟩,⟨⟨b7,⟨b2,B⟩⟩,⟨J,⟨a8,c8⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r,c4⟩,⟨a2,⟨C,q⟩⟩⟩,⟨⟨K,c0⟩,⟨F,⟨e1,c2⟩⟩⟩⟩,⟨⟨⟨g5,l6⟩,⟨ubc,⟨ubT,ubU⟩⟩⟩,⟨⟨ubW,⟨ub5,ufx⟩⟩,⟨ubk,⟨ubg,ucm⟩⟩⟩⟩⟩,⟨⟨⟨⟨ucf,ucI⟩,⟨uei,⟨ubZ,pluseq67b22⟩⟩⟩,⟨⟨ub1,ubb⟩,⟨plusrcap,⟨plusrhi,plusrootb156⟩⟩⟩⟩,⟨⟨⟨plusrpair,plusrr4⟩,⟨plusrr8,⟨plususer64nr,plususer65nr⟩⟩⟩,⟨⟨plususer66nr,⟨plususer69NrFourthRoot,plususer70NrFourthRoot⟩⟩,⟨plususer70NrRoot,⟨plususer71NrFourthRoot,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uDBs (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v)
 (Pay:ℤ) (even4:(R-T)%4=0) (rootLoc:R-T-(R-T)%8<=Pay)
 (common67:zqR d g g₁ P)
 (strong67:e=1->i=0->a=1->∀ j:ℤ,h=4*j->2*j<m->m<=1):
 0<=16*k-2*l-17*s+6*a+10*d+1*o-6*(a%2)+60*i-9*b+6*yy+7*P-1*R+16*H+6*T+3*v+3*Pay:=by
 have user65nr:=zPe r pr
 have user69NrFourthRoot:=uDBh r pr Pay even4 rootLoc common67 strong67
 have user70NrRoot:=u2m r pr (R-T) (by omega) common67 strong67
 have user64nr:=jqc r pr
 have user71NrFourthRoot:=uDBn r pr Pay even4 rootLoc common67 strong67
 have user70NrFourthRoot:=uBCo r pr Pay even4 rootLoc common67 strong67
 have user66nr:=Fu8 r pr (by intro he hi ha hh;by_contra! hg;have ht:=strong67 he hi ha 1 hh (by omega);omega)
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
 have ext₀:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 refine uDwj (Pay:=Pay) (rem67:=((R-T)%8)) (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-r34;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-r15 r18;omega
 ·clear*-r15 r18;omega
 ·clear*-r13;omega
 ·clear*-r13;omega
 ·clear*-r28;omega
 ·clear*-r6 r7;omega
 ·clear*-r27;omega
 ·clear*-r17;omega
 ·clear*-yr0;omega
 ·clear*-r43;omega
 ·clear*-r44;omega
 ·clear*-r46 r7 r8;omega
 ·clear*-r38;omega
 ·clear*-r39;omega
 ·clear*-r24;omega
 ·clear*-r23 r6 r7 r9;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r0 r3 r33 r5;omega
 ·clear*-r18 r25;omega
 ·clear*-r18 r19 r41 r8;omega
 ·clear*-r18 r19 r42;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-ty;omega
 ·clear*-tu;omega
 ·clear*-tw;omega
 ·clear*-ext₀;omega
 ·clear*-nc;omega
 ·clear*-nd;omega
 ·clear*-nonzero;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-eu ex nb;omega
 ·clear*-ex nb;omega
 ·clear*-r26 r32 r0 r11;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r11;omega
 ·clear*-r11;omega
 ·clear*-r29 r18 r0;omega
 ·clear*-r29 r18 r0;omega
 ·clear*-even4 rootLoc r32 r30 r18 r45 na nb;omega
 ·clear*-even4 rootLoc r32 r30 r18 r45 na nb;omega
 ·clear*-r0 r7 r6 r5 r13;omega
 ·clear*-r32;omega
 ·clear*-common67;omega
 ·clear*-r45;omega
 ·clear*-r40;omega
 ·clear*-;omega
 ·clear*-rootLoc;omega
 ·clear*-rootLoc even4 na;omega
 ·clear*-rootLoc na r32;omega
 ·clear*-rootLoc even4 na;omega
 ·clear*-rootLoc even4 na;omega
 ·clear*-rootLoc even4 na;omega
 ·linarith only[user64nr]
 ·linarith only[user65nr]
 ·linarith only[user66nr]
 ·linarith only[user69NrFourthRoot]
 ·linarith only[user70NrFourthRoot]
 ·linarith only[user70NrRoot]
 ·linarith only[user71NrFourthRoot]
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end
