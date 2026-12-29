import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.BetaReceiptEarlyZero76
set_option Elab.async false
set_option linter.all false
private abbrev _zz5 {a b c d e:Prop} (x:a) (y:b) (z:c) (w:d) (u:e):=And.intro (And.intro x y) (And.intro z (And.intro w u))
private abbrev _zz6 {a b c d e f:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f):=And.intro (And.intro x (And.intro y z)) (And.intro w (And.intro u v))
private abbrev _zz8 {a b c d e f g h:Prop} (x:a) (y:b) (z:c) (w:d) (u:e) (v:f) (q:g) (r:h):=And.intro (And.intro (And.intro x y) (And.intro z w)) (And.intro (And.intro u v) (And.intro q r))
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
section UnitCompanionEight66
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uBCj (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eight k l s a d o i b yy P R H T v):
 0<=7*k-2*l-5*s+2*a+3*d-2*o-2*(a%2)+24*i-8*b+1*R+2*H:=by
 have old62:=row_l r pr
 simp only[grade] at old62
 obtain ⟨_,_,lim,_,_,_⟩:=r.ze rfl
 obtain ⟨_,_,old₁,_⟩:=pr.2 rfl
 have pa:=(old₁ true).1
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa
 have h1:=r.bs
 have h2:=r.data.determinant
 have h3:=r.data.polar_lower
 have h4:=r.data.wronskian
 have h5:=r.data.plane
 have h6:=r.data.plane_upper
 have h7:=r.h0
 have nonneg:0<=2*a+2*i+4*R+m:=by clear * - h3 h4 h5 h6;omega
 have upper:0<=k+2*i-m:=by clear * - h2;omega
 have odd:0<=1-a%2:=by omega
 by_contra! bad
 linarith only[odd,nonneg,pa,bad,h1.2,old62,lim,h7,upper]
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionEight66
section UnitCompanionEight63
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKA:=tree85 jP (fun _=>jGCm) (fun i=>[(wN),((fun t=>jD (t%268435456) (t >>> 28))),(wFG),(wOW),(wE1)].getD i (wN)) (wN) 6 1 3
set_option maxHeartbeats 140000000 in
private theorem uDjt {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (h:0<= i-b)
 (n:0<= -i+e)
 (a0:0<= 1-e)
 (w:0<= H)
 (r:0<= 1-i-H)
 (G:0<= a-z)
 (B:0<= 1-z)
 (d2:0<= m)
 (b6:bZAT o g m)
 (y:0<= k+2*i-m)
 (A:0<= -2*d+o)
 (a7:bZDN a d o i)
 (a2:bZAC g yy)
 (v:0<= -l+2*s-o)
 (W:0<= k+3*i+T)
 (L:bZBl R e π₀)
 (J:bZN a i m π₀ e)
 (U:bZBx l i o g m)
 (b1:bZm l i m)
 (D:bZAK a i R m)
 (t:bZAI o g m a i R)
 (c:bZd b m k i)
 (P:bZD4 k a R H l o g)
 (a4:bZq k a R H xr)
 (E:bZj k a R H xr)
 (d0:bZl l a o R g yr)
 (c3:bZh l a o R g yr)
 (d6:bZAs a o R T g uu)
 (d1:bZF3 a o yy R g zz)
 (b9:bZC4 uu zz yr)
 (b2:bZC7 k l s a d o z i H)
 (K:bZIZ k l s a d o i b yy R H)
 (Q:bZDw k)
 (C:bZH b)
 (b3:bZFu yr)
 (x:0<= -4-xr\/0<= xr)
 (c8:bZHF k b xr)
 (c5:bZHo k z xr)
 (old62:bZH3 k l s a d o z i b H R)
 (score62:0<= 10*k-6*l+3*a+4*d-6*o-11*z+49*i-21*b+2*R+9*H):
 0<=4*k-2*l-s+a+d-o-4*z+17*i-8*b+R+4*H:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebV k l s a d o z i b yy R H T g e m π₀ xr yr uu zz)
   jFn
  (bKA 0x234a852118537069cc259d1703fc0ff085ced7fa088093c049922c2e3d5445420eceffc16b2a06ce61d0a70004e3d11cbcb9602c7a730ae1158486904c4cef7c3c047f2b2d99cbdf9883d5e00c4a4889678c780567138abe0af815e18613144af8d4e0620a29c00e0b182863bdf0c0d7c95f3b151876094fa08bc21813af787d1210cc1a370235352e05c315c3af9dcff4137f917d0c199bfc101722f08604ebde1f443326dc8dc08d494b8970c57098e773fd04dfe2123719bfc0fd7c4f00cfe817f1e5d455278eff3bfcbf27b8efc10f012638c0c0f31893d3c8895988b14478fde9ff043e01c0912129e89408018c3c21ab13583c0173e2e7c5cfbb5fed41006811008330606678d84175a1a5064ae1040d676bc8446783486c08f8070a4705e78d607004731a1097c4a589ef3b5f2f424cc46b880922c585c7ac80a912a51f3ff64146440040c0a091fb0409d41f8ab82040d6773e1c48543403446e20182b1c169ea60e0572138c64932db2ef3b9f2265a5902be01c8918161e298705745b24996d9779dcf13265e3b023e01c6916151ebe12893324663e433931ceffe8a155b02be0208916151e2018d520056588f07202780b600c2518101e82330b9058050e25)
  (_zz8 (_zz5 h n a0 w r) (_zz5 G B d2 b6 y) (_zz5 A a7 a2 v W) (_zz5 L J U b1 D) (_zz5 t c P a4 E) (_zz5 d0 c3 d6 d1 b9) (_zz5 b2 K Q C b3) (_zz6 x c8 c5 old62 score62 bad62))
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uAHV (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eight k l s a d o i b yy P R H T v):
 0<=4*k-2*l-s+a+d-o-4*(a%2)+17*i-8*b+R+4*H:=by
 have old62:=row_l r pr
 simp only[grade] at old62
 have score62:=row62l r pr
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
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 refine uDjt (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r3;omega
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r35;omega
 .clear * - r5;omega
 .clear * - ;omega
 .clear * - r9;omega
 .clear * - r10 r8;omega
 .clear * - r11;omega
 .clear * - r15 r18;omega
 .clear * - r18 r44 r6 r7;omega
 .clear * - red;omega
 .clear * - r45;omega
 .clear * - r38;omega
 .clear * - r39;omega
 .clear * - r18 r23 r44 r6 r7 r9;omega
 .clear * - r12 r8;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - r20 r8;omega
 .clear * - r0 r3 r33;omega
 .clear * - r8 tr;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - ey;omega
 .clear * - eu;omega
 .clear * - ez;omega
 .clear * - tv;omega
 .clear * - pa;omega
 .clear * - pe;omega
 .clear * - r32;omega
 .clear * - ;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je op r32 we;omega
 .clear * - ex ey je op we;omega
 .clear * - old62;omega
 .clear * - score62;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionEight63
section UnitCompanionEight65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKB:=tree85 jP (fun i=>[jGt0,jGt1,jGt2,jGt3,jGt4,jGt5].getD i jGt0) (fun i=>[(wUU),(wBy),(wND),(wWg),(waw),(wbm),(wMW),(wP5),(wUG),(wEP),(wYf),(wHK),(wDS),(wJs),(wI6),(wS5),(wYn),(wRk),(wHO),(wGa),(wE6),(wSy),(wO1),(wbT),(wGR),(wBu),(wFd),(wNa),(wCk),(wRH),(wRE),(wSr),(wOw),(wJ3),(wKq),(wRC),(wV6),(wIV),(wHl),((fun t=>jD (t%268435456) (t >>> 28))),(wSg),(wE5),(wOs),(wIX),(wNp),(wI3),(wUS),(wLM),(wKn),(wIm),(wDB),(wE8),(wFU),(wGY),(wKp),(wGU),(wIY),(wKF),(wMO),(wMK),(wUf),(wD2),(wD8),(wOV),(wDO),(wQq),(wG2),(wCF),(wbC),(wOi)].getD i (wUU)) (wUU) 6 3 7
set_option maxHeartbeats 140000000 in
private theorem uDkJ {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (n:0<= -i+e)
 (a0:0<= 1-e)
 (w:0<= H)
 (r:0<= 1-i-H)
 (c1:0<= -H+e)
 (a1:0<= a)
 (G:0<= a-z)
 (V:0<= z)
 (B:0<= 1-z)
 (d2:0<= m)
 (b6:bZAT o g m)
 (y:0<= k+2*i-m)
 (A:0<= -2*d+o)
 (a7:bZDN a d o i)
 (b4:0<= g)
 (a9:0<= yy)
 (v:0<= -l+2*s-o)
 (W:0<= k+3*i+T)
 (L:bZBl R e π₀)
 (N:bZAh T π₀)
 (J:bZN a i m π₀ e)
 (b1:bZm l i m)
 (D:bZAK a i R m)
 (c:bZd b m k i)
 (a3:bZu b a k R)
 (S:bZG s yy R T g)
 (M:bZ7 a d o R g i e m)
 (P:bZD4 k a R H l o g)
 (a4:bZq k a R H xr)
 (E:bZj k a R H xr)
 (d0:bZl l a o R g yr)
 (c3:bZh l a o R g yr)
 (b2:bZC7 k l s a d o z i H)
 (b3:bZFu yr)
 (c5:bZHo k z xr)
 (old62:bZH3 k l s a d o z i b H R)
 (score62:bZGQ k l a d o z i b R H)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (plusdynamic11:0<= (-4)-(4*k-2*l+2*a-2*o-6*z+16*i-8*b+4*H-1*xr)\/0<= (4*k-2*l+2*a-2*o-6*z+16*i-8*b+4*H-1*xr)-(0))
 (plusdynamic24:0<= (-2)-(k-2*d+2*i+2*R-2*g+yr)\/0<= (k-2*d+2*i+2*R-2*g+yr)-(0))
 (plusdynamic26:0<= (0)-(k-1*a+2*d+z-2*R+2*g-2*m-1*yr)\/0<= (k-1*a+2*d+z-2*R+2*g-2*m-1*yr)-(2))
 (plusdynamic6:0<= (-4)-(4*k-4*s-4*z+16*i-8*b+4*H-1*xr)\/0<= (4*k-4*s-4*z+16*i-8*b+4*H-1*xr)-(0))
 (pluse63:bZJD k l s a d o z i b R H)
 (plusnnI:0<= i)
 (pluspolar62:0<= 2*o+4*g-3*m\/0<= o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R):
 0<=4*k-2*l-1*s+2*a-3*d-5*z+17*i-8*b+1*R+1*H:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebV k l s a d o z i b yy R H T g e m π₀ xr yr uu zz)
   jFo
  (jP 39 (bKB 0x195064a2e34a87c33bd50ad1a1259e39bb9bc721d1f78d5c6e07fc1835d34029e1a19ebbe04ca8c0835c0b9082c757f434c3c0fd8408f2141cf50a70b730216bc04a4c0e1871660e419b733871d5f531f8854c0c7f21410fd21c053c4337c67e10562e400edfd0de140fb303641d35ea0f0d0f44234504863f0bb9bb89cb41d1f18d1c4e07fda74a00a786867f7944296002f14491d7f8358607dabc83e63d6a94bc7fd2ca60647cc18613b7e283a0387fa7a4053c272fcf1478e10d8310c6d0985f1d4f93b9e3812098ffbea06053c302dd38ec003e41318a09f943861038a1d8f3f11309fd1f4c053c302be26792602c0c37c508b0f1d8fe1fe42d0f90fa04853a7c503844608ca43a129c99714fc3b13fe773e31300aed20432e8e80a78744fd68c2fc103044540f84505e0602795f3aff2c4a80f6bf90b09788a1c7201fe6dc368bc14e4209054ac9ec763a8e5f38011d4f1a029c3423d30793dc763b1d3fcc023be6029c1b21cf851e0e772ca05727f088620b73bfe402fa610ae067c2c1fd934899e49a11f01e3c002c13c38edff03f2167407f21309ea21523878e97b012e0cfc2fcf8489d6f4e3fd59980fa0014f0b07763dc0d2035c179af3bea7c489d6f3e1c1ff182fa0014f0b4774571a1682290088f311cd03115cfa140ebf88e11faecc300c80014f0dc6f672038182f12164306f3b3f40f9121e41408867280e1680993a24eef90f881019f06c5f84d9e037890c94c3b4570ced711f4e897033c2115e228cfc62468258171b22c1c1c76ff01790942e4540984f4c1e383dc6638edf43f3008ef980a7078471f84b80737caf3b3f00f224c04f90703f0d088b831f0296d08a07404d0a688e14c76bf001bc84219f21606edaa186ef21165ca00d022284128913b7f89fa2642dc0cf856178f3c24fa0a918320e1c44f34e1f00bc2e1f94f2122ecedf9c3e2000210b44f116580cf88c13b83170a2dc2102435b0a8eefcc03f2119a012fc84e0fb6cf83361a8a7e2e1702e8a38438ab9ddf330f7b30bf819f0b817882de182c470a820c777e03c821f20d81ffc116c7bc2c3e3b3f203e4e3207b20e80e41) (jP 40 (jP 25 (bKB 0xd997d04612c04422110c8644bced7a82fda074067c2845d8305d1177e2345ccb2c58ed7a0ba6878c40bf83a87b060fc0cc98712e479daf41fdc13c1f031e0fa0e3f11a2e9c58ed7a0ed341e088402fe0f20e780c14a3140ceff80a82181031e0d8befca5b3de2c7c767c83f4e641e033e0e9ff95d167079c777a1f017c179f817e0e1de7c030a9a289959ddf10fb01707031e0f1ef95d167079c777a1f017c178f818e0e1de11) (bKB 0x192e84d2e3fb8c021f42d579e7c69d17bf10cedfa01a780412070569fa8a83fbe80d3c23b3473771f1f84b4eaf9b8b82970c0ee9c029e1839ebbf6212942a75c78f870eafb0b04b840b8c648053c2871db7f610d8893327c592f4c75f908f4ddc00389b44053854dfc4a4544f223e14625695e4c4c75bcf8004f4872035e13b6ed8b617f5093515115b53452051e94747caa870d2ba520815e500a70c9afa50cf16d78b3811c65afdc72574013e8bc125a6217bceb7aa063736aee9514017b808ee91c029e035092429a7ec182e893dd412970487c29c6c4054e523adf604029390fc64923029e18b4e4fb98591622f14f171ebaa79d8f70482dd0bd982be25e56029e19b3ec13507f76806970061e87e1d8a2097578463abfb09c12baee041c8053c3565c543e20462b3608612d5a72d8757db01e1bddea2b014b2d8053c3363cb302029c1774d892af8d1d7f41e80be0102f17d8014e15b0eb8fe0988b05739999cecf84ed8e16402fc0204e40274fdb1fd043404011c99324979dae421d2770323605f80619c785c9fd22557f0e4029c729a8ecf34427a62c0d700a138d09d3f60c14358247d812a05814e3bbc75fe09aca01c16070394053c285fca9a8b0573998eef84ed4070b1f1017e010272012a7f13e9a504f256dd146c08ce76bd08e3617043c235dd42e69487ec854c22dd715ccf134eb7e0c1ae205c5328053c295bcf71009225353b53143ade6021180163444053c2659c65fe1a50b8f8ef1e543affc1ae2e0b8ae48053c2757c5c08075382e4423038fc5e771f95c8475feecf778ac84053c3155f62950494586e38316c5e48ed7b41200cef44053c2853da281a402dc3c6e37e3e3f0c0ebfb828e181f8ff20014f0a9173040e18bd45131e3b3d0880def3f400a70854770b404c9d12777c85c4087817f0685f84dbf090c94c3b4570ced711f4e897033c1e15d8305d1171e0b2520d4ab3b5e01a286300bf8362fb060fc063074170e15e76bc837de0f04f031e01869181427ef84d1506bc76bc06d246048402fe0e21ea28d33e4cec7b42c098722053c184dde805484c0e6b22f291d7f1047b60b82409ca4053c2945fe6b80edf579d9f03e89604e067c1b4bc63a61da911677f88b017c0b9f02fc1d47cf8063530735112b3bbe217602e16063c2049c63a61da911677f88b017c0b8f031c1d47c257)) (bKB 0xc974484c9a7c7da2944b847b879475fd613480ec05c0cf849179a17e0800af007db8ced723d390806783f13a8b9653e64a140b94e07bce58ebf9a17a085d1014f0a16f3593953ca4c897093878b1c3cf6e4e3afe7a18e8531e47014f0c99f3daea9e88e704cd51dfb96dee76b9e8f789207c10f00e338f0c53f64a2e563e5900381877261bc40e8ff0909604b5e4140921f5cd078f9283233d3343253a3e6aa1b801e3446053c2659c68fca8858de775c30e8fe541d44f82e2f28053c2785db524d5587a2ea20027a743fe7e9b77954938ea7a871ce4265e24fc93f49c05387d07dc472b7e7c88911e24f3a7bc4753da2782e68776d051e28f2880a786cfbd41e87f788468a090c7e177377139683a3e31a389c143b4e94014f0d0cf5c3e3f62c944242fbe58747d1ae3826ae3d94029e13adedab16d71a21967e5e89090457c6c050bad523a7fa375a7ccc0cba48053c3333eb54bc4795fef184745224d8afc65e5d8286978ebf880478940d1ed3d29014f0ee075c5c997fb1322882a19eaa44a9b1d7f4e4a51a138e328029e17bdf5f227d2987c0025dc50e137f1f519a3a2ed9d4f4f11a0e48d0c8d1e13bf477014f105ffac8f87a4931311bc4e16b85411343cebfe4457087a0cd20a7d26029e1b3ee288977cc47170bf12607cbba9b3ade87dd0cb30bf4e029e17bde3a15889d1660f178182c096b23b5ebd251e033e13bcece030b8378d24876be80f7fee0cbbe5112bf216c6982228850b151daf20bf57033e12bae2f)))
  (_zz8 (_zz6 n a0 w r c1 a1) (_zz6 G V B d2 b6 y) (_zz6 A a7 b4 a9 v W) (_zz6 L N J b1 D c) (_zz6 a3 S M P a4 E) (_zz6 d0 c3 b2 b3 c5 old62) (_zz6 score62 ub3 ubn ubd plusdynamic11 plusdynamic24) (_zz6 plusdynamic26 plusdynamic6 pluse63 plusnnI pluspolar62 bad62))
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uBCg (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eight k l s a d o i b yy P R H T v)
 {flag active:Bool} (det0:ulN .eight flag active (k+4*H) o l a g yy R T v w fee):
 0<=4*k-2*l-1*s+2*a-3*d-5*(a%2)+17*i-8*b+1*R+1*H:=by
 have old62:=row_l r pr
 simp only[grade] at old62
 have score62:=row62l r pr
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
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 obtain ⟨x₀,y₀,u₀,z₀,_,_,hu,hz,det⟩:=det0
 rw[show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[unC] at det
 obtain ⟨eo,et,_⟩:=det
 have ex63:=uAHV r pr
 refine uDkJ (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r35;omega
 .clear * - hh;omega
 .clear * - r5;omega
 .clear * - r5;omega
 .clear * - ;omega
 .clear * - ;omega
 .clear * - r9;omega
 .clear * - r10 r8;omega
 .clear * - r11;omega
 .clear * - r15 r18;omega
 .clear * - r18 r44 r6 r7;omega
 .clear * - r27;omega
 .clear * - r17;omega
 .clear * - r45;omega
 .clear * - r38;omega
 .clear * - r39;omega
 .clear * - r24;omega
 .clear * - r18 r23 r44 r6 r7 r9;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - r0 r3 r33;omega
 .clear * - r0 r11 r3 r40 r9;omega
 .clear * - r18 r25 r43;omega
 .clear * - r18 r19 r41 r43 r8;omega
 .clear * - r8 tr;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - ey;omega
 .clear * - pa;omega
 .clear * - ex ey je op we;omega
 .clear * - ex ey je op we;omega
 .clear * - old62;omega
 .clear * - score62;omega
 .clear * - r0;omega
 .clear * - r3 r0;omega
 .clear * - r3 r0;omega
 .clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 .clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 .clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 .clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 .clear * - ex63;omega
 .clear * - r0;omega
 .clear * - r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionEight65
section UnitCompanionEightPlus66
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem uDkU {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (w:0<= H)
 (B:0<= 1-z)
 (y:0<= k+2*i-m)
 (v:0<= -l+2*s-o)
 (D:bZAK a i R m)
 (a4:bZq k a R H xr)
 (E:bZj k a R H xr)
 (b2:bZC7 k l s a d o z i H)
 (c5:bZHo k z xr)
 (old62:bZH3 k l s a d o z i b H R)
 (ubd:bZs b i)
 (plusnnI:0<= i):
 0<=7*k-5*l+1*s+2*a+3*d-5*o-4*z+26*i-8*b+1*R+4*H:=by
 by_contra! bad62
 obtain ubd|ubd:=ubd
 .obtain c5|c5:=c5
  .linarith only[B,a4,b2,bad62,c5,ubd,plusnnI,v,w]
  .linarith only[D,E,bad62,c5,old62,v,y]
 .linarith only[B,bad62,old62,ubd,v,w]
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uBCh (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eight k l s a d o i b yy P R H T v):
 0<=7*k-5*l+1*s+2*a+3*d-5*o-4*(a%2)+26*i-8*b+1*R+4*H:=by
 have old62:=row_l r pr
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
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 refine uDkU (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r34;omega
 .clear * - ;omega
 .clear * - r11;omega
 .clear * - r45;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - pa;omega
 .clear * - ex ey je op we;omega
 .clear * - old62;omega
 .clear * - r3 r0;omega
 .clear * - r0;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionEightPlus66
section UnitCompanionEight67
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def bKC:=tree85 jP (fun i=>[jGt6,jGB5,jGIB,jGCn,jGAf,jGt7,jGt8,jGt9,jGIC,jGuA,jGuB,jGFe,jGuC,jGuD,jGuE,jGuF,jGuG,jGuH,jGVa,jGB6,jGVb,jGuI,jGuJ,jGMj,jGID,jGuK,jGuL,jGuM,jGuN,jGuO,jGuP,jGuQ,jGuR,jGuS,jGuT,jGuU,jGVc,jGVd,jGBC,jGVe,jGMk,jGVf,jGuV,jGuW,jGuX,jGuY,jGuZ,jGVg,jGua,jGAO,jGVh,jGuc,jGVi,jGFf,jGud,jGue,jGuf,jGMl,jGVj,jGub,jGug,jGIE,jGuh,jGIF,jGMm,jGVk,jGVl,jGVm,jGui,jGuj,jGuk,jGul,jGum,jGVn,jGMn,jGun,jGuo,jGup,jGuq,jGVo,jGur,jGMo,jGus,jGut,jGuu].getD i jGt6) (fun i=>[(wCU),((fun t=>jD (t%268435456) (t >>> 28))),(wWe),(wH9),(wEx),(wBb),(wBl),(wHm),(wI9),(wac),(wBB),(wHx),(wA),(wG1),(wKR),(wJu),(wVS),(wGM),(wQU),(wTs),(wJw),(wA0),(wNb),(wBq),(wQz),(wAT),(wGQ),(wHd),(wAa),(wC),(wFk),(wAc),(wBI),(wND),(wDh),(wB1),(wEB),(wQu),(wSA),(wYI),(wQw),(wTd),(wDw),(wEf),(wAW),(wMo),(wBw),(wVe),(wK5),(wHH),(wBx),(wKG),(wF0),(wJH),(wCM),(wBW),(wE8),(wax),(wHD),(wPp),(wAo),(wNV),(wNa),(wIT),(wJP),(wSM),(wVU),(wDP),(wGt),(wag),(wPv),(wHb),(wQv),(wFy),(wVA),(wB6),(wMp),(wDr),(wJD),(waD),(wDz),(wTn),(wSC),(wPg),(wPh),(wR3),(wEW),(wNY),(wQX),(wHZ),(waU),(wS4),(wLp),(wBf),(wPQ),(wMS),(wDC),(wEl),(wHA),(wAt),(wXM),(wQp),(wFC),(wMe),(wGP),(wTH),(wZU),(wFN),(wDp),(waw),(wNH),(wAX),(wB8),(wQ0),(wAD),(wLZ),(wSF),(wX3),(wTG),(wJF),(wZt),(wPa),(wQ1),(wLu),(wGa),(wIq),(wJN),(wPH),(wPK),(wCN),(wEU),(wIQ),(waI),(wQi),(wRo),(wKF),(wKn),(wIm),(wR1),(wXq),(wLe),(wUw),(wCT),(wZu),(wA8),(wXb),(wBu),(wVJ),(wBy),(wE1),(wH1),(wJs),(wA5),(wRs),(wCu),(wKL)].getD i (wCU)) (wCU) 6 7 8
set_option maxHeartbeats 140000000 in
private theorem uDl0 {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz:ℤ}
 (d4:0<= b)
 (n:0<= -i+e)
 (a0:0<= 1-e)
 (w:0<= H)
 (r:0<= 1-i-H)
 (c1:0<= -H+e)
 (a1:0<= a)
 (G:0<= a-z)
 (V:0<= z)
 (B:0<= 1-z)
 (d2:0<= m)
 (b6:bZAT o g m)
 (y:0<= k+2*i-m)
 (A:0<= -2*d+o)
 (b8:0<= 1+2*d-o)
 (a7:bZDN a d o i)
 (b4:0<= g)
 (a9:0<= yy)
 (v:0<= -l+2*s-o)
 (W:0<= k+3*i+T)
 (L:bZBl R e π₀)
 (N:bZAh T π₀)
 (u:bZEO a i π₀ e m d o)
 (U:bZBx l i o g m)
 (b1:bZm l i m)
 (D:bZAK a i R m)
 (t:bZAI o g m a i R)
 (c:bZd b m k i)
 (a3:bZu b a k R)
 (S:bZG s yy R T g)
 (M:bZ7 a d o R g i e m)
 (P:bZD4 k a R H l o g)
 (a4:bZq k a R H xr)
 (E:bZj k a R H xr)
 (d0:bZl l a o R g yr)
 (c3:bZh l a o R g yr)
 (b2:bZC7 k l s a d o z i H)
 (d7:bZEM k s a d z i b yy R H)
 (c9:bZF0 k l s a d o z i b yy R H)
 (K:bZIZ k l s a d o i b yy R H)
 (I:bZK0 R T)
 (c0:bZH i)
 (b3:bZFu yr)
 (a5:bZH d)
 (c8:bZHF k b xr)
 (c5:bZHo k z xr)
 (old62:bZH3 k l s a d o z i b H R)
 (score62:bZGQ k l a d o z i b R H)
 (ubc:bZC a e i m k z)
 (ud9:0<= 1+o)
 (ucp:bZDV e o d g)
 (ubW:bZBY o d)
 (ub3:0<= 1-i)
 (ubn:0<= 1-b)
 (ubd:bZs b i)
 (uCrr:bZS R)
 (ujx:bZn s)
 (ucA:bZJG xr)
 (ufy:bZHM g xr)
 (pluse63:bZJD k l s a d o z i b R H)
 (pluse65:0<= 4*k-2*l-s+2*a-3*d-5*z+17*i-8*b+R+H)
 (plusintz:bZBZ z)
 (plusnnI:0<= i)
 (uce:bZAd a z)
 (plussu:0<= s):
 0<=15*k-3*l-13*s+5*a+13*d-7*o-3*z+50*i-24*b+13*yy+3*R+23*H:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebV k l s a d o z i b yy R H T g e m π₀ xr yr uu zz)
   jFp
  (jP 58 (jP 44 (jP 45 (wCU 0x904905a2162400) (jP 51 (jP 42 (bKC 0x366e2852475062aa01f70c588064eef7c810662ba3b180a57a72fe64c62cc5707940856acc328a12c6055f01eb59016407f274ea82e58b0f8a2e2c7f99e179011780cfc15604781140a850270ec5ce4fde504eea79e6c858410efe851bab5c057180ca8e938bfd92aac8e0abc220ded3f7e87a87e01833bc6cd85b32248eb261cd84c5416282383f5b091a48cc8ed2d04d87ec08a223013583d0be0d505be9b69b6055808f89ba9c1fa9c4037c562053d429b71f0c68817701053100fc07b66ccc859179c9c0a1606ce5518c2c1c3fd936317b4dc0ce1a7262c19857068c971580d5a93a464ee2ff71ae14534c853f8001957008230686403cff66b51236582b12f780ec49968f1f15f8778383fef20c5ff141a1fb4170a35540cd9764bc710aa722f0b006a584c5d01e0902a0f999f06e13784b91029563846054f070b32f8257e204603017818411ccf865c59bf8d3df06e460a783c2fe2b80f6ac90c203c78a16c0fd41aa6bc80425067811bf0102d442f395f11b8bdc2267991c13f5851bea4e9f44809e5225a7809510543069827c08e21d39f9caf93956ca40e0cfb27fa1a84700d05c124e71bf818a03a80481fd65ce9d0a623f194058d8c126c1098b300df45a393f88b2008c05ac04b869289b2eeb87c0dca647e269070f9b83de0883b02368a8e4fec5a002382a6069b136546dc3905f44059b8084ef004d817624181ce1739d2fc604240603e06bc0bb662fa1c827d3158a64bd80633cb582d9892119c727ffc22648700f8058c06ce5f170e40f989ea96c35ac0321c0536ae727c5c53cdd5e3c3815785605d2c097b4fb1a403390c28c1d1a90f6dce67c7f2156a714c0abc05152383901e2f) (jP 43 (jD 1475728 0x575e1831df8cc241e26e2eba2f10e8ba280605f1cbf83336fb176839f820f82af) (jP 56 (wJu 0x3d7fc047c98621f218d819f495458b25e00e2b6391e24307a6733f0a702af) (jP 40 (bKC 0x293cdc641015f221cf201843bdd82ea296727cecbbcf4da247053e1810f74ebf7e70e1c3816b66c3d7299c4ff146b001b04083b750121e854b0300ce43227c3a39bfb1542901bc06e96020c0520bfd8703ff93b14539643c4b05049cd09567870b92429579c1f937215f01f728635c0ae0a9f4957056fe8923dd62c188e46b81d0710fc048efa6205b0ca08c8f182cd581f408874ab87c5e1233393f233191994cc2cb057498c0299c1dffc12c5fac58316cd858818f4781a0a1ce8d25809a04ddeff383f8cbb451c0fc16c1b3a5202ce1e792c58431ce0ddcc2e342c43f2c60157704d80b2e87b11ebc3c0383f9345fc1cf318c063f0cdf906161146f89880b602a0eecc222841a040c0bc7ad4be22229c1ff3042b79926317c1158080b044ca898c445b09e23cb42e5c707ee6f7fa407f4151aeb160cb780a7058361f02642cf0ac108132258f91c6f94d981b02e6339b2b07233db369e2178e97382b8232b3942c96809b810bf6d3822d338df2b088c324f985fe1af3113e155992d161386383618846c2582243ec093e09b81cce46b120b876ae127f38df2518f7d12e013faddfc34fe49f584b17ee1c38702d9c42ec2b046558a16136042fb6982a1671be5427671927985fc35c02575a2781564aa1761205bcc42d85411bbb088a134021782aceb52f8888a71be56f3049cc0bf0d60202d622700e64a445b00c32c90a603c522508ac58d042208c83d94025a1216c2d54b22a5167763af2c08a91d6c91454a71bebb03013a01cb60b44c085bac77f1a2a438a96c0380b263200fe4d042e9d3c52c56f835493e7fc4f015c0cf931ea799c7fa3cb78d587e74b1c1e71461f8b0802bdb360e8d10100765299d4680a0d509618859a2b035b9cafba767e14b759570b7f22ab07e29c321183cddbc1344c58984c3005994d03860388822c04e37a910905600813d81bf062f7cbdcc0016f016049314c07ccdb16a0b9b05347622f62776c0ccc2417c1fc01fe02b9c6245ece37fd4180180b960787039b974379d17bb0ae27dd3a1442c6048673594f60c026c0a719ace9ff88532b007e10d821e023a987d0ec4bac5887483e408c1bb8266d3a1f49770a6ce12d84e5d35dc72bebb1b76298402a784bbe0a9facbbe6bbac2808f6e22ec7e093b9cf7c82121dc0c572403a884ce37df06310c7cab8047e10ff0399ada9cc213612c438542253) (bKC 0x1d3a68f0826415b84c0b1419e9ecca3d780a12401004708640ca4753f3d01bdc18b2d281b19e84526e2178b160a57cbcc2561417d6f18e168bb820c2dd403068c3e3a763fec32fe92fb7180b78804bc5e5a9f045192273b9866c0ea70478137d31e03388b74e37e3cdcb0e7c99b038f88ec336584924e051cc67c120a1ce5301849f859e3190af393fd98b00be19826f4b7c0cf151a0f08fa2dfe623c0a960802fc90138201bc9cffd8c2070496a71e85e45c220f))))) (jP 30 (jP 55 (jP 41 (bKC 0x3872a1b214a1b0060cf5170aed9982a209a89cf84f10e22770b5ca0fc757e0201a7868c0d3f5638d6ab80b42c788803ebb6cc337138a69507c310e2660d40288e87c83c673e80201338a67c083e95af3107dc4528ed3f7ea3c5b4ea1610e8081ec474643bfdb164d09190e5ff1dda297907b1c4501c18eed44dde01cb58f13407e0c1816a287b80b076e02983402bc1ef62a6dd4fe9b1710abb06f6e5cd4041983c3c01e4fa0c919675c005c6f688babb49cbfd4cb691324066166d447188f40240b1e1f00f15f6c6787b8c754c020f10d338510f8a778e77f4c8a1fc8299a200e069f0a11980d33a58f8663da13c9fe4c89ed3310cbd17467b70971813ac2b4e93730ab1cdfee784dcc4a40305160bb9b9f42114f26e035c59dd011f00fd735d04e284d71257a427695e73bc6bc23f42ee0ab80b39c788203cc07b226f806998878479f0930078d1a4d77291cf672fe9f43912b071ac06e23223ca824812b01b3917f808b963c5b01e0974ea98b6d930d3a3c951bc10c0887046f8118085e14791f31cef88db09fc55ce046f546ff44628eb0923909122183b8a4966c46b71214c843801c38686e0a35b9cbf9adb85b8fd53ac2977f58a8f991adec03d6b202b80f08ac584520cdda2be25a13085385238073bd01dc6214e066638bf1120f1700c078c038d570282dea44e390a7b09e4fedc047c7da7b375d8b0b3c255e38a05318eb0c5e22747f09e0c2796301d3ca5ae0a7c062123c4b01e27) (bKC 0x3264a1eaa3410ae15ad3c113f864688dda0aa3c621b809354727e8cc0a6bf1a8f96ae6f4283017f1009788959a6cf28814a82e82b9c42b0d58eaa320c09df5393e851b134652cc6550c35735859cb422a340bf8a473db036d198c856066f7851bda2608e146d539cfc70bf5bf2272b37c90ae0abc062523c4401ffbf43d43f00c19da366cb16195760c180c2e9d301ff2f72705160d9cac4a630c69c4fbfca732f2351b833b600b786a71d72e9a644ce60c72c28e05ff113711d215f9c2f8705f388e92d5c7e834bea71e14e24b584737e5dbc4c393fcd9f89603cdb899962b460974f7b43ac056547c0fa389f2857de1fa1dd4159033225cb8746bcb20515f32139b86787a8c74ac020f10d738510f8a77943fc70ffae5100e069f0cd73a58f8450b4063da13c9fba744147f425986cc5a0d8103edb8bfea7a54d82cc3be036a0186c1c1a00fb80ffa43d82a5f08e0bfe449c5b0109d939c5f8e24ad2234bf23c0e3c5f781bf100d38cf95c86b019c4661770b88ac010adcecfe4d72e1bfd85867d70ad69e089fc323446ed0551e310f35471bc0454660535f8d47cb5737a14180bf8804bfc6cea9fa3a35eadc9e957dfc6eeb2aaa52e3389e26b88544573ea46e6fbfcbcce7a6116ae05fc06a52445401e55fdfaa366c3d394ce27d207c80d69b048cbae15db3305441001d207887113b84da51b7e757e02151978e169f8ed57016858e0fc07ac582bed99e0d660a283afc24421443e2b3412e15173b86211c6fc42600e1159e0884ac7c2d3fc6b58110ac2998f56db218ad3be230144310d70907442b0e238df2b277ae4003c4a31e2d3e320e061610cc395db0cc141c16e0c8002443a49416001c1f93426d8305e0401c802050780b295cf84d3f2400b0985fdb036d198c856066f7851bda2608e146d539cfc703f5bf6272b37c90ae0abc062523c4401f51a085d3a397181078120da3a5ca9701a033c59829712e39df347a79660530772a0fd0f0bbac58ddb05c129c1fbc76a84cf02e1c70bc4b2f8b3c1c6facfcd0c014a72a3e0a9e050e5663855b079e2c2816f6cd8930f3820092673548c826011d8b7248316638df30c380ec184b4404dc2d291958412ce0d975004d1ee11904c023b16e0a5a856c398e37cc30e0a103329101370bbe46560fcb3992c29c131b0ca25a89c93388ca707e4b21fcf972181e0f800511ce65b07457ce28a2a3f12c1a87d0733c5183a0e58e27cb10ab3c9675c030d4c8061f43a2aee9d0f142d81fa8354d790084a0cf048160267a485e727e2373ea7ca8e09fac1ee0237d49d3e89013ca412c9e091041486069848e02d85c3fc727f31e7e40807053ec4ff43705f1e28d6987e2540051e727001c3e1a0c021ace77e8513cf1e903294e0950604bcb36afa0354b202680f2a934a253)) (jD 2422160 0x161980b42d1469e3083b00740886f4c501158689f965c4dc055691cff9a55513b9971f84b14d71019f44d703bfe)) (bKC 0x2964c9e91ca78a387f71468b0ed478163ff4162c32ba742d90c52be78c370325e51833426ee24fa70fea8485cc77cd4853054484039cce2c211873a9740ae9d0f01ff45ef48597017833c226abbe4a4ce1f97896fb6681c7aaf8ae984ba690097c0ef88c7dd62ce03fe6bdc48a4a15c07fc6f554f253e70fd7129f63ae04bd6f169fa25204bda5016f110f79d4b640c5af1c184ca0885c462103064603d026ee2ca1c6f90b9e09ca52115badcc6ca58451be5d2694796c85286c01833d474e8dd20361e22c180c03390822c008991c6fac3d93005202ba98041f4363ceb09271100474a35f283e00098961d4c3e9810b80c8054c193e1334e67e59de6fd014058f10807e0c1806035c33385422c00eef69182481c8428936f4927c4f9ce6709c924f716090ae24d7053c06a8e404e01e9f68ce1c7c065f3b140a58dede9478e67d45c7d2e28984c6e2cc811c051fc11ceac6bc231371bda7e0070867c08e672cb00ef9ab3c445e6ce2e71c7fc018badcb006370099f83d94cde1205ba6490583a5a192fe02d5d0978a49d81cd10e5004d4283a39df97c897c323dc297f8241b525ef09877ea7074e8ee890569a80e01a06719e866c4f6029b9c6f95d80bfc91c51600d6849811eea7a0203f4473ae6d08f01dc936803fe80366867d99a9ad797018e5e202041c05f794c7e053808314887e03ff7e348a35a3040eaec0d02203905d9601e308620004a414590255d13b8c703eaba968102abbc1d675455cf00e62c88b003d6f00b84f809100bcc33c5012f4ff2901e2c748b1d885e703f58a29238cb2d230b7b42f160426cc14fc08316405901e39)))) (jP 45 (jP 54 (bKC 0x1e54f59a964c8b90ae9d3020f98de0819c8cd86cf3ce4783d7377401085edbd44c0bf807124807003d62c40b01ff8b0c1081aeeb2cc28b38de9b3b39740af5a0a975b01bd520300b787493cfa79269457215d3acc4087b2609e49400220a78547c4566a8070c2387f237321fadf007cd480029fd10523ac5881138991f86ad1ba48a07c3d840845a618cc4bcce379169ca5c1000828c75f20207b49016f1211f9f4f2e9d183a068ee3ffeda891c47a72220f5e32fdefd5e3a2387e4d1b463e47efabd8a3d6d001ebc0ef80d42490a603d62ccd8494fc41ed51260bdb095c96f6c2703e118e17b722b1785ed8e37cf687671c559c67600fb733db8cf6d61591b996d15ca4a3d04d785e84b92c138e2c173c3125ba22dfe1092d9c6fa4b0d53b621ccf943006058c0b5f30855e692cb0105ac98ca03e66c8db6c22b4a038484dd79e29643832d3f2b9ce379e38de34e73654791c27d4630601b0142760eafdaf3c05bc08312486101f261199c2c3586e08cc22a9ce9702e7d998f391fc686e87121fcb9700a0099ccf7ba21a2f74e8985b5de28c70097005303ce215cc50f3709470ff51abf41ce1017743744eb162b0b47e0341830848b830b3584842be23f985159c3fc6316987d7d1f2120f5a40083cd06b09249ce1417a48432e40b4075c0238c63431e12cce1fd57110635fd0498a65e4041cd2584243ee150fa24228b94134075c19f87329c70ca387f8ec46c8d7f420a24cc41cd2ac1f837138a90f86ad189d3903c2fdc473db78e02ce2fb7b91909a99c206947620781df1010b953ea3c108ec2a60a68e0c28a4e0859c436b98a4129074a7399fdafd1361539628f00d42c809403ea2e15842478320a80919c886213b08b58808b006733ef7e9460d12f18d697016758f10407ac5857c22077833c1acc21a4b8842443e2b341110e203c574de188471bf1087035d2bd022b3d78f8cb58110ac2aa0f78e26d57001a48ec255a14af61bc09775c26dc2d421de3438e78b788e37caf8e445ed56d659aed1220378016f01ec49318007d71725c0548cc2e30bf193b144384e3e2b98cec71bd3a4f6ce03c016878eb64f79d80b788e81d0b428358230259bd00d9c42fd550ce67effa1708d2cd7805196343501e3b) (jP 26 (jP 23 (bKC 0x3364c94162c20ae7bc23b930ca361588b24d996410238870e47a8db2c05cfcd93e91996d0164816f1154fbc74ea31058c5ff98e457d831d3a7a847e712174e37ced2382288aee01bb911084c91db8071e5a6076584e52e914e95f5e9fdf9c3183adf023c70c43c420f20715ede17c38df3078e306cbf496fd28df1d30883e07cb09ea5ff1023cca3e02356ca2325c81b1988a6ca46610028ef391fcc719f4893c09024584148ee9d4b5fa219a0000662c117cb06723f41af8e3c8524d28dca8b86045d62c65afe6b19304cf0962aacf30e37d4a37c880038e490fcc26422c09960e013996bfa24b302101ae2c83b097e58385a38dfa86db1abc85379bca900cb07447c7cb2ab94066ab8c960467f131c4c002c4165838df2668ca46399b92107e7c523812c584651e9d26a66b54a0e9d2c58956cd888828d7fd092ba0dd3038e6141e43dfc3d0e57c8111f654c41ca71c2eb8e903a58422cfeb20fd03185865d7aa3cb054fc1780a1c1101742901c6f25f64b40b8557ea9c2d5e9aa02de252874621ab00224637f0ba5035f40d91ee939ff3ee59443ca6be1b9e313f70e53fa25228d74e996bf8a05c612c0c019c0a732acb2f391f60d56219949229046ea41f4384eeb160d971fde2c1a61272e984e1c9d024b65b9e1a638df741b0313d148a88a7b3184403a6b08c6ff96bfc4909d2d204d01d7046192e255cb2f8651c6f9a1b462cc524c49988399258412ce88463f890817c26304f994cabe1e38df291b1887ca5a266179bac1aa6f46ba74b16132ddfd0e2a604678503836f80715e196079c8f9691bc310c529a57a0713217604cb08861c5b112e30f7f2100c1e22e08192ae0b21d05d0c3e0c1071be4e68e0810ce659004403b0827156c2f2810458564ce8912cbf260043cce0a580a29bcb91c8f91466f1485c0593322c970cd2f9f88931abe919c02e1e67f0401d0010cede723fcc0caae2ab8b120492e06798557e8868bea5e9ef60893a21062e66ac380fc1391f3146d5893329da131e641dc374ae3d) (bKC 0x283cc992a3a74b16255b363440469fe2802997606b5a6d0ddf0a2a71bf7068aa060a12ee01670aba3500b16104b3ab45eeb80601a9de14df2081055c6d2e126f38df11f1937a0685c410e489b8137c31fe0041565c4b3afcbbf820824d902ef03406788ce6b8100ade743edf3cc13faa0e692c1b82f12ecb6d8594189a6cc7fcc2a1adc010cb045f1c43cc3215d042abe364519c8fb67450d6ea4e578adc052857020b59117807a76a5b4f00138605ac0c27a2116718b0004260391f33a7e7e41411af7f308addc3e56ee9d2c58956cdb060c0611391d99df81ffec381e073e1c8f5b8601cff51e276dc7a4501cb8f90221f6016f104d39977fc205008203381bd0b00e15b860395f407906c3aca6f0bb920b06e79c5971fcc62f60d37037e68c57bc090e3fcd0e30c9b09267fca4dc2ac80e0a303658422ce65df4dd90102961b30217a0581fc05e06308d8e37fb8e6493eea660a85181025ac211bf1b620055502457016802a2a4e908a60e27b09ec72be7b0fee495c91e84f87804014e5701a959113407aa52ed6db0b5062d3667fcc5435b80432c22f8ee5742155f364519c8f6ce71e61ca1ade9395e56e0528405fc082d2445c01f116a1ca2c040d2f05c684305f41fa0bb067854bce87ca0a57946ffa1babf4cba75c2e47bc686bcd25215aa037e17821015949c8fdf0c81b3c92aa0881390ab2e1f2b72b9707f98fc70d0a9cf0c77c5a510620b5436e79c8f9fc3189a9cf4cac04778970141d711d47a85d3a65afe8932e099c0f70e41404ab2c1ce47e01aad04926ca3388812d70dc17b66ca52a5baf783085a7335062f008011424412d1d391fa40e20a100be0c1830d0570f957b76c5c44f39c3c0a7e12470f4845e2dcf9c8fba8696e98a3b1c1d57010854eb87ea9d4235)) (bKC 0x173c6cd9d3a58b16b9865cbf9c735f038ce7883d0a8b8a90b8dfceb1e3d14d32c4e90608ce2486b038b004918484801f51738306030bb89798d39fca7f061d2b480ec2f4c6a1e92e0c80e77f3c98a633147615fe5cae0548e26c44521600c4b090ac03c712b1a5fd292b60e6783379a758690ed387638dfc7b1d19148b149b14a37cb711a22cb0049584c4e01ff12ac6b3fa4f15b81d9f825bd9cbe1c4395fe2053ee2ad0af4e8a02b9c34420390c1c0dc58028ec262880f58a9542a9769ef8c1244ea2105cf879c49cb0cc07802e47fb41ce5a3f91f3003c3415c028ec202300f7d8955575c2453aecd01c1ca6681f95619bddc6fe6371cdee8be9d1bd8beef00f437eae018861013807d66cd9d3a58b16acbdfd2e5703b38b6255cbf70f0e57f7147ce9b82ce1b3805e3581c581c2df58a94ac42c648b2a26b87a3b8335cca9e55a3391f3991c59a0c94253ec18f022ff4059963c4501f596d3ef0c862a3d10c153e6af8ab16723f040ebe42b819d98630aa6012c241ae202d74da982cd3af68b7032045505f3ee67f265334dc6175f01c0d72e012660e0ec07d65da7df3227f1d44314a9c95672eb6dc8ff683ab3a2562196bb38c31078c20f700b3b0789003f26454bd3de60671f1088cf0e217e0b01df2723e498ff0f17256962110770e167d4825cf7bd30224e23873328095c64a62560ca0ecf4e67d5864de4721127bc94c4c5710ca3ba74b1665d7f28419ca981dc199c18b9ac72deee47fd87638f2125714664ce2343340996082b1c7c4c31a37f29058340bd60e67e0d33a22439578758e37f2411eb0726b27f0541764adc42b7186ec1acb0059d8505b01ea912cbf260043cce0a580a29bcb91c8f91466f1c84c0593322c970cd2fa853237))) (jP 54 (wCU 0x904105a216206c) (jP 26 (jP 40 (bKC 0x1e2ea8e9d0e5daf12420ccbc133c0a78c1218f0e638df20c6dfa0b02a05307725900cf29ab88259d62c6eb67e5edbc538284cc608301a3c137ec4af09339c6fa018e87d0bc01ed0cf2f38069e56606358493aee5e6f1482939a019e091cb90ae00c247c2339c6fa063c7d2368665e4041fa1eb17c9920e5a7bf04f4230969b085a28052abcccb884df94220cac72fe5234f747c80e08b45bc5d1888badc07256445601ee9d335b36e5d4f26831399f033e0b96ff9c8fe4349c64b91600921d98678497189770ed13f2fd7934189ccf83ff05cb7fce47ccb1cae325c8b00950ecc33c24b8c4bb87889d8ad54ce4c8e9d34562c72ed79da6136267c2b820964d9c6fa9637cc7c790b02a38cf16612e013760f0ab8cbbfcc8c604406b93884f849e71be5f1c3c6af22802f6e006f2c80cb07257dcb54f35a64f041806bc4cc62e01b1278e37ca58cc78e979521dbc52604f583d56ee174e9935162c6eb64f2fbbc498454b9609b01d7833fb1c78658e37cd98e878f3885c023a14e620f34b584361e4b67c98010f338296029791c8f91466f1c84100d072664592e1925f6aa65d3ac991a2b99ac94caead9b26458b1cba9e6e4cb2133e12e52f0ac8e37d631c7621a071e4160243b3852c22e059583f60e3976bd132cb099f1660906883c2b8e37e10d871a3e42c0a8e33c4484b805ac1f037396b5e6b4c9609700ffbe58e37ca58cf788b812fc82c05405f31b804bcd2d60f95b93532d9b2c582bbc034876241141f84b098464868523a7f3c32b650ca44ac18aff4b97a42e83407f03320c22e71be034f17150180136a584bc9560cd37e5dde832d6133c12f635c2b1c6ffc36789e2940b01334ce1b86b016b07047cae5ff1de0d885b9ccd7062fc02197477391fa4c38838a2b143d02203a0f060f0d075c06296404c01ec565c0f4f38cf029e0b0087526e723e2b8d47428028807768ce270ad70dd7bd6a8b166f2f10ef17834f08465f2c270f9084689af879638df9486a1f40bc06800f700a7ecc784810f96b09c23c5cbebf15a12f2e00537c584140e8b9e120671becc37c684605b06d97cc04de532040584637f2f1e2a0b19e133839d8461f1c6fa48e1d040600a05964e03337ac1aaef6099703d0f38cf02be02c0fca4dce47eb0d4740a0500666e6296b866b9d7a59) (bKC 0x2a2c582bd6d3f869b99c220f88dc765d19a21e073f90a4626020b0e38e5f9b67812220fc6e8fd1e84cba302de03509262d00f6cd9d3a782cb8fe7396428a301374660fa11ce1484e37e30de22b12726601c70ade0383216c2116752bfbe21d04fa5a5e21081108c8d22aa30944979c6fa16c3a443a86174e7a0a9c33200c81a5f613593b977f9987907f0ae07fc46733c39b87e38df487f20623fd52f0ba4090feb078c7dd2e5628141211)) (jP 40 (bKC 0x326474e9a23973bd029a5c07fc2bc0c60cb219f391f4a1fb0e5f20b00f1c978a5b41c9af70d6a8e9d6e5edbbc5c1a709c4e57f02578c85d195e723e621a5b8c91c82e04b0253e1c72b1c2217d09037db97b6ef0b82a708e27387831e1c2c8caf391f188696e3918817012c0d3cc63850b684426ed55ce9d366d4b8fcc87a6c1d3044b759c8f8079888052624da93615d80e628ae1aa5f76b15b362971f990f9b826e0896eb391f00f31100a4da9b0aec07314570c99bf2d6bced3ccf83ff8170731d2f94b195741605401ff68cf0997013712eb876cbd8ad574e992c16aba743cbcf3d3623c5c6e7832f1336361bdc8fe7a1db9c73c7245c0ee0152f173cae784e36a02d0c222680f12f2fa643c434ce1944b06bcdc8fea0ecf1cd64880e40a2dbc84ab501056100f807b553227) (bKC 0x173ca8b958b1d3a7cbd5d35bf7e416885891aa07e03803e0c181b3630b958a24d6488ee1072ff0b04b0bd807b40e367248d6413578fc44707eeeb1393e256079af935883319cd3e73e2c1d1fb893d3e918de3100b7850d5c999dcc3220ad8087de3a6340f252f8d6dc5cc707fbd156b04a015fc056eb721b9684328ee9d2e5e69e70e9726879b9323810585d783de9c6ff850f1169a900e9ccadc0cdc243c311c0935600b4b090a403de2e902d4152f4f7b0120d311e21113a1364401771399f01683ac63196ba012558e0e807ac58e9d3e5eabd74e9b36cd83060308cbdfe9395607338ab2af7049ae5ff5f966717e06e6f604ce25c32c0b16076d3c4858cc28710743f0926c08581868f9320f1562c7e07fe308d9f0cc03ad53f82839ff8bc245c9870afe088570061b078cfc9a99cbc5e972b81ccedbdc3c395fce22d8b50346c6e099c333802f1ac0e2c010461110007b958af15e814b241)))))) (jP 45 (jP 26 (jP 23 (bKC 0x363e74ea864c8b16732e6ce313c902516b035d986cb03ca0759115b08131d1fd55d299914a82aff2f2e0358b090ebcca5cc7c69cdd68274f0a96c452d3098c19608e855a39df631a44c68251854b62e708e0e0ad584c74f1158b11a2020c9df308370220aa82e6b009ed1121c6cce87c81699d22d840b0853e0115806216404901f1a5d6b9b9460545583e5f01e7a30c3b670ab0e57d28342f4d59060e1af09cc242302b2c238df18b7f30ce002c1b5013a387ae743e669e4099c8c0160adcfa661b145a114bfe99c68781a661e1012bd5ca391fc23368d30b0b0b9481ee02d0b1c1f80f84d4a0e9d2c5965c7e302df20d370c701103c04461871dafcbe8840a6e24c1230392c1c1af6cdbcbbfe2884d9442899019f119e6bc02c2efc2429c6fee1ec5c608e540e185c618042d84572e9d668fd01b85222919901c3be17398ee042b85a806192930ec7c33e3fe1ef86b16852302de2538f25d5852314b040040c44098471cc6723e22b0415c1094a385df18170dd9fc0522fd74ea0ab161cbbfd092bc859f0dc03184ce2ab973e1c8e57f16849b7c0b3cb7032b0720bf2d7f4a166042035c5907612fcb070b472bedb414daa04de54806583605e396bfd3e2db04301af166244e567c2d8e57e5f41f6de0137ca980dac1c2cf7eba74b160b2e3f93306b949834dc28c09424d65ce391f4c1cd6844459ca41429b88c855c04cb088e1c5cb8ff236e1f054d0d37889b912f869847fc53471bf4c39f6827626dea50a14de2ce124704d584d6ff013aefe46613e767845c0964df2b39c8f8c8f7d0c6267529059ca9770d9bbbf5f2205025b40365366c06f48875a63b0e61e723e761e5fd11e6bb8f3eb80c42c707e03ea3a74df44052d1009b531c6302d002d7e22d1c814838187ac19c8fe061d206819c2884c718ca00ae259df58b09ffa266b254ce263d8b3e18518a7889c570be1c21297cb788384f86395f82f1d031edb64c00fc3c5abb807c35808b56446101ee8d131249711283967c027ad31103f87e185b8c596bf0be11cafab7da0507da76411f0f29af00f82c03d6b222c00f73ca50acb149744b896db0bb6123f0d3262fcca2db0e57c7f705c5ecca136dd9b6016f119b7b162f2e29e67180628f2232746733dae14f49459c0ef807124706603f6b68010eec36272aa42e2013ccddc18f64e47fb83847a1d023bba89767327dc062163c4601e43) (bKC 0x363e74ea864c8d9b2c585ae3f03ff78d3712140c14102f0e07399e20de798d018537157ce705e02de1ebe7997dfd0c28851c0e240cdd80685ff848538df643d0357d2395038671030176010b610cb3c455b7020f20c4ee29bc89bb551b27391e68e71d03101a1a85378c7f0a62fa02fe1ebdfacb165805f1f81fdd247a9b8c3cc899463a5c6015a4f46011912a6f1331a23a02d809314888803db36935e1df41a62a2b923775822be3763e678f2471bd523d68cd7f22f537bc5f3209c14f41c9016f135eba7a59f073524610a3ec0d00382307888cd9426f97d8395fd414e03c5e7206af845cb8578f8c7ed83d8b00e4ac90b403dd6a4080349420d728364740104454221c6fcc718695903fc71bc043c462c02584079f6a42b5e07fe447026e2dd51014e783b629a008fd8ac28d2f832016e1bbc75a2d80c00451593004ef8048093b4e30f75ce87cd84c35e2be42312385ad70f4a7a661bc52c55fd193b0e15c0458480a11cefac1c24386f60adc5205dae1a3bf84ba7541b3658b0d8a78b0fc7cb68945980b5c24dc1b0c98ef7e87a09085c384d280708d12d83d65f32fbfa44510a381c4819bb00d0bff090a71be458f434721506070ce20602ec0216c2196780c1d73df997eb26c8bc33570b32e44dfb5ae3999ce47b16c5949aba1d6198be78b80bf88adbc5e041eb4c4ef14df226f16b2558e6bce47d3b03480e8380a6f8c7f81d8a3c05fc05a12404801f05152dd7bc30938e66a1200115090712312d1d391f401a3147c3500241cb0570f40fbf52d102e1a9a803f444308dc8c1ecce47d83d7a115d5c2b76e2f)) (bKC 0x363e74ea82c59b5895c9f07fea7d79056b99e51a635232acec7ddafdef023ec8723d156c29f059e028e8202480f6cda337a97408b6c294343e457ff615e5205299455188d47081e398107887f849c6fe3e547202e8c7a81b7e387677a0261091ffb5803dac263580f8a9962245f63509236c9e0350bc5517d31483970540311468cf1d4d9116e52153c2727fc2f51cedae89389a1bd0ee229b22422fa760116b090de03e1a91458a8fd121b180c2c39004fc30088a391f8060836003038a0341abef84ba754162c50b14b6ff07fe6e2b90285264ba3e8681f338eadaed7e07c08fb21ad3a169c1b882cf016741013007b66d195cb94fb60e8c84c725f06bc1b18d47025ce09701a80bb4763fb3fa36e0f9c1c0b80362084ec016861214807c56030538a58abfa32761c2b808b0da1422c9ce47d60e121c356056e2b5a0d5dfbf50f4c07a1acd0ea06b2217e168860eaf9c8f983b1e8824d6805156383701e21)) (jP 42 (jP 41 (jD 1746319 0x206c9a2007e1925602625ec2187d6037216abb094c2c7638bf928c5ea4492b82f51053f) (jP 44 (bKC 0x392e6cd84e65df17d94321bc00ce7bdb082810e31486c7ce47e9cdbb07c4e6b63d65c3d55e440f897c5a220361234e043ededc084580114a68184b9f9c9fa66e0a63d82e78634f7531e3531ee0352b222b00f92a2079b2e2d1101b091a7021f6f6e0422c008a5340c25cfce4fc8d303e56c173c31a7c94c7b80d4ac80a203e8485f3a743c50b61401d331e404250678281604cf4a179c9fa37b51c1a103dc08df41a98674fa223f7deec10874852ec12384d3020e1e0743ce4ffb30501704ef04e4f60bbfd0e8abc75d3a78a16c1fa874cc790109419e0a058133d285e727e8ded4705fac1ee046fa0d4c33a7d115fbb78ef0843a42976091c26981070f03a1e727fd98280b82ef82727b05dfe87655e3f90a922fd80115c6c20df50b07822e4c6be01f9397f2fd68e206fdc08ba95870f5ff406016404d01e15) (bKC 0x173ee14162c74e865afc0ad12e7c45f01160660bc12f40904ff08c0de3adf45925ea4b9b8583c2eef508b46cd9d3a98cd422e5628240ae9d32d7f22825d6a4c0670aac0df092cf31c9fb1d8509604c0c7a12a1c7964b87847db369a9cb48e09b4e0ce97e1df0113a63c727fc20b1f505803066a82fbc2edc7dab87aabd8a1135df014f04dfa0661ec04856c85091afce4fb80cbf4c87b0cf101ff0de17d058b1d3a3e5172c7f03ff9022f033f0ab04782282a14138ec5ced7a7783c0bcf6c8016f0fe13bd652d1b3674ea632d9497638b801a41d3f93e03f480b783507d8a0902ba74d6bf25009735240661550378494e26727ec6c05150804c18e84a0e3944ae1e05f6cda5bcbd1e4941a2733e15e06318b869f9c8fb135c032c071d35c1ce0fb0deae1dc1762ca680c24e408dcad8506e727e18d160e82b83f03df3a74965f920482d37806613d812a9559c9fa25882a02ac113420c3132896e1cc0779761e9f4df6052f095702274a71c9ff130b814025ae938e171e525f70e55fc75d3a1597c910240d3700c84f4094955393f446010a240aa0894208624a2570e5ff8e5e7f2660be399f097025959c723e64c1603707380dfa69039c596b8706be524b))) (jP 44 (jP 51 (bKC 0x1a082661eb84c0b141541ecca16f04c66401012609434e47e5232169a7a0e2cf633d084b5f93a75969e073958fc2cb82c0674d80212b9c8fe8122999b4e97123419057acb9b362bb2ebf836347175e17cd7121ab0e393e83041ca8aea3d075dc83e3402707017f1062f941096fc80069c5d53bc9f7108c14e4fa60706a5bd861f76168e7380bf87515e4ab160f2e37995a731499859f86f099515e2a60e638ff3dca63998399f2de066b07855ccb5f015c8b4e82460440d723c8ac7d1c7f9594ccd67379640658340ae2ad4fa096d67c285ca20581600812238feb7544e6b7937c02de19c4f78ab15a7012f227ce959ae070e123c4959d2f9e6591cd201e76bcfd0dd2b806848773a743021eb7a0440c019c8d70b5c4b02212dce47cbe2e98f235c148393564fa1d91f952523071698e18797642de12c228e07309cf9cbfba71ff1a99dddd0dd5fa54948c1c5a63861fcb22de158451c0e6173e72ff5b8ff8d4ceeee86cfbf856a4e9d0f32ebc0984ecc80e036019f6cbf391f24a02f205ae4ce29702f829c1de54e7e880add62c5624c88988611105f848c28e087380890ce3fc2961002304eb5c4c8760e5ffb66ccc6dcd25f81580ff6c1c27b38ff49852e378a502e04cd4b85ee4f2c1b82f068813f698687f8fe13b64d9c7e57a91264d80bf2cdf9805b85f11dc3870e05b01ff0658540ffaa63638fe62ae520582432f6960deb602de1843f7d3d301ffd310f1580ffcb5c90f39bef2941704c323c95a24b81bea87816f0e61b8a44a1158b0bee12e136a641a090e026fc6953020dc6538d0681098e37e1d043f2ac401ede19edca0d584975e41e206a8a24c627c2480c32500d009a327c158e47e6e36c6982f5c93f60e013b1fa9355d81c5d7393f60702f3aafbc15f806224605203dc3870e05a3e50be51e76f185e0cf842a2b4851461f9caff9c0f31b64c8f7a9780240b1e1f00f78a2c6d09471e80c5c067c228283c2b698f8e57de726c1a39ef1c0d5f7ce780fff0398cd7019e1485210af4ca7395f97812e33d956048f73f03566e45) (jP 56 (bKC 0x392452b419541fda62346655dcf764937e7b91d100a82a2c92683b2e737dccdc2667ec90cc16780f52478a403e96e160338600bd201fcbd1870616c2e8c2765b9cadce5dc0574ac00a7010628f0f407b870e1c0b47020f61ab80cf1241eaa37393e9d825e04bc960bc585e3f2073c348feb160ccb25a33a0ac0670a283c0d68742bc2e8e47e5d4502e7b097ab0691de6630b2ca67405d810384c009a87a743305d338ff8205eea3a0773e912f4583d82e332c968ce82b019c2403c0d686b4af0ba391f975140b9ec25eac1a4779cf01ff29fc6b819e2901ec5f62bd69f9caf97825e5634be5fc0e78691beb603ff63e4cb03393c3522ea4b004733c2097bb8261a814f85f19ff7e34980ffd8f932c0ce2407836a30272be453825e8a0b893414f86119c602ef92c408f9c89ec8f8e1fe1151928e2a4a1cc1ebc14fc04996343701e19) (bKC 0x296e74eb6649381102ba6d2b01800b5c56a329809cc485ce47e4c1c70257aa9c1453295f4410ee3b1f067a044c708ba74d9b3330e040603e0583018067164658010ae391f69b7052641870d8671dccc9bc080bc7f0ac30180338b256c723f507e06c92817052630c3e6c3723e33050409860160c0c03388cc20258021779c8fe9f264186ff61905758b39366c7c5171911cb307de11e412f0387863c0d926cc2791c7fbc991e73cf0ba523cac20077f956c17f1df77c416380bc72386200974e57d3f8479396438cfa90016f0ea5fb80ffb07789285707fc6f07a16ac29c651c7f95658e55cbc6fe9280b78732dff7e6649169626265c14e0c210bb393715c383f95e52ee02ee4b8547f6b960e597ae6cd9663e30220b933d853787c0128a560fb1c1fd4156964408e0a331370c6e32207b584270efa7b5db198283075062d8c48870aa6c13b274ce25b19c1fad8e201034e0c1c0693a4d723c6b8d0602d8ec2888f92be9eb66de87299c6fef626c0d95e2cc6a64e48221e90a6f0e602514ac1d2383f840a30cd991ce4dc309934ac1e417f5912578a383f82ef86e906e4ac0cca7c07fe5ccf616707d00609a9c5ec707fb81168170a194d305982f78c581ed60f60b9ded26c41f1987097270abc0119c230fa1d2f0e1c707f8744fa6b8838cfc6233830eb00d4ac809803e83c9b360e83433fbf0e5b362663339788c0639c29021b8881a94f84e79c1f943299f5f401dee45e186a41cf61064f8366041e5575c2ec13fc4c009a8abf888e257ce0fd02c959d1de5af7177e95c05bc4034f41fdfab3870e1c0b4c1809c41c1fcc61cc0a58153fe35c0e83887e02477e03fe2380970ac1fe4f0be8bdb4f8dc74fca1986eb970bf5b80b786b25c666e9a16247991811392d414271460e0fec29aec407151f84cd48c583891ef8be288e2a6fda07878f9c8871463c21080fe918f011004920e0ff25518feac7c1fdc6443d84975feb27f8a383f82ef86e91158153febbba48371872c467c5982d8f1bc472ce0fccd85708136f05301a7a48c846794d00e5d8441eec07ff730f9084035c5926a711f2707e6e85685c286d253846f2a403e6c1d33f2f890707f07e01603e43845d3a6e90180f8160c06019c5907022c008571c8fb4db829030d707d0ce3bf25849389b4225b))) (bKC 0x362e7ce9d506951a6b976bc5e0b232f04cf1660b644be723ed86aba0b02a07d07721404cf29ab8780dc72ea7896156733e15c025c24ba1ff391f64349d0581202b94c82679655c3b2ae72faf1e02286cc65c06784903d07311700d1cffdad2502e35700cbfa1c027a0d2a2e9d534b971fe600ed0a97c058143c44dc3c0821c711ceafc1112fa94f89d0bb5c3b65f4574ea92b161cba9e2b0bc5e4267c370063092e87fc391cafab685802486e530133cab032b07e87dcbb5e321096bb099f10ce125d12f842f38df10d8745802a84275382679740b58409bf97bf8902e16d042035c5905243dc2d1cafc6d0503e0a4aa026f29006ac1d31fa2be2b2e31de320a484ba72218b3c60100bc2463391f310f8c944064caad1f9d70f553d074ea5df02f901b2c00033160b60d854ce47d8c8124a6e545c2d9ae5ae4f40685558202862268610460c28d9d6f81aad4a72876e0204b201c00fa2ba7549acb16366c5971fcc4195c14605fe18e5aee1ae395fae41107d9630171c2af92bac1c9af3c148e2a3f984ccf8c29b109a01669223c2a9868f1d5fdcfaec20efc178f278d61056bb15b3665cbe945d83603fc5e541c22f395f4fa140d004eb0052e12f92d60d53bb2fdf422ad60ac07f89e541c371cafd7d05009609978052e12f916b06e0bd8acbdfd385dc1580ff13ca5386e395f97a0a07c0997e052e6bac1925f65c0f494e33c2581f949b9ccfa8e8140a00ccb541cc52d70be67d16410416885881b00e00e39)))))
  (_zz8 (_zz8 d4 n a0 w r c1 a1 G) (_zz8 V B d2 b6 y A b8 a7) (_zz8 b4 a9 v W L N u U) (_zz8 b1 D t c a3 S M ⟨P,a4⟩) (_zz8 E d0 c3 b2 d7 c9 K I) (_zz8 c0 b3 a5 c8 c5 old62 score62 ubc) (_zz8 ud9 ucp ubW ub3 ubn ubd uCrr ujx) (_zz8 ucA ufy pluse63 pluse65 plusintz plusnnI uce ⟨plussu,bad62⟩))
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem uAkq (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .eight k l s a d o i b yy P R H T v)
 {flag active:Bool} (det0:ulN .eight flag active (k+4*H) o l a g yy R T v w fee):
 0<=15*k-3*l-13*s+5*a+13*d-7*o-3*(a%2)+50*i-24*b+13*yy+3*R+23*H:=by
 have old62:=row_l r pr
 simp only[grade] at old62
 have score62:=row62l r pr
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
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 have ex65:=uBCg r pr det0
 obtain ⟨x₀,y₀,u₀,z₀,_,_,hu,hz,det⟩:=det0
 rw[show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[unC] at det
 obtain ⟨eo,et,_⟩:=det
 have prev66:=uBCj r pr
 have prev66b:=uBCh r pr
 have ex63:=uAHV r pr
 refine uDl0 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear * - r3;omega
 .clear * - r0;omega
 .clear * - r0;omega
 .clear * - r34;omega
 .clear * - r35;omega
 .clear * - hh;omega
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
 .clear * - r38;omega
 .clear * - r39;omega
 .clear * - r24;omega
 .clear * - r18 r23 r44 r7;omega
 .clear * - r12 r8;omega
 .clear * - r10 r12 r8 r9;omega
 .clear * - r10 r21 r8 r9;omega
 .clear * - r20 r8;omega
 .clear * - r0 r3 r33;omega
 .clear * - r0 r11 r3 r40 r9;omega
 .clear * - r18 r25 r43;omega
 .clear * - r18 r19 r41 r43 r8;omega
 .clear * - r8 tr;omega
 .clear * - ex;omega
 .clear * - ex;omega
 .clear * - ey;omega
 .clear * - ey;omega
 .clear * - pa;omega
 .clear * - pd;omega
 .clear * - pb;omega
 .clear * - pe;omega
 .clear * - ex ey je op we;omega
 .clear * - ;omega
 .clear * - ex ey je op we;omega
 .clear * - ;omega
 .clear * - ex ey je op r32 we;omega
 .clear * - ex ey je op we;omega
 .clear * - old62;omega
 .clear * - score62;omega
 .clear * - r26 r32 r0 r11;omega
 .clear * - r0 r7 r6 r5 r13;omega
 .clear * - r29 r44 r18 r0;omega
 .clear * - ;omega
 .clear * - r0;omega
 .clear * - r3 r0;omega
 .clear * - r3 r0;omega
 .clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 .clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 .clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 .clear * - r0 r32 r30 r18 na op we je ex ey eu ez eo et;omega
 .clear * - ex63;omega
 .clear * - ex65;omega
 .clear * - ;omega
 .clear * - r0;omega
 .clear * - ;omega
 .clear * - r31;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionEight67
