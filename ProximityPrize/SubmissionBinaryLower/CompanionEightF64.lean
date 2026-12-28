import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
section ProofsCompanionEightF64
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem ai {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz fee:ℤ}
 (w:0<=H)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (b6:x6B o g m)
 (y:0<=k+2*i-m)
 (b8:0<=1+2*d-o)
 (a7:x9r a d o i)
 (a2:x7Q g yy)
 (p:J6F s l o)
 (W:0<=k+3*i+T)
 (D:x7r a i R m)
 (a4:bZq k a R H xr)
 (E:bZj k a R H xr)
 (d0:bZl l a o R g yr)
 (d6:x74 a o R T g uu)
 (d1:x7y a o yy R g zz)
 (b9:xvt uu zz yr)
 (d3:xfl k s a d o z i b)
 (b2:x_m k l s a d o z i H)
 (c5:J86 k z xr)
 (ap:J6s k l s a d o z i b H R)
 (ubn:0<=1-b)
 (ubd:bZs b i)
 (ao:0<=0-g+yy\/0<=g-yy-8)
 (plusnnI:0<=i):
 0<=7*k-9*s+2*a+3*d-2*z+24*i-8*b+1*R+2*H:=by
 by_contra! bad62;obtain ubd|ubd:=ubd;rcases p with p|p;obtain c5|c5:=c5;linarith only[B,G,a4,b8,bad62,c5,d2,d3,p,ubd,plusnnI,w,y];linarith only[D,E,G,b8,bad62,c5,d2,d3,p,ubd,plusnnI,w,y];linarith only[D,b2,bad62,ap,p,ubd,y];rcases p with p|p;obtain a2|a2:=a2;linarith only[B,D,G,a2,b6,b8,bad62,d2,p,ubn,ubd,w,y];obtain ao|ao:=ao;linarith only[B,D,G,a2,b6,b8,bad62,d2,p,ubn,ubd,ao,w,y];obtain b9|b9:=b9;linarith only[G,W,a7,b8,b9,bad62,d1,d2,d3,d6,p,ubn,ubd,ao,w,y];linarith only[G,V,a2,a7,b8,b9,bad62,d0,d1,d2,ap,p,ubn,ubd,w,y];linarith only[B,bad62,ap,p,ubd,w]
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem K0u (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .eight k l s a d o i b yy P R H T v) {flag:Bool}
 (ap:ulN .eight flag false (k+4*H) o l a g yy R T v w fee):
 0<=7*k-9*s+2*a+3*d-2*(a%2)+24*i-8*b+1*R+2*H:=by
 have ao:=row_l r pr
 simp only[grade] at ao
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
 have aq:=r.data.second_source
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
 have av:=r.par
 have r31:=r.s0
 have aA:=r.ke
 have r33:=r.boost
 have aw:=r.h0
 have r35:=r.hc
 have aB:=r.tp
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
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=ap
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[unC,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂⟩:=det
 refine ai (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-aw;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-aq r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-red;omega
 ·clear*-r47;omega
 ·clear*-aB;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-tv;omega
 ·clear*-previous;omega
 ·clear*-pa;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ao;omega
 ·clear*-r3 r0;omega
 ·clear*-r3 r0;omega
 ·clear*-aA av na op we je ex ey a₀ a₁ a₂;omega
 ·clear*-r0;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionEightF64
section ProofsCompanionEightB64
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem aj {k l s a d o z i b yy R H T g e m π₀ xr yr uu zz fee creditW restG restX restY:ℤ}
 (d4:0<=b)
 (n:0<= -i+e)
 (a0:0<=1-e)
 (w:0<=H)
 (r:0<=1-i-H)
 (c1:0<= -H+e)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (b6:x6B o g m)
 (y:0<=k+2*i-m)
 (A:0<= -2*d+o)
 (b8:0<=1+2*d-o)
 (a7:x9r a d o i)
 (b4:0<=g)
 (a9:0<=yy)
 (a2:x7Q g yy)
 (v:0<= -l+2*s-o)
 (W:0<=k+3*i+T)
 (U:xKC l i o g m)
 (D:x7r a i R m)
 (a4:bZq k a R H xr)
 (E:bZj k a R H xr)
 (d0:bZl l a o R g yr)
 (c3:bZh l a o R g yr)
 (d6:x74 a o R T g uu)
 (d1:x7y a o yy R g zz)
 (b2:x_m k l s a d o z i H)
 (a6:0<=yy-g\/0<= -4-yy+g)
 (aD:J72 k l a d o z i b R H)
 (ucp:J4t e o d g)
 (ubT:0<= -a-2*R-uu+o+2*g+T)
 (ujY:0<=a+R+zz-o-g-yy)
 (aF:0<=1-i)
 (aq:0<=restY-(yr)+(-8)\/0<=(yr)-restY-(0))
 (aw:0<=(-8)-(g-yy-restG+(-2)*(g-yy))\/0<=(g-yy-restG+(-2)*(g-yy))-(0))
 (aA:0<=(-8)-(xr-restX+(2)*(R-T))\/0<=(xr-restX+(2)*(R-T))-(0))
 (plushirestG:0<=4-restG)
 (plushirestX:0<=4-restX)
 (plushirestY:0<=4-restY)
 (plusintH:xcX H)
 (plusintrestX:J6J restX)
 (plusnewg:0<=creditW-g+yy+restG)
 (plusnewx:0<=creditW-g+yy+zz+restX)
 (plusnewy:0<=creditW-g+yy+zz-yr+xr+restY)
 (plusnnI:0<=i)
 (av:0<=(-4)-(k-2*z+4*i)\/0<=(k-2*z+4*i)-(0))
 (aB:0<=(0)-(k-2*z+4*i)\/0<=(k-2*z+4*i)-(4))
 (ao:0<=xr-yr/\0<=yr-xr/\0<= -xr/\0<=restX-restY/\0<=restY-restX\/0<= -yr/\0<=yr/\0<=xr/\0<= -restY\/0<= -xr/\0<=xr/\0<=yr/\0<= -restX)
 (ap:0<=uu-zz/\0<=zz-uu/\0<=yr-uu\/0<=zz-yr/\0<=yr-zz/\0<=uu-yr\/0<=uu-yr/\0<=yr-uu/\0<=zz-yr)
 (aC:0<=(0)-(xr+uu-4*(R-T)+8*g)\/0<=(xr+uu-4*(R-T)+8*g)-(8)):
 0<=2*k-2*l+1*s-1*a+1*d-1*z+8*i+2*yy-1*R+1*creditW:=by
 by_contra! bad62;obtain aw|aw:=aw;rcases U with U|U;obtain av|av:=av;linarith only[B,d2,plusnnI,av,y];obtain ao|ao|ao:=ao;linarith only[E,G,U,a0,a7,a9,b8,bad62,c1,d0,d1,aw,plushirestG,plushirestY,plusnewy,ao,v];linarith only[E,G,U,a0,a7,a9,b8,bad62,c1,d0,d1,aw,plushirestG,plusnewy,ao,v];linarith only[U,b8,bad62,d1,d2,plusnewx,av,ao,v,y];obtain ap|ap|ap:=ap;linarith only[B,G,U,a7,a9,b8,bad62,c3,ujY,aw,plushirestG,plusnewg,plusnnI,ap,v,y];linarith only[B,G,U,a7,a9,b8,bad62,c3,ujY,aw,plushirestG,plusnewg,plusnnI,ap,v,y];obtain ao|ao|ao:=ao;linarith only[B,G,U,a4,a7,a9,b8,bad62,c3,d1,aw,plushirestG,plushirestX,plusnewx,plusnnI,ao,v,w,y];obtain aC|aC:=aC;linarith only[B,a4,a9,b2,bad62,ubT,aw,plushirestG,plusnewg,plusnnI,ao,ap,aC,v,w];linarith only[B,E,U,a7,a9,b8,bad62,c3,d6,aw,plushirestG,plusnewg,plusnnI,ao,ap,aC,r,v,y];linarith only[B,G,U,a4,a7,a9,b8,bad62,c3,d1,aw,plushirestG,plusnewx,plusnnI,ao,v,w,y]
 rcases U with U|U;obtain aq|aq:=aq;obtain ao|ao|ao:=ao;rcases plusintH with plusintH|plusintH;obtain aA|aA:=aA;obtain ap|ap|ap:=ap;linarith only[B,E,U,a7,a9,b4,b8,bad62,d6,ujY,aw,aA,plushirestX,plusintH,plusnewg,plusnnI,ao,ap,v];linarith only[B,E,U,a7,a9,b4,b8,bad62,ujY,aq,aw,plushirestY,plusintH,plusnewg,plusnnI,ao,ap,v];linarith only[B,E,U,a7,b4,b8,bad62,d1,d6,aA,plushirestX,plushirestY,plusintH,plusnewy,plusnnI,ao,ap,v];obtain ap|ap|ap:=ap;linarith only[B,E,U,a7,a9,b8,bad62,ubT,ujY,aq,aw,aA,plushirestY,plusintH,plusnewg,plusnnI,ao,ap,v];linarith only[B,E,U,a7,a9,b8,bad62,ubT,ujY,aq,aw,aA,plushirestY,plusintH,plusnewg,plusnnI,ao,ap,v];linarith only[E,G,U,W,b8,bad62,d0,d1,ubT,aA,plusintH,plusnewy,ao,ap,v];obtain aA|aA:=aA;obtain ap|ap|ap:=ap;linarith only[B,E,W,a0,a7,a9,b4,b8,bad62,c1,c3,d6,ujY,aw,aA,plushirestX,plusnewg,plusnnI,ao,ap,v]
 obtain ucp|ucp|ucp:=ucp;linarith only[c1,ucp,plusintH];linarith only[B,E,U,a0,a7,a9,b4,bad62,c1,ucp,ujY,aq,aw,plushirestY,plusnewg,plusnnI,ao,ap,v];linarith only[B,E,U,a0,a7,a9,b8,bad62,c1,ucp,ujY,aq,aw,plushirestY,plusnewg,plusnnI,ao,ap,v];linarith only[B,E,W,a0,a7,b4,b8,bad62,c1,c3,d1,d6,aA,plushirestX,plushirestY,plusnewy,plusnnI,ao,ap,v];obtain ap|ap|ap:=ap;linarith only[B,G,W,a7,a9,b8,bad62,c3,ubT,ujY,aq,aw,aA,plusnewg,plusnnI,ao,ap,v];linarith only[B,G,W,a7,a9,b8,bad62,c3,ubT,ujY,aq,aw,aA,plusnewg,plusnnI,ao,ap,v];obtain av|av:=av;linarith only[B,d2,plusnnI,av,y];linarith only[G,W,a4,b8,bad62,c3,d1,d6,aA,plushirestX,plusintH,plusnewx,av,ao,ap,v];linarith only[aq,ao];linarith only[aq,plushirestY,ao];rcases plusintH with plusintH|plusintH;linarith only[B,D,E,U,a7,b2,b8,bad62,d1,d4,aq,plusintH,plusnewy,aD,v,y];obtain av|av:=av
 linarith only[B,d2,plusnnI,av,y];obtain ucp|ucp|ucp:=ucp;linarith only[c1,ucp,plusintH];linarith only[E,U,V,a7,b4,bad62,d1,d2,ucp,aq,aw,plusnewg,plusnewy,av,r,v,y];linarith only[E,U,V,a7,b8,bad62,d1,d2,ucp,aq,aw,plusnewg,plusnewy,av,r,v,y];obtain av|av:=av;linarith only[B,d2,plusnnI,av,y];obtain aA|aA:=aA;obtain ap|ap|ap:=ap;linarith only[U,a4,a7,a9,b4,b8,bad62,c3,d2,d6,ujY,aw,aA,plushirestX,plusnewg,av,ap,v,w,y];obtain aq|aq:=aq;linarith only[U,a7,a9,b4,b8,bad62,c3,ujY,aq,aw,plushirestY,plusnewg,av,ap,v,y];obtain ucp|ucp|ucp:=ucp;obtain aB|aB:=aB;linarith only[D,E,a7,b4,b8,bad62,c1,d1,d4,n,ucp,aq,aw,plusnewg,plusnewy,aB,aD,v,y];linarith only[D,U,a7,a9,b4,b8,bad62,c1,c3,d4,n,ucp,ujY,aw,plusnewg,aB,ap,aD,v,y];linarith only[B,D,U,a7,a9,b4,bad62,c3,ucp,ujY,aw,plusnewg,plusnnI,av,ap,v,y];linarith only[B,D,U,a7,a9,b8,bad62,c3,ucp,ujY,aw,plusnewg,plusnnI,av,ap,v,y]
 linarith only[U,a4,a7,b4,b8,bad62,c3,d1,d2,d6,aA,plushirestX,plushirestY,plusnewy,av,ap,v,w,y];obtain aB|aB:=aB;obtain ao|ao|ao:=ao;rcases plusintrestX with plusintrestX|plusintrestX;linarith only[U,a4,a7,b2,b8,bad62,c3,d1,plusintrestX,plusnewx,av,ao,v,w,y];obtain a2|a2:=a2;obtain ap|ap|ap:=ap;linarith only[a2,a9,ubT,ujY,aA,plusintrestX,ao,ap];linarith only[B,W,a2,a4,a9,b2,b8,bad62,c3,d4,ubT,ujY,aw,aA,plusintrestX,plusnewg,ao,ap,aD,v,w];rcases plusintH with plusintH|plusintH;linarith only[A,B,E,G,a2,b2,d0,ubT,aA,plusintH,plusintrestX,plusnnI,aB,ao,ap,v];linarith only[G,U,W,a4,b8,bad62,c3,d1,aA,plushirestX,plusintH,plusnewx,av,ao,v,y];obtain a6|a6:=a6;obtain ap|ap|ap:=ap;linarith only[a6,ubT,ujY,aA,plusintrestX,ao,ap];linarith only[a6,ubT,ujY,aA,plusintrestX,ao,ap];rcases plusintH with plusintH|plusintH;linarith only[A,B,E,G,a2,a6,b2,d0,ubT,aA,plusintH,plusintrestX,plusnnI,aB,ao,ap,v]
 linarith only[G,U,W,a4,b8,bad62,c3,d1,aA,plushirestX,plusintH,plusnewx,av,ao,v,y];linarith only[B,G,U,a6,a7,a9,b8,bad62,d1,plushirestX,plusnewx,plusnnI,aB,v,y];obtain ucp|ucp|ucp:=ucp;linarith only[E,U,W,a7,b4,b6,b8,bad62,c1,c3,d1,d4,n,ucp,aw,aA,plusnewg,plusnewx,aB,ao,aD,v];linarith only[U,a0,a7,b4,b6,bad62,c1,c3,d4,ucp,aw,plusnewg,aB,ao,r,aD,v,y];linarith only[B,G,U,a7,b8,bad62,c3,ucp,aw,plusnewg,plusnnI,aB,ao,v,y];linarith only[U,a4,a7,b2,b8,bad62,c3,d1,plusnewx,av,ao,v,w,y];obtain ap|ap|ap:=ap;linarith only[B,D,U,a7,a9,b4,b8,bad62,c3,ujY,aw,plusnewg,plusnnI,aB,ap,v,y];linarith only[B,D,U,a7,a9,b4,b8,bad62,c3,ujY,aw,plusnewg,plusnnI,aB,ap,v,y];rcases plusintrestX with plusintrestX|plusintrestX;obtain aC|aC:=aC;obtain ao|ao|ao:=ao;linarith only[U,V,a4,b8,bad62,c3,d1,aF,plusintrestX,plusnewx,aB,ao,v,w,y];linarith only[B,a4,b2,b4,bad62,ubT,aw,plusnewg,plusnnI,ao,ap,aC,v,w]
 linarith only[U,V,a4,b8,bad62,c3,d1,aF,plusintrestX,plusnewx,aB,ao,v,w,y];linarith only[B,D,E,U,a0,a7,b4,b8,bad62,c1,c3,d6,aw,plusnewg,plusnnI,ap,aC,v,y];obtain aq|aq:=aq;obtain ao|ao|ao:=ao;obtain ucp|ucp|ucp:=ucp;linarith only[U,V,a4,b8,bad62,c3,d1,n,ucp,plushirestX,plusnewx,aB,ao,v,w,y];linarith only[U,V,a4,bad62,c3,d1,ucp,aF,plushirestX,plusnewx,aB,ao,v,w,y];obtain a2|a2:=a2;linarith only[a2,ucp];obtain a6|a6:=a6;linarith only[a2,a6,ucp];linarith only[G,U,a4,a6,a7,a9,b8,bad62,c3,d1,plushirestX,plusnewx,aB,ao,v,w,y];linarith only[aq,ao];linarith only[plusintrestX,ao];obtain ao|ao|ao:=ao;linarith only[aq,plusintrestX,ao];obtain aC|aC:=aC;linarith only[B,a4,b2,b4,bad62,ubT,aw,plusnewg,plusnnI,ao,ap,aC,v,w];linarith only[B,E,U,a7,b4,b8,bad62,c3,d6,aw,plusnewg,plusnnI,ao,ap,aC,r,v,y];linarith only[plusintrestX,ao]
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem K0v (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .eight k l s a d o i b yy P R H T v)
 (aw:ulN .eight false true (k+4*H) o l a g yy R T v w fee):
 0<=2*k-2*l+1*s-1*a+1*d-1*(a%2)+8*i+2*yy-1*R+1*w:=by
 have aq:=kEs r pr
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
 have av:=r.data.second_source
 have aA:=r.data.denominator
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
 have ao:=r.par
 have r31:=r.s0
 have ap:=r.ke
 have r33:=r.boost
 have aC:=r.h0
 have r35:=r.hc
 have aD:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,aB,r46,r47,dy⟩:=r.ze rfl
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
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=aw
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[unC,Bool.false_eq_true,ite_false,ite_true] at det
 obtain ⟨a₀,a₁,a₂,a₃,a₄,a₅⟩:=det
 refine aj (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (fee:=fee) (creditW:=w) (restG:=((g-yy)%8)) (restX:=((xr)%8)) (restY:=((yr)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aC;omega
 ·clear*-r35;omega
 ·clear*-hh;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-av r18;omega
 ·clear*-av r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-aA;omega
 ·clear*-red;omega
 ·clear*-aB;omega
 ·clear*-aD;omega
 ·clear*-r12 r8;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-pa;omega
 ·clear*-ex ey je op we;omega
 ·clear*-aq;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-r0;omega
 ·clear*-ap ao na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear*-ap ao na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear*-ap ao na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear*-ap ao na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear*-ap ao na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear*-ap ao na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear*-;omega
 ·clear*-ap ao na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear*-ap ao na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear*-ap ao na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear*-ap ao na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear*-r0;omega
 ·clear*-ap ao na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear*-ap ao na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
 ·clear*-tx ty tz;omega
 ·clear*-tu tv tw;omega
 ·clear*-ap ao na op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionEightB64
section ProofsCompanionQb65
section UnitCompanionNq65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def ab:=tree85 jP (fun i=>[v1T,wxx,wxy,wxz,wxA,wxB,Jpr,wxC,wxD,wxE].getD i v1T) (fun i=>[(wDg),(wAy),(wDf),(wBu),(wBC),(wAT),(wCs),(wBz),(wI7),(wGP),(wBf),(wJj),(wBw),(wAo),(wBe),(wGq),(wBO),(wIf),(wJ4),(wKF),((fun t=>jD (t%268435456) (t >>> 28))),(wB5),(wB6),(wAw),(wC),(wUM),(wG3),(wBh),(wMJ),(wS),(wMI),(wTd),(wPh),(wBs),(wAk),(wD1),(wA),(wBB),(wDF),(wRb),(wKR),(wKg),(wCH),(wIk),(wYI),(wAb),(wA0),(wBq),(wMu),(wCl),(wCY),(wEr),(wAW),(wAd),(wD5),(wDt),(wDs),(wAU),(wAq),(wCT),(wKi),(wAM),(wAg)].getD i (wDg)) (wDg) 7 4 6
set_option maxHeartbeats 140000000 in
private theorem ak {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE exc:ℤ}
 (L:0<=i)
 (V:0<=b)
 (F:0<= -i+e)
 (c2:0<=1-e)
 (j:0<=H)
 (c3:0<=1-i-H)
 (d4:0<= -H+e)
 (b2:0<=a)
 (d9:0<=a-z)
 (a0:0<=z)
 (h3:0<=1-z)
 (e2:0<=m)
 (a9:x6B o g m)
 (h:0<=k+2*i-m)
 (p:0<= -2*d+o)
 (e7:0<=1+2*d-o)
 (h9:0<=y)
 (I:0<=1-y)
 (a5:0<=g₁)
 (A:x7w a o i y)
 (c8:0<=g)
 (a1:0<=zd)
 (G:0<=yy)
 (q:0<= -d+P)
 (x:0<=d+P)
 (b0:xnX i R g P a o m y)
 (r:0<=k+3*i+T)
 (K:xKC l i o g m)
 (t:bZm l i m)
 (c1:x7r a i R m)
 (c:bZG s R zd T g₁)
 (c0:bZP a d o R g g₁ i e m)
 (D:x8G g a d i e m g₁)
 (b1:bZq k a R H xr)
 (a7:bZj k a R H xr)
 (c4:bZl l a o R g yr)
 (n:bZh l a o R g yr)
 (b3:x74 a o R T g uu)
 (b4:x7X a o R T g uu)
 (E:0<=a-o-yy+R-g+zz)
 (b7:x91 uu zz yr)
 (C:bZ2 yr uu zz)
 (M:0<=1+w)
 (Xh:bZL k l s a d o z i b P)
 (d2:0<=1-rA)
 (c6:0<=w+rA)
 (e5:0<=rB)
 (W:0<=1-rB)
 (U:0<=1-rC)
 (v:xvy w yr rB zz rC)
 (c7:x8v d)
 (B7:bZH yr)
 (d6:bZH i)
 (x1:J4W k o R rA)
 (j9:J57 d o)
 (B5:J5R a z H)
 (j6:J4X k xr rB)
 (w2:J5g g g₁)
 (u5:J4J d R P)
 (Q9:JeP k d z P rB)
 (A2:0<= -2-2*k-2*R-2*T-2*g₁\/0<=2*k+2*R+2*T+2*g₁)
 (av:bZ6 k l s d o i P R H w)
 (aq:bZ0 k l s a d z i b P R T w)
 (ubT:0<=1-i)
 (ubU:0<=1-b)
 (ucX:xdl e g y)
 (ubk:bZR e g₁ o d)
 (ubg:bZb e g₁ o d)
 (ucI:0<=1+o)
 (ap:bZo b m k i)
 (ao:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R):
 0<=7*k-3*l-6*s+1*a+3*d-1*z+25*i-1*b+3*P-2*R+2*w:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebg k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE exc)
   jF2
  (jP 30 (ab 0xd0c45098c4ce200f84c721a21e45617c50263a1fcc5d2afc160fd49daa4b888038b899c8d51e22123a45d2c26393e0d9d755607bc301b8b5fa1840b85709639c5b84504a11c0ad0be8660bc6f8e27dc8dca87f0722f76524a205e071885c185498780c1444c727ec6ec5c7e557e0b84f9415d269324c133c02d67a8c78a18a7ad4717f4999e6abf03de1987d91ab64f0c944ce02c258819b06395fc27e71f8220ba915af0000b09b8b4bc00406e7102b86b89078672bee5b7543f0620f62321b6a285822e069d000000891b1399f68d053b5101ef0b40e28213) (jP 30 (ab 0xd0d8c8d45a4ef3842d2002328a6758400491e73fe30642f9cfc15a5d485d22a0c400c0644b4458c24a680b4114a8036c34404c854e7fcc014a96aa2f83f4795ad0000b11b8346109b87828606e6e07003040747e603006537543f0708716d840b98a01a1f42870d41a828e18f0c8248eafebe70fe0bcfe6b2353a564b841a00c3430904845c0ec3c283bb38bf3a4a11f9c3f05e77326c6e47a5bdff0566b878f0d41783161b82b01a24c443391f5b0bd68f20990e0debd95f86336c1f5e1ac16434786303f119e3a79c9fe6054c1784af9ebc84321e99d1d2dde7c22da9481451c2f423c65c2200ec9bce57ea8f6807da390b64392f92a4e97a4600202e26e23660850e06e0867b21a801296a717e548456dd50fc1c17cc9ba3d2df0b02c03f618f1e45022c2b615906884e443391f5b0aad1e4264382bbda04286024ce57f12140e8c8304f244d0022dc01c0948bc05d2b847c3740bccf02f0428c8ce5fcd811a97aaef83c23821f) (jP 52 (ab 0x19189c439ba2007a130e01c83a1b8740108a36d399fda1d0352778318ba938874800d0b4261c039074370e8021146da733fb43a4694ef06317766a3632726655d23141a41244258284c14d8eec0e2b7008dcfd3aa804a0be7568b26f8b015643943a2321412025052fc6b9bafa5000061804c4a5853613c3cfa9c857484c09f3048023239c38110ec7150147ce37cb9cb49740a015c473643d83d3d15d226009fb03808c81a31eb08502ec851f38df28f2ce3d15815c4d0c878ff4082828484744e3aa4cc8900181b9befc09990ac0780138a0990a5efcb041f11e2c9e306ab21246ae048c39c9bef2fc233a233019c8a36047bc688c2e89a0a2033e25bbc4a200d3aa4cc88500089537df28265c2b01e004e282642d73e12441439012c76c8c1c84726a84ba9a14120cf9baf8120e42c0be17c09c20318b02990d1be7c205a8712513b19d2243871ac1e6ebf26ed1a021f87e51037e19b5cfa202ed1d5264c288d8005e713f8aab0812c03c008e282643067c20612439012c78c3eea3a400e2a508c5c044840da6ebe55486f62a880385413f90c17ec28c9df0c635870a6410605b69baf94a30d9f116e2c0322167219adc631ae74983174591518c41cb5a6ebcd4c6bd22b7354894256067c3557f401036520532ca334a31d2f8c26e72893d80602c6054a71678b713a392c127070800461f2cb9c5f535f939ec0a7c2c4f822d) (jP 67 (wC 0xc04868886) (jP 67 (jP 66 (wC 0xc04868884) (jP 65 (wC 0xc04868882) (jP 49 (jP 27 (jP 53 (jP 41 (wD1 0xc40204002742af001c3fdc438ab15b) (wBw 0xc900229300406213dc5e93150e801603dc7172620e212a3a5f90b7baa2fe)) (jD 800139 0x708d94206e52429df8713f2db969624fb)) (ab 0x229da30c901a9c9d07203389929e04194838686f3e955804606646e237040cb1190b6435e7b32b04d8a423da011c55e2533088b2c2921af11984ac5c0a000c74e27f2dec9af56590b21f71dc140b80bfb8c3028e446198b8f385bb3639bdead90aa630f189b1d48011e4009f0f5b8b0033c48df9406fc01629e10d0d0b467948646dcac203f1c0f86e6270985b82a5413e619680df887b73e8589877088e40a210b9a4381431c1c8f971c0382d1607782d5f9a28f4fe181a8ec18614393050b0241c389f8619e520320bca192321aebe09b1985e38898e017e5d4987ccd0a789380206459c1fc038e15211af222c30f8b905d6441d3a90a8020497711a960268771320d40c981084604e3fdb18816d3ba99f06f9f748a508ac6d03d1788f7856041966f3f81b8e1b0d05111e8bce586f14e1590d72f2a2f1d7f29c99e660c41711c080e46f3ee03868218ef45e84837c5e0ab21b21f124d4d509fd904c020583c6f3f00c1b1003856c49c383d893096435c7b209722240569894939c3fb026d419c9bc7e082a645948174026e26901c57054d09c83af0a800d31900a430a0aca7f0affa4381ad70de3f4c6071b38c1a32008260b09d4e6e12441439012c7c4dce26c52770c45206f3e0a385800a801b15b09b0e73900e90d81be2b78fb60cdf855c72cb07a84f419a39c1f9658a73cede4efa165e19cf2593225dfd40f9d22a28f901af2715a9ac329c170928ddfd52093a5b00d1520b7224e84809789f6179e440bbcb8117d937a90cb830946efec8192c022e0ba280bc5c18f2170fd9b0d052004c3cf0d0db2c9f034264ddbfaab20ffe1c919e8a019e4b7c803118483f53b638101b1e11478988165465c4be06c0365e15101e06ebe95554c022f0e58d02428f41400a3c5520d97c8a16f84d1279d9d813b1836287b140d8af79d80580498ec0dd7d804a893ca5279a3b190ceec19ddc4ec41a297914ace5381f1030dfc0fe12938d85b421017f10f847c29a15324b1c4ff69ce52a687f4f6934f223d7d01aa6c4c9b48788942638a3a22a162e1e379fc4dac0bc88087f0c724206fc39abc65042c749b850167c184c446f3e058e0a8085a083716d85d4f56900a90a014e2a993d3c2cc41823b68c9d4e0ff6c2eb6753269d060e1eb62527b10a8ed919087ce915147c7a400ce79a9b264f0941459251bbfae07814a34001a46e8a404bc59b61d99dd18e4f4c9cfbd888e829928ddfd703260043ab202f12fb0b47e8e76216edae31603ec2828ea5a1163363de22271beac12f42011fc1b4fdd22a2a32047cd48e8378608381f0048a1a274560bf8259bbb5d6a49bb2152703e9021430062a45a2b05c5b6134dc8f3e82ded8b1d807ecb0a3d4b612020290f7ce4fd140e7a47047f83697b268c1017dec63080d14c4cfb2e1dc1c8e07d214f9e221c46a53e2d361b9bcdc8088a01a4e5b)) (ab 0x101b0da30c9aae006096b111e8881a23c888ee510dd8c7a8144796cc23741644896e3b31bcfbd89397c4b72447810fd986ed657b0af4067c65f78b12306264034c449e0770a0a680424082830de7c913f14e103b913c871e74a1422866a1c8006871424dac2bd0a1d0e8900e0fdd0ae6c0c443cae62edb0f4ce4428a68e41068e288e1072c2b2147414470e27f2d8b111e59629b61b77cd18e4ee200f84c720d61007038cc2a1a188defeb8f42f0d7e0c3ae0b)))) (wAg 0x3011a012707f4eb4))))))
  ⟨⟨⟨⟨⟨⟨L,V⟩,⟨F,c2⟩⟩,⟨⟨j,c3⟩,⟨d4,⟨b2,d9⟩⟩⟩⟩,⟨⟨⟨a0,h3⟩,⟨e2,a9⟩⟩,⟨⟨h,p⟩,⟨e7,⟨h9,I⟩⟩⟩⟩⟩,⟨⟨⟨⟨a5,A⟩,⟨c8,a1⟩⟩,⟨⟨G,q⟩,⟨x,⟨b0,r⟩⟩⟩⟩,⟨⟨⟨K,t⟩,⟨c1,c⟩⟩,⟨⟨c0,D⟩,⟨b1,⟨a7,c4⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨n,b3⟩,⟨b4,E⟩⟩,⟨⟨b7,C⟩,⟨M,⟨Xh,d2⟩⟩⟩⟩,⟨⟨⟨c6,e5⟩,⟨W,U⟩⟩,⟨⟨v,c7⟩,⟨B7,⟨d6,x1⟩⟩⟩⟩⟩,⟨⟨⟨⟨j9,B5⟩,⟨j6,w2⟩⟩,⟨⟨u5,Q9⟩,⟨A2,⟨av,aq⟩⟩⟩⟩,⟨⟨⟨ubT,ubU⟩,⟨ucX,ubk⟩⟩,⟨⟨ubg,ucI⟩,⟨ap,⟨ao,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem K0t (r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .nq k l s a d o i b yy P R H T v)
 (exc:ℤ) (exc0:0<=exc) (exc1:e=1->i=0->H=0->0<a->1<=exc):
 0<=7*k-3*l-6*s+1*a+3*d-1*(a%2)+25*i-1*b+3*P-2*R+2*w:=by
 have ao:=row_q r pr
 simp only[grade] at ao
 have ap:=kEp r pr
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
 have aq:=r.data.second_source
 have aD:=r.data.denominator
 have r18:=r.data.second_factor
 have av:=r.data.second_wronskian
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
 have aA:=r.ke
 have r33:=r.boost
 have aF:=r.h0
 have r35:=r.hc
 have aH:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have aC:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have aG:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,aw,aB⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 refine ak (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) (exc:=exc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aF;omega
 ·clear*-r35;omega
 ·clear*-hh;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-aq r18;omega
 ·clear*-aq r18;omega
 ·clear*-r13;omega
 ·clear*-r13;omega
 ·clear*-r28;omega
 ·clear*-r6 r7;omega
 ·clear*-r27;omega
 ·clear*-aD;omega
 ·clear*-aG;omega
 ·clear*-r43;omega
 ·clear*-r44;omega
 ·clear*-aB r7 r8;omega
 ·clear*-aH;omega
 ·clear*-r12 r8;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r18 r25;omega
 ·clear*-r18 av r41 r8;omega
 ·clear*-r18 av aC;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-tu;omega
 ·clear*-tw;omega
 ·clear*-nb;omega
 ·clear*-nonzero;omega
 ·clear*-;omega
 ·clear*-nb;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-nd;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-eu ex na;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-aA;omega
 ·clear*-;omega
 ·clear*-aw;omega
 ·clear*-ex aw;omega
 ·clear*-na aA;omega
 ·clear*-ao;omega
 ·clear*-ap;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r0 r29;omega
 ·clear*-r0 r29 r18;omega
 ·clear*-r0 r29 r18;omega
 ·clear*-r0 r7 r6 r5 r13;omega
 ·clear*-r33 r0 r3 r5 r11;omega
 ·clear*-r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionNq65
section UnitCompanionHb65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem al {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (h:0<=i-b)
 (q:0<= -i+e)
 (y:0<=1-e)
 (K:0<=H)
 (p:0<=a-z)
 (J:0<=1-z)
 (a7:0<=m)
 (c6:x6B o g m)
 (a9:0<=k+2*i-m)
 (A:0<=1+2*d-o)
 (V:0<=g)
 (x:0<=yy)
 (c0:x7Q g yy)
 (t:0<= -l+2*s-o)
 (e2:0<= -d+o-z+i)
 (d0:0<=k+3*i+T)
 (M:xKC l i o g m)
 (n:bZG s yy R T g)
 (b9:bZ7 a d o R g i e m)
 (S:bZq k a R H xr)
 (Q:bZj k a R H xr)
 (c4:x74 a o R T g uu)
 (c3:x7X a o R T g uu)
 (c1:0<=a-o-yy+R-g+zz)
 (E:x7y a o yy R g zz)
 (d9:J4z k l s a d o z i b yy H v)
 (F:J4H k l s a d z i b yy v)
 (l6:0<=rB)
 (h3:0<=2-rB)
 (e7:x_q k z)
 (e5:J9k uu rB)
 (g4:J68 k a zz)
 (ap:0<=2*k-l-s+a+2*d-o-z+7*i-3*b+2*yy+v)
 (ubc:bZC a e i m k z)
 (ucp:J4t e o d g)
 (udU:0<=(0)-(R-1*T+xr+uu)\/0<=(R-1*T+xr+uu)-(4))
 (uhI:JdK g xr rB)
 (plusnnI:0<=i)
 (ao:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<= -o-2*g+m+i+a+2*R):
 0<=2*k-1*l-1*s+1*a+2*d-1*o-2*z+8*i-3*b+2*yy+1*H+1*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebZ k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC)
   jF3
  (jP 29 (wQl 0x4db8214f2fdd) (jP 16 (jD 795788 0x1bb215802f189382081a9373c5f31010f) (jP 38 (jP 34 (jP 33 (wDS 0x2d89f81810570ac2b07cecfc0de0438cd0) (jP 33 (wG6 0xe31149ec061c6020709f3b3f0240e98d0) (jP 33 (wNq 0xac17980c7401028581e767e03b020c1870) v1U))) (jP 34 (wDf 0x119972a7e09228c081189f3b3f03c40cd0) (wDf 0x119972a8601228c081189f3b3f03c40cd0))) (jP 35 (wMx 0x2e090910401445a4f3b3e5294b9010f) (jP 31 (jP 36 (jP 18 (jD 1201168 0x117eadb310e02a4a1a2bbe06f1c8a6e8abceecbc648811fec65020f) (wRr 0x303cf5c23c4a06246b086600fea70c039249f1639d9e3891e047ce2b8087)) (jP 30 (jP 12 (wQb 0x155b3a2bc028690907908ae62e9d1a19057a5139d9fd87207932d68cdfc) (jP 18 (wB4 0xe2d4d60688840c978109711f253cecfa0922015b0933ac) (jP 33 (jD 1070354 0x33ad95ae41c43386356e09ecb9d1df4b2f765f30c70da1a193064b3c58) (jP 33 (jD 795924 0x716eb3e181ab1bf19bee508b081a08f765fd24c17e3de32b90347578) (jP 33 (wbT 0x5acda8a370e7e841681e379d9f11313012cec) v1U))))) (jP 17 (wHK 0x108a16409a3a001173c5ead811f) (jP 17 (jD 803858 0x18761da1cc62b30b0f4761c0a8ec9d159eecbf0c6047fa12020f) (jD 803858 0x4fd6ee8cccfe505b9dc38101c7130d757eecbf482bf019ff022f))))) (wJW 0x714914158654588261cb9d9f4cb8810f))))))
  ⟨⟨⟨⟨⟨h,q⟩,⟨y,⟨K,p⟩⟩⟩,⟨⟨J,a7⟩,⟨c6,⟨a9,A⟩⟩⟩⟩,⟨⟨⟨V,x⟩,⟨c0,⟨t,e2⟩⟩⟩,⟨⟨d0,M⟩,⟨n,⟨b9,S⟩⟩⟩⟩⟩,⟨⟨⟨⟨Q,c4⟩,⟨c3,⟨c1,E⟩⟩⟩,⟨⟨d9,F⟩,⟨l6,⟨h3,e7⟩⟩⟩⟩,⟨⟨⟨e5,g4⟩,⟨ap,⟨ubc,ucp⟩⟩⟩,⟨⟨udU,uhI⟩,⟨plusnnI,⟨ao,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem K0w (r:Cell .hb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .hb k l s a d o i b yy P R H T v):
 0<=2*k-1*l-1*s+1*a+2*d-1*o-2*(a%2)+8*i-3*b+2*yy+1*H+1*v:=by
 have ao:=row_j r pr
 simp only[grade] at ao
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
 have aq:=r.data.second_source
 have aw:=r.data.denominator
 have r18:=r.data.second_factor
 have aA:=r.data.second_wronskian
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
 have av:=r.par
 have r31:=r.s0
 have ap:=r.ke
 have r33:=r.boost
 have aC:=r.h0
 have r35:=r.hc
 have aD:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,aB,r46,r47,dy⟩:=r.ze rfl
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,⟨nh,ni⟩⟩:=he
 subst zd
 refine al (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aC;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-aq r18;omega
 ·clear*-r27;omega
 ·clear*-aw;omega
 ·clear*-red;omega
 ·clear*-aB;omega
 ·clear*-r0 r13 aq r18 r44 r5 r6 r7;omega
 ·clear*-aD;omega
 ·clear*-r12 r8;omega
 ·clear*-r18 r25 r43;omega
 ·clear*-r18 aA r41 r43 r8;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-pa;omega
 ·clear*-pc;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex nc;omega
 ·clear*-na nb nc nd ne nf ng;omega
 ·clear*-ex ey je nf op we;omega
 ·clear*-ao;omega
 ·clear*-r26 ap r0 r11;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-ap av na nb nc nd ne nf ng op we je ex ey;omega
 ·clear*-ap av na nb nc nd ne nf ng op we je ex ey;omega
 ·clear*-r0;omega
 ·clear*-r20 r8;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionHb65
section UnitCompanionQb65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem am {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (b0:0<=i)
 (b1:0<= -i+e)
 (d4:0<=1-e)
 (y:0<=H)
 (a8:0<=a-z)
 (e1:0<=1-z)
 (b8:0<=m)
 (d6:0<=k+2*i-m)
 (b9:0<=1+2*d-o)
 (u:x9r a d o i)
 (a3:0<=g)
 (a5:0<=yy)
 (j:0<= -l+2*s-o)
 (d7:0<= -d+o-z+i)
 (A:0<=k+3*i+T)
 (r:bZm l i m)
 (c9:J4S k a R H l o g)
 (V:bZq k a R H xr)
 (D:bZh l a o R g yr)
 (d5:x74 a o R T g uu)
 (d9:0<=a-o-yy+R-g+zz)
 (h:x7y a o yy R g zz)
 (w:x8R xr yr)
 (b3:bZ2 yr uu zz)
 (d2:0<=1+yy+v-g)
 (F:x8Y yy v g zz)
 (J:0<=k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (a0:0<=1-rB)
 (N:0<=yy+v-g+zz+rB)
 (a1:bZH H)
 (c5:J68 k z rB)
 (d1:Jc3 k z rB)
 (ao:0<=2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (ubc:bZC a e i m k z)
 (plusintI:xcX i)
 (plusnnB:0<=b):
 0<=1*k-1*l+1*o-2*z+5*i+2*yy-1*R+1*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebY k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC)
   jF4
  (jP 34 (jP 23 (jP 22 (jP 30 (jP 16 (jD 398226 0x38700fe1684050f138003c7fd9a150087) (jP 29 (wUG 0x2c03f403432c52478bcdc1aac0087) (jD 263055 0x40575a5081380042d3c5fa840b7))) (wP0 0x5d6450402650cb3c3e320816f)) (wOf 0xa1613204683822004c1e1fb481016f)) (wbb 0xd86d1560528b2037861cb85043c7db015f80bf)) (jP 31 (wFr 0x175951e1c13c9e01ff) (jP 22 (jP 23 (wVu 0x18453450402650cf07e43a0816f) v1V) (jP 33 (jP 23 (jD 668308 0x99401f5c458026024402832c05151dfed29a00f81005b) v1V) (jP 33 (jD 668555 0x13148a2e69d54015f8f0f8c22680ff) (jP 33 (wEc 0x1e1a10e54489061800ba09159dffa82eb016f) (jD 262791 0x94018e8a3bfc087)))))))
  ⟨⟨⟨⟨⟨b0,b1⟩,⟨d4,y⟩⟩,⟨⟨a8,e1⟩,⟨b8,⟨d6,b9⟩⟩⟩⟩,⟨⟨⟨u,a3⟩,⟨a5,j⟩⟩,⟨⟨d7,A⟩,⟨r,⟨c9,V⟩⟩⟩⟩⟩,⟨⟨⟨⟨D,d5⟩,⟨d9,h⟩⟩,⟨⟨w,b3⟩,⟨d2,⟨F,J⟩⟩⟩⟩,⟨⟨⟨a0,N⟩,⟨a1,⟨c5,d1⟩⟩⟩,⟨⟨ao,ubc⟩,⟨plusintI,⟨plusnnB,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem K0x (r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .qb k l s a d o i b yy P R H T v):
 0<=1*k-1*l+1*o-2*(a%2)+5*i+2*yy-1*R+1*v:=by
 have ao:=row_d r pr
 simp only[grade] at ao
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
 have ap:=r.data.second_source
 have aq:=r.data.denominator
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
 have aA:=r.ke
 have r33:=r.boost
 have aw:=r.h0
 have r35:=r.hc
 have aB:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,av,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 subst zd
 refine am (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aw;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r11;omega
 ·clear*-ap r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-aq;omega
 ·clear*-av;omega
 ·clear*-r0 r13 ap r18 r44 r5 r6 r7;omega
 ·clear*-aB;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r8 tr;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-ty;omega
 ·clear*-tw;omega
 ·clear*-ex ey je op we;omega
 ·clear*-nc;omega
 ·clear*-pa;omega
 ·clear*-;omega
 ·clear*-nc;omega
 ·clear*-;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ao;omega
 ·clear*-r26 aA r0 r11;omega
 ·clear*-;omega
 ·clear*-r3;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionQb65
end ProofsCompanionQb65
