import ProximityPrize.SubmissionBinaryLower.TableDigits75
import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower (n75)
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.Hdr74
open ProximityPrize.SubmissionBinaryLower.IntSum67.ubO
section ProofsCompanionQa65
section UnitCompanionTilt65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem aj {k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (f:0<=i-b)
 (p:0<=H)
 (M:0<=a)
 (q:0<=a-z)
 (a1:0<=1-z)
 (f8:0<=m)
 (c4:0<=k+2*i-m)
 (a6:0<=1+2*d-o)
 (B:x9r a d o i)
 (b0:0<=g)
 (L:0<=yy)
 (h:0<= -l+2*s-o)
 (y:0<=k+3*i+T)
 (I:bZm l i m)
 (d0:x7r a i R m)
 (a9:bZd b m k i)
 (r:bZG s yy R T g)
 (n:bZq k a R H xr)
 (j:bZh l a o R g yr)
 (Q:0<=2+2*w)
 (u:0<=2+2*w-xr+yr)
 (d9:x8v w)
 (aq:0<=2*k-2*l+a-z+10*i-b+2*w)
 (av:0<=1-i)
 (ubn:0<=1-b)
 (ujn:bZn s)
 (udM:J5Q a z)
 (plusde:JdW s l o)
 (ap:xcX o)
 (udd:0<= -k-2\/0<=k):
 0<=2*k-2*l+1*a-1*z+10*i-2*b+2*w:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebZ k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz rA rB rC)
   yvI
  (jP 15 (wC 0x81ec3cc2c) (jP 25 (jD 397964 0x700fac007e80224064f36e067) (jP 16 (wA 0x832820) (jP 27 (wA 0x832836) (jP 29 (jP 26 (jP 21 (jP 28 (jD 529417 0xd98cfc7e182204ef02af) (jP 16 (wP0 0x9d21024334004f3c7e893810f) (wPz 0x2a166c27a1e5e8405fc087))) (wCM 0xaa83420f2fc3b5)) (wT4 0x5614d1e8e200d7)) (jP 15 (wF7 0x43b102848153c5f2d4f) (jP 16 (wFc 0x1dd4840a0710020e4f1798e000ff) (wIO 0x194400c0407470cf7fa100ff))))))))
  ⟨⟨⟨⟨f,⟨p,M⟩⟩,⟨⟨q,a1⟩,⟨f8,c4⟩⟩⟩,⟨⟨⟨a6,B⟩,⟨b0,L⟩⟩,⟨⟨h,y⟩,⟨I,d0⟩⟩⟩⟩,⟨⟨⟨⟨a9,r⟩,⟨n,j⟩⟩,⟨⟨Q,u⟩,⟨d9,aq⟩⟩⟩,⟨⟨⟨av,ubn⟩,⟨ujn,udM⟩⟩,⟨⟨plusde,ap⟩,⟨udd,bad62⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem K58 (r:Cell .tilt o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .tilt k l s a d o i b yy P R H T v):
 0<=2*k-2*l+1*a-1*(a%2)+10*i-2*b+2*w:=by
 have ap:=row_h r pr
 simp only[grade] at ap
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
 have aw:=r.par
 have r31:=r.s0
 have aq:=r.ke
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
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni,nj,nk⟩:=he
 subst zd
 refine aj (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((yr)%4)) (rB:=((xr)%4)) (rC:=((uu)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r3;omega
 ·clear*-aC;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r11;omega
 ·clear*-av r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-aA;omega
 ·clear*-aB;omega
 ·clear*-aD;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r0 r3 r33;omega
 ·clear*-r18 r25 r43;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-na nb nc nd ne nf ni;omega
 ·clear*-na nb nc nd ne nf nj;omega
 ·clear*-;omega
 ·clear*-ap;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-aq aw na nb nc nd ne nf ng nh;omega
 ·clear*-;omega
 ·clear*-r47;omega
 ·clear*-;omega
 ·clear*-aq;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionTilt65
section UnitCompanionQa65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def ak:=tree85 jP (fun _=>whT) (fun i=>[(wA),((fun t=>jD (t%268435456) (t >>> 28))),(wI8),(wBf),(wB1),(wBB),(wAo),(wCk),(wA5),(wCN),(wDh),(wFc),(wA7),(wCF),(wEP),(wCU),(wXk),(wUj),(wE4),(wWf),(wLQ),(wC),(wD3),(wKF),(wKp),(wMH),(wF0),(wFR),(wDF),(wG2),(wMO),(wJY),(wUR),(wH1),(wWe),(wLP),(wFU),(wCq),(wGT),(wEN),(wOV),(wIW),(wbM),(wNV),(wDq)].getD i (wA)) (wA) 6 1 6
set_option maxHeartbeats 140000000 in
private theorem al {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD:ℤ}
 (aC:0<=i)
 (I:0<= -i+e)
 (f:0<=H)
 (c5:0<=1-i-H)
 (d6:0<=a)
 (h2:0<=a-z)
 (c6:0<=z)
 (f0:x6B o g m)
 (r:0<=k+2*i-m)
 (d3:0<= -2*d+o)
 (a0:0<=1+2*d-o)
 (h:x9r a d o i)
 (M:0<=g)
 (q:0<=yy)
 (u:0<= -l+2*s-o)
 (F:0<=k+3*i+T)
 (a9:bZm l i m)
 (d4:J5M a i R m o g)
 (c0:x7r a i R m)
 (b6:bZq k a R H xr)
 (a4:bZj k a R H xr)
 (j:bZh l a o R g yr)
 (a7:x8R xr yr)
 (e1:J7n l o T g yy R)
 (Q:J6C l o yy R T g)
 (d1:xfl k s a d o z i b)
 (c2:0<=1-rA)
 (g8:0<=rC)
 (a2:0<=1-rC)
 (P:J4m yy g rA)
 (g2:J4m k xr rC)
 (aB:bZH d)
 (e7:J4X k xr rC)
 (aw:0<=2*k+d+z+7*i-2*b+2*T)
 (ucp:J4t e o d g)
 (aD:0<=1-i)
 (ubn:0<=1-b)
 (ubd:bZs b i)
 (ubg:xcX rA)
 (uCrq:xcX rC)
 (ucd:bZZ d)
 (av:J8f b a k i m)
 (ubp:0<=(2)-(d)\/0<=(d)-(3))
 (aF:0<=(2)-(k-4*g)\/0<=(k-4*g)-(4))
 (plusintD:J4f d)
 (aq:0<=(2)-((R-T)-3*(g-yy-rA))\/0<=((R-T)-3*(g-yy-rA))-(4))
 (ap:0<=(4)-((R-T)-3*(g-yy-rA))\/0<=((R-T)-3*(g-yy-rA))-(6))
 (plusqrr:0<=g+a+R+d-o\/0<=4*(g+a+R+d-o)+2*(o+2*g-a-e+i+1)-m)
 (plusred:x7Q g yy)
 (aA:0<=v-g+yy+rA):
 0<=2*k-1*l+1*a+2*d-1*o+9*i-3*b+4*yy+1*T+2*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebb k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD)
   yvJ
  (jP 41 (wA 0xc48852) (jP 37 (ak (n75 ["%y\\fcbXAC0r/Yow%A@H4","XO,#`mTP|2FwM4Jg^4)e","03V.Oh:i_nL'Bo?@:^19","8=&&tqvS#X{#dCNJjyH}","apIVNx@>=}8=RN<RO`g{","8i]fmGbc+Ji,WJH{?J'A","KW&^#j=X*:RXCodNr_W@","8<.|58Qu~VpX`fYshSNW","1$^*+eA@P87Bb*].,r@O","U~l9xJ2Jym4)htM9w'*%","~jL>.9wqeOCJiFqUSgF?",">/#Kn8oYe\\oRK6Z3IcN^","Vk*PAN=zQH>g;V.*_n5L","dY9Wmn[x{D$FmjojU%:4",":n?IOa?%3Eqy3{)}qYhK","MJVM8\\[:Tr}QWS18%CNq","VKesN8;CT$uYsjjYWvK7","1N%dF{3UEhz[w<eC_^~|","^VKW`QAo:fSGCDXDab[$","tEt%0qbf\\cV}RPd@^pYS","`I&njxJXODB{Vu.p[TS/","COA];}Szy%9CzTTp&E'l","UWnws[~Fw?IoHD*dMRNW","T,rQ,b\\wLrO;0Li@q.p+","PR(<+D8WKMq*4C+A/XSh","Cq;En.I_GMa06T@HYud:","xeEVcZyo=iv:@txh.GQ`","2Pme6'bwHN{KZ}s0j7N8","t&Vw]Q<$wHK(Y.Gx_fiO","L8FVi^nsX0d)ML{g)#=x","M25#[}]9T2=ASs9a7}O{",":gp@&B6^Ff]"])) (ak (n75 ["0}cOz>#YErlf*(iY8QQP","AGY$]NH:2_w.#.Atb&Cu","P*kB%4h+]B@CTz)OD/_^","\\BLc7I8*t;'qotCDSfeb",".#R2Gj$icdg/},{}Yx^a","<jasgPT8Ic|wPh4d&l1C","Eof~gf95Z|XtPU^lg})}",">nc$$twf7J:'zeWA>K|)","F8jk|'lBldk?t:L5X,|X","NkG,3ts57u6'C'%n#D^6","NE*TuMo{dD=j#;%d'|1x","v7<J.)TaxK;k$E*hy(<?","]EXbvkp~hkgi4c\\if]](","pBqAT+IPkEV&A~m[W9sb","uo;zfP:fGKA1uy)pCX(I","ts2:3Una:_anG#eRiD0A","I}~|ESsv_CpwS@9vIt4W","':TqPg01Hl1HbK%dlOGm","a/]B49qgt%h4uLe%n83U","&cuag|}d[1i~GWU>qf|#","<PqVNDB~)<~PBJ[>J,9T","wCKNdK:6FU{5i[1j^Rg@","lGMPD55\\9tr{dIugGeT1",";^W7Ss=|2;iR_{s}i*{I","YtWDQJ4G4R))nUPo_Nlc","jI5Y/U:W62:n^QukFPQ&","#z*fDZD{}4xB+9dL&366","$'MxX`2A`'2JQ%EiD&e>","{m5G_rHG~za/CY@u#Sb^","a|mf33[l_l)P~+g@lIi4","K}^acexxq9$iD0'za'J;","4#.@#0/dF2|/E7bm6|CM","b:&$)cpg4H1zA2fK`@mq","G{S[gX=S7u_7}Cy=O$(S","J@5p42=dO/Ut*~CM&A8=","Xw'+Y4*;txU@oJ|ULJ*j","7dCGYVZy2GgL(d2\\(ik[","&DxHgpAmwE;/aZi[5=S}","fR{i_{8xdTR/|h:9A*EQ","D;_Kz5c_+8L*w;3iqqi.","n=?Ms?r:1FR}_Q2T[eUP","S:8,`.Pi.Ckwg$;#=ktq","@b7h#&|ImFavn+``b]t~","@}}:nwU_p`)J:$0&p`I3",",J.Zys"]))))
  ⟨⟨⟨⟨⟨aC,⟨I,f⟩⟩,⟨c5,⟨d6,h2⟩⟩⟩,⟨⟨c6,⟨f0,r⟩⟩,⟨d3,⟨a0,h⟩⟩⟩⟩,⟨⟨⟨M,⟨q,u⟩⟩,⟨F,⟨a9,d4⟩⟩⟩,⟨⟨c0,⟨b6,a4⟩⟩,⟨⟨j,a7⟩,⟨e1,Q⟩⟩⟩⟩⟩,⟨⟨⟨⟨d1,⟨c2,g8⟩⟩,⟨a2,⟨P,g2⟩⟩⟩,⟨⟨aB,⟨e7,aw⟩⟩,⟨⟨ucp,aD⟩,⟨ubn,ubd⟩⟩⟩⟩,⟨⟨⟨ubg,⟨uCrq,ucd⟩⟩,⟨av,⟨ubp,aF⟩⟩⟩,⟨⟨plusintD,⟨aq,ap⟩⟩,⟨⟨plusqrr,plusred⟩,⟨aA,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem K55 (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .qa k l s a d o i b yy P R H T v):
 0<=2*k-1*l+1*a+2*d-1*o+9*i-3*b+4*yy+1*T+2*v:=by
 have av:=kEt r pr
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
 have aw:=r.data.second_source
 have aA:=r.data.denominator
 have r18:=r.data.second_factor
 have aB:=r.data.second_wronskian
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
 have aq:=r.par
 have r31:=r.s0
 have ap:=r.ke
 have r33:=r.boost
 have aD:=r.h0
 have r35:=r.hc
 have aF:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,aC,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 subst zd
 refine al (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aD;omega
 ·clear*-r35;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-aw r18;omega
 ·clear*-aw r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-aA;omega
 ·clear*-aC;omega
 ·clear*-aF;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r21 r8;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ty;omega
 ·clear*-la;omega
 ·clear*-la;omega
 ·clear*-previous;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ap;omega
 ·clear*-;omega
 ·clear*-ap;omega
 ·clear*-av;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r3 r0;omega
 ·clear*-ap aq na;omega
 ·clear*-ap aq na;omega
 ·clear*-ap aq na;omega
 ·clear*-r33 r0 r3 r5 r11;omega
 ·clear*-ap aq na;omega
 ·clear*-ap aq na;omega
 ·clear*-;omega
 ·clear*-op;omega
 ·clear*-op;omega
 ·clear*-r41 aB r43 r8;omega
 ·clear*-red;omega
 ·clear*-op;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCompanionQa65
end ProofsCompanionQa65
section ProofsCompanionHb68
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def ab:=tree85 jP (fun i=>[JxU,whU,yoO,whV,whW,wkf,wkg,yoP].getD i JxU) (fun i=>[(wBa),(wPc),(wEg),(wAo),(wAU),(wEr),(wCF),(wE3),(wJC),(wFk),(wJw),(wDS),(wE4),(wAq),(wA0),((fun t=>jD (t%268435456) (t >>> 28))),(wRm),(wNc),(wKd),(wAl),(wBl),(wCZ),(wG5),(wDT),(wIY),(wMu),(wAJ),(wC7),(wA5),(wHy),(wAV),(wAK),(wQI),(wCO),(wC6),(wKS),(wAh),(wMR),(wMQ),(wBg),(wNU),(wKE),(wAw),(wOl),(wKj),(wDs),(wBC),(wI5),(wHA),(wC),(wAI),(wAP),(wW),(wAA),(wCS),(wBZ),(wBY),(wE9),(wAQ),(wHr),(wAN),(wUD),(wBS),(wMc),(wLR),(wF8),(wCI),(wX),(wAH),(wMJ),(wBE),(wC8),(wSw),(wK6),(wFW),(wDD)].getD i (wBa)) (wBa) 6 3 7
set_option maxHeartbeats 140000000 in
private theorem am {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (q:0<= -i+e)
 (y:0<=1-e)
 (K:0<=H)
 (r:0<=1-i-H)
 (a0:0<=a)
 (p:0<=a-z)
 (h8:0<=z)
 (J:0<=1-z)
 (a7:0<=m)
 (c6:x6B o g m)
 (a9:0<=k+2*i-m)
 (d4:0<= -2*d+o)
 (A:0<=1+2*d-o)
 (U:x9r a d o i)
 (V:0<=g)
 (x:0<=yy)
 (t:0<= -l+2*s-o)
 (d0:0<=k+3*i+T)
 (G:x6X T π₀)
 (a8:bZm l i m)
 (c9:x7r a i R m)
 (j:bZd b m k i)
 (n:bZG s yy R T g)
 (S:bZq k a R H xr)
 (Q:bZj k a R H xr)
 (W:bZl l a o R g yr)
 (a3:bZh l a o R g yr)
 (c4:x74 a o R T g uu)
 (c1:0<=a-o-yy+R-g+zz)
 (E:x7y a o yy R g zz)
 (b2:x8R xr yr)
 (d8:bZ2 yr uu zz)
 (D:0<=2+yy+v-g)
 (b3:0<=2+yy+v-g+zz)
 (b1:0<=2+yy+v-g+xr-yr+zz)
 (d9:J4z k l s a d o z i b yy H v)
 (F:J4H k l s a d z i b yy v)
 (h2:J7p k s a d z i b yy v)
 (c2:J4F k s a d z i b yy v)
 (g3:0<=2-rA)
 (d5:0<=yy+v-g+rA)
 (h3:0<=2-rB)
 (e6:0<=yy+v-g+zz+rB)
 (e7:x_q k z)
 (ap:bZH d)
 (g2:xbx k xr)
 (d3:Jah yy g rA)
 (h7:J4G xr zz rB)
 (b5:x8v d)
 (aq:0<=2*k-l-s+a+2*d-o-z+7*i-3*b+2*yy+v)
 (ubc:bZC a e i m k z)
 (uCrb:0<= -(g-yy)+(-2)\/0<=(g-yy)-(0))
 (uCrd:JcP R T)
 (uCre:Jbg R T)
 (av:0<=1+o)
 (ucp:J4t e o d g)
 (aw:0<=1-i)
 (ubn:0<=1-b)
 (ubd:bZs b i)
 (ufx:J5x π₀ i a m e)
 (plusnnI:0<=i):
 0<=2*k-1*l-2*s-1*a+2*d+2*o+12*i-5*b+7*yy-2*R+5*H+3*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebZ k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC)
   yvK
  (jP 46 (ab (n75 ["$0`7)Ub?@XBL,ef9g},V","e]w35:m@3(Rg?@m,cJg^","\\b$oY@1<kf&+&0S`~.W>","Ckfx&7.S2|?cpCiKLG9h","r#Sqi.Sl0&N`Pt[q7W`H","ER7FVwVukN*'`;L(X(<b","Is_jA?4$ESlIA/166ONV","Zaa)b0qqhUg%18l0TRl3","YhU2{MRQ?B,sS<hi1\\<t","h^fv'(T|2B:)gCKFd+k%","Be,j=5nb:Q=tjSB3*u(h","#Rzbyx_(zwACYSn[aIWx",".%pEl5_(CJvQBT~'Cp%B","_<[6(#$eP}rh_]&JYg8$","%{aw@V/Jy0C\\IS0v'>%A","9`y''eMjDf414ylw#t%r","(TzGqn2Y,8W.F8}%,A%=","zD];<Ityqz4,6.CorqEz","]?5IoS;1gqG^;CL=Vbz5","]+'|tCzppksv54.K;{@t","|t\\A/=pR3frw)A=(b}2(","~dnBw)aW4~0H?8p<3<4S","h+=hJ~S(ri)BZQg?5=,0","<ke9u>wz6coY]#=C}Fm6","Zh{~a<)HggNtIa,'F4t'","ZK6ummiWayNoSUjz7O\\h","^)t'zS9,w['@=pkk?]N_","?nb;nu8s4GQ88]~.0)j,","^Io<KhzC]*SU`@83?D,+","C<1+uqmjXrOosK\\&^*L3","xn70Tam|be`=byZt?8Z>","XBWp1lnT<'l`c)opOsjj","p+IC?QSKay1Hc$B,[`?m","6q0G*x,fRD9MdjK?0u<<","u`B_XGFmp1)v+qH+>[m{","pexBo+`O=S\\udD+S7sHT","I}+fP<T7WaC09fs%_WM5","/u3k}AP_K&A`#jp)SxwO","qVN:,jYPN$]``nbui(Zr",";M)3&r84>lNa.yrb$Ucy","G,8Z[i2Da^7sk[.)b)+R","q<q_k|uG+5MC.udq5Xy]","ViVgZ^w<*f;=>[k_O{xs","45Kh.NLR;XNVGqM_egky","\\qmg`5Y(DG8D4*b*+D.`","Ax3ZdzVfC_dB<icieD;V","5ZDZdnm%R[Z;O*>QLG01","Nspi;r;6m*a%q9_%+QrR","(4L+\\>><;NQ\\COdONF<t","%WCS^gV*(i[BaDf4^LZ+","i+.tR~(zJZ.&MCxKrzl4","im]v8Cz8:}OWo7$lZVTq","i2wICsdVmPP$pF3'*8FS","Ne9^6XCO%K=V[n+FX}eX",".an@zkw_BIT>>&6ji8&O","_sr><3RL4}RJq{#@'I*y","J7'xe[v.@7ZW8AkA,n{7","S^'^JhybBjO^4j)c<aZW","Mc#<4>Iqg$V|byEZxlJ<","V)2bh0LQrSk9.+nO~|Zz","}_*Z)N:w)<BHXiypD11r","joa"])) (jP 52 (ab (n75 ["%}4%&$TfB>d8e{&)tet<","~eR>DQUoGI^I$c`mfB?&",":(9s?t,\\x$V{.C#O{):9","vQU9%g\\|eDRHaG(f.NwE","0]_/P^{zfa]^@l&~qb%5","bTs)EORYl7NXU#fm[#DX","/}h2pJm{Y5^GXRYSgw(X","=8OTgBTk0Cy2z(?Cjn44","_OIC#TA$gVyh5W7Bm2ru","'EDe0<V]oO>*be}MD&RA","{Q=OHoP.HLDdF=TMCt?+","(]eP,;nh#hOUX|=,2)YX","&>cjHDPNV9)1a7_3%BQV","|2<7<mdjf/ASXDd;kCg1","\\$zQ$h)9r*;%CtzD7^M'","lnOs4ePr7T}?%&P31Iv;","OQS`sElG\\f>oYG~Ql%Iz","4<Gf?h@Aaxg{[+[B5.Pb","A02f8t)5$*``S.|aGL2{","R,V+e~uf3b<sJNzJ]MVW","O3kSpZ*{Pq]F8a`)Z=O@","#4/%\\&Wh*E;/./A9AHfd","Ay50PjF?=\\du|:''CPR|","[il,$heqTgCLgdT|mp)3","y'Z7{w{l.'sZK#mx*"])) (jP 47 (jP 30 (jP 43 (ab (n75 ["(33{T@X=fG9e|F<v(^38","gT?'l&/E1;>n6v+ZS{F0","wEa8/(<mcxUO^9KWLEUb","OsZ1S)35WpHE'AeN2h=4","$BLA@>JseN~EEmu1wT12","Wd=J:Ns=/*tsioZ5Q+BS","wkNVqk(9(1KME0a(~\\|b","g(YG&vS104Jqyb&;*.w?","Rq.C}\\;L#,sTu:$<;%52","0t3ZP<R42[.Xl;;Gj}T1","RXQb)+jLIX=~AZ``EoO^","EH)e*'QLva{).p,|hA)]","*]PV1@t1pcF*zHX~BHPw","xR)nX5^iqi<CNg|7LIBx","Cs~'}Sisy0BWc7AeArjM","81,6#SQ5}.j:&02Eo]T[","5I28g>5kPI0tD]&_';%,",".jSI@2O?*t4{w_nyg7Ig","o+)a'@ku?^gv`#DFM>78","8D%)1aQx5Yq~'TbM}Pv]","p+)Mq8USjtah^dN`TfW$","@'Mh?:M.<'Unu0=;gw,H","l?@%wRf4ye4JduaOx~hk","@>b{r%EQ1WvU$W{u9kT7","Vi8;`VJ|7AS.^'Vg?Hc?","[{[&?V@;p#qfrg(_fJNG","<af`O}NwSwBfYU?'c{8G","'<hV/i`zAx.ao~Xnq36A","`LYa>n@q,hq1ixjb>fmO","8Z'>sD`hnHT7]3iy_W$N","K(.FH?0/9JEq<J`9WgLr","<D@V;^wu|jtHy&b^Ud=<","Jd$1>M9]rP(KCNeNnt5H","4[qjyMr<{#sHkOD9MDM}","\\r^rhYRJ?Zh$0s0xiMb.","<~CmE0;\\v~a:6d#TR;w$","k*HY'I^YG@p7JC%poZ#f","P[)zWE3BH#qsM^bjM8M(","+&:q}oJZu7)@]DpO1X+i","cHDNIPr}vwUI;_FW%?\\6","2V&5gx{alZ%h\\)LQV6Bo","kJcNeW7#R#W,xok,bb^%","&AOD0+wu;H9poI9Sb$EK",".uryq,uLigaqw'9)|Kw.","}3qjEy8xrLcrfG\\)|tFk","7eMY<}A23MX.kNKR;AjZ","3q/1n#MkAWsuTw,:Yq$K","#PQ8MgmiS</i4`<{;U8f","6i1+a5^`dL#Phof\\8q<m","U7|x+@d*49a2$=c/g5]'","P{oK%&Co=cNB_S35FzF)","m80C5rJPB~<emD~?+Y'=","RqmI9$1K$X`1mkWQ0%?@","<Reewg64>{$q3KpBm#%2","u^q(PZoZHqzF5K9N)242","v1T%.FY%z;'}4nna>|p+","%xY;vog|Eua_Ki/M<uC`","?$0dum0me/s8_N[q3[Wi","xhkjTG<X^0`t{:z33&$>","PfEAjbw,TwFlqb,TMT$x","pp%LcAl|0etKd_qQdt3s","0{Hv`dJ=7ap"])) (ab (n75 ["5%F@iAg`)7pm(oLD4%]Q","ou=w&CmzX~9hYbk,`8hh","3qEK0[TCB4K'u;jho`rB","E|@}a$4tH_Bey#}mRW|E","){6w|_i2M?@DM~7p<=WG",";k&JVuw9hPvW0A3tv4$Q","nK523HZ'rH<JMwS0MBf[","}hP}%L#_%cB=rgV\\g.rc","%wtgK}3&P1?nCd4j11=?","'aiTHG74vm']?8_ew#cY","o2K<MEt`N5G9*$\\=N1;\\","2~NqirMhB)/[vc@eHPZ1","I:I6ruKT5C?$@Jic.AdE","jUkZUNS);OTT(Vf'sJi;","O^5z;16@A:v6;0*]&{?n","H(I#bWzM<o/\\B[>3j;UR","`bS@G*{hitn+O#PXnQ%K","'`XqTi,fZArxr`_7yP9n","'KTtEO=;~*LoS{vFu<u{","%#mMZ;%}~5}*&Wcc_8b}","&c'^gAV,*e5dbV#[5h+3",">%BEj'OBwNc*vzdktU|7","v32|JIF}{'iHANq0wK6p","Du$b]O&/fI4y8[Qa6wZ*","XoAqR"]))) (wC8 (n75 [",Y&cvHB079m3bt9Ae6qs","YG^J552t0Sg\\51Cxi`~)",":^(}nlv/)_|;l,Wm_{j"]))) (ab (n75 [",FSGok(?Y;PfI]ZQShu|","g~G\\jAn&tZ=rntQ'4K,.","sZb/[t,2CyR)xs,q|ZrY",">e0ZM$eFKe2|MT4CV}{W","u'+0(PGr~Y9yfR46XLN$","Db&'j?fo6ughNX0.7[c/","Y|~tz)dVp/p]&\\l9,e&?","L^;{l4~tvzz'os7](l<&","cK.X2/F?1T}2BR^qg^c]","MOv^2{Zfxn')F0VvHu#:","a7PFCB[nFR$I,3MEoXQz","6jZ<)VD;7<)nw]A>7s{*","<I&qhO;A;Fm2)r,`K_u_","rQFYcq>6oFE9Cdt=q6/r","@?A^]t3o5U,)n|*Ks[u0","Q0@nAK9uA]?QxB3L_)z:",".L6I+x3'_awc/d<M1g*@",">$Su(Y4)"])))))
  ⟨⟨⟨⟨⟨q,⟨y,K⟩⟩,⟨⟨r,a0⟩,⟨p,h8⟩⟩⟩,⟨⟨⟨J,a7⟩,⟨c6,a9⟩⟩,⟨⟨d4,A⟩,⟨U,V⟩⟩⟩⟩,⟨⟨⟨⟨x,t⟩,⟨d0,G⟩⟩,⟨⟨a8,c9⟩,⟨j,n⟩⟩⟩,⟨⟨⟨S,Q⟩,⟨W,a3⟩⟩,⟨⟨c4,c1⟩,⟨E,b2⟩⟩⟩⟩⟩,⟨⟨⟨⟨d8,⟨D,b3⟩⟩,⟨⟨b1,d9⟩,⟨F,h2⟩⟩⟩,⟨⟨⟨c2,g3⟩,⟨d5,h3⟩⟩,⟨⟨e6,e7⟩,⟨ap,g2⟩⟩⟩⟩,⟨⟨⟨⟨d3,h7⟩,⟨b5,aq⟩⟩,⟨⟨ubc,uCrb⟩,⟨uCrd,uCre⟩⟩⟩,⟨⟨⟨av,ucp⟩,⟨aw,ubn⟩⟩,⟨⟨ubd,ufx⟩,⟨plusnnI,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem K56 (r:Cell .hb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .hb k l s a d o i b yy P R H T v):
 0<=2*k-1*l-2*s-1*a+2*d+2*o+12*i-5*b+7*yy-2*R+5*H+3*v:=by
 have ap:=row_j r pr
 simp only[grade] at ap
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
 have aw:=r.data.second_source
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
 have av:=r.par
 have r31:=r.s0
 have aq:=r.ke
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
 refine am (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aC;omega
 ·clear*-r35;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-aw r18;omega
 ·clear*-aw r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-aA;omega
 ·clear*-aB;omega
 ·clear*-aD;omega
 ·clear*-r24;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r0 r3 r33;omega
 ·clear*-r18 r25 r43;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-ty;omega
 ·clear*-tw;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf nh;omega
 ·clear*-na nb nc nd ne nf ni;omega
 ·clear*-pa;omega
 ·clear*-pc;omega
 ·clear*-pd;omega
 ·clear*-pe;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf nh;omega
 ·clear*-ex nc;omega
 ·clear*-;omega
 ·clear*-ex ey je op aq we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-ap;omega
 ·clear*-r26 aq r0 r11;omega
 ·clear*-aq av r18 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear*-aq av r18 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear*-aq av r18 na nb nc nd ne nf ng op we je ex ey;omega
 ·clear*-r0 r7 r6 r5 r13;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r23 r6;omega
 ·clear*-r0;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionHb68
section ProofsCompanionEa66
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxRecDepth 19000
private def ai:=tree85 jP (fun i=>[JxV,wkh,wki,wkj,wkk,yoQ,wkl,wkm,wkn,wko,wkp,wkq,wkr,vnX,wks,wkt,wku,wkv,yoR].getD i JxV) (fun i=>[(wFf),(wFO),(wHz),(wDF),(wHZ),(wRL),(wCN),(wI1),(wBS),(wY4),(wGp),((fun t=>jD (t%268435456) (t >>> 28))),(wCu),(wG0),(wGj),(wEo),(wGP),(wJ1),(wCq),(wEa),(wD3),(wJB),(wIX),(wJ5),(wEP),(wDp),(wDP),(wAk),(wIT),(wWc),(wKG),(wQU),(wXO),(wBn),(wN0),(wC0),(wBF),(wRY),(wQW),(wFN),(wDf),(wO4),(wHA),(wMe),(wZn),(wCF),(wLi),(wFC),(wFV),(wBA),(wH4),(wL7),(wJF),(wND),(wR1),(wCk),(wGq),(wPz),(wDS),(wLH),(wYQ),(wCd),(wBy),(wC1),(wFM),(wRo),(wGt),(wLO),(wZm),(wB0),(wI9),(wFi),(wFg)].getD i (wFf)) (wFf) 6 5 7
set_option maxHeartbeats 140000000 in
private theorem ao {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG:ℤ}
 (e5:0<=i)
 (c3:0<=b)
 (M:0<= -i+e)
 (b1:0<=1-e)
 (n:0<=H)
 (Q:0<=1-i-H)
 (j0:0<= -H+e)
 (P:0<=a)
 (h:0<=a-z)
 (g0:0<=z)
 (k2:0<=1-z)
 (e8:0<=m)
 (a3:x6B o g m)
 (E:0<=k+2*i-m)
 (K:0<= -2*d+o)
 (a6:0<=1+2*d-o)
 (q:x9r a d o i)
 (b6:0<=g)
 (y:0<=yy)
 (f:0<= -l+2*s-o)
 (D:0<=k+3*i+T)
 (v9:x7U R e π₀)
 (b9:x6X T π₀)
 (d8:bZN a i m π₀ e)
 (G:bZm l i m)
 (b3:x7r a i R m)
 (ap:bZG s yy R T g)
 (e6:bZ7 a d o R g i e m)
 (t:J4S k a R H l o g)
 (a8:bZq k a R H xr)
 (a4:bZj k a R H xr)
 (a7:bZl l a o R g yr)
 (C:x7Q xr yr)
 (S:J5m R T v)
 (c8:xfl k s a d o z i b)
 (W:Jam k s a d z i)
 (w0:0<=6*k-3*s+2*a+d+22*i-4*b+5*v)
 (j:J6b k l s a d o z i v)
 (c4:0<=2-rA)
 (h6:0<= -R-T+2*v+rA)
 (U:0<=2-rD)
 (q1:bZH g)
 (t3:Jah R T rA)
 (c2:xbx a z)
 (b8:x_q k z)
 (u3:0<= -2*k+xr+rD\/0<= -4+2*k-xr-rD)
 (p9:Je6 g xr rD)
 (ubc:bZC a e i m k z)
 (uCra:0<= -(k)+(-2)\/0<=(k)-(0))
 (uAjw:xvr xr)
 (ucp:J4t e o d g)
 (aw:0<=1-i)
 (utp:0<=rD)
 (uCrt:bZn s)
 (plusintI:xcX i)
 (aq:0<=(-4)-(k+T+o-2*d-z)\/0<=(k+T+o-2*d-z)-(-2))
 (av:0<=(-2)-(k+T+o-2*d-z)\/0<=(k+T+o-2*d-z)-(0))
 (uCsA:0<=(0)-(k+T+o-2*d-z)\/0<=(k+T+o-2*d-z)-(2))
 (uCsB:0<=(0)-(k+R+o-2*d-z)\/0<=(k+R+o-2*d-z)-(2))
 (uCsC:0<= -s\/0<=(4)-(R+s-g)\/0<=(R+s-g)-(6)):
 0<=3*k-2*s+1*a+2*d-1*o+9*i+1*H+2*v:=by
 by_contra! bad62
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.sumFalse
  (ebe k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rC rD rE rF rG)
   yvL
  (jP 42 (ai (n75 ["$?}l%z@{NS@|\\oFS;6h)","OJ@XI9D7v:8]q1LuI[#+","jr95)m@O$s?a=mVjq6Qa","TO_N%OcE;ao*X5G'Jn];","T.ss2'{.7D$ob2nY[tYY","^Ln;;7x;j|A[]=60{v;o","R\\*5UJ{=ughldGzd^wIK","H6*zW'jNLI9LG37l3T8F","Q(tcYGE4)+q`AD'3o8Vk","\\<7C,OUanw7vG>d||hL<","teCBk[Vh<c7[.v5KHeu5","x1L..a=oS7e6qXb<Y;Vj","OBq\\\\X4Vx4Q_g]lnGL\\=","q>x8*hhm+M1''.oiWqr:","1K[>E.Yi9F*p/HXloS*U","8Xe\\82WM#[+5z8t9G>x7","842yF#9H8i^TeMn[(gvk","2gmq;Rx`z`=Tz:(mDpAH","vhXb,\\c'y3;3seki:wLh","@i0&u.uz2+m}U:_p'1X3","z=0O|a.ck(~c}gpe4{lB","[#c=iL2_g~;*D`*RK>nb","7b]'<%U[g1$\\v'4w_J8K","=:LP,@fNRSt%=aojWM9y","ALru~SVeu5zNu9L9>_:\\","Or@S*\\z\\}/fb,YL(7}>7","z3<DT`ZK#F^SaS&5W8[V","MT9`B@V2{&o;s?:ye~L=","SPNtKy\\0jHw,S*uh7=C=","dp1}?XQ~=JU9GRKfN'D1","Q%1M&PKiX_E)Lme.t+Lm"])) (jP 50 (ai (n75 ["e9ZV_4:4r97Pn#iqTLA(","vCRt4FEHc6WdcNx}+eRD","lSe@i)|}{n2W\\XQfm;v$","OkHR?\\y'BB5xHjdPqMy<","hi*8/o8A@0`W)cx6,WUH","/uuz%u80Y$dxS=8$B8|R","r52.ifZPho,%T}y8+0iJ","5,#aR|RD.l@4NdWw@F'A","60l*T<771Oif/Zweb8(3","+=u(+.P5i}kCHd&(h^Yo",";'@\\Z^>jt]a#Co)>e%xP","0E3H*hb7Z9)GI9:3RpSA","VLP.28PGSJvC+5RcJK.%",";fQ+NvIA%WtfC.a([ew|","TkH6xN*VZ'rVcq'qd,s,","1N*@~/z0`)cCcrP/y<to","k9Ce05/B~kdjL$<1d,)/","6Ic@1s3NnVU)1LJ1DN4d","`a.<Lfv&8wEF;?q?6RmI","(}Y:D<r_sGv9jI}%9$Sa","FcSOpvTm5:>Hp#^~o4\\]","KeVkEEiKe0}5sXLF]\\>S","1d@b5kTOct;>A3t&}fKy","&UeaO\\k;b5HUX9Y/H}v=","D96tQAMc1=P~k`zuG5eW","u[o~typTBc&xB#I8rC1X","#OW}OVOm}]R_l@}\\JS``","MR^3K+dyKs`?kT"])) (jP 50 (jP 53 (wXO 0x5129810c20c72bf10e055f) (jP 26 wkq (jP 26 (wBn 0x68b4261c88432747e9d7fa) (jP 32 (ai (n75 [")wl<7zx}<DKX9WcU\\Q[Q","W}I$d[`B}0#8rY5?Xywm","HWCAKLz>e(iPV)uru.#R","H8%ZwIfAtU:KG,b^g@*{","&kN4X1ju,8z8<tD)/qR_","0_sLZ2#'}T[Xopj)AURU","hv>g,4M]$#O/H~qu9^86","h|vfSZfx~G+{+8*@\\(s]","h*]J8:G0<Q_uSX_G}L:y","MD5?(ybvdQQkN&k]#_$8","51hj),oQjxp[AV1l0"])) (ai (n75 ["3ql*;PcRZBi[X'.T3fv5","dOb:x=\\fvSCBL{J9p}p.","U9+m,pK*MRI6B~KKeN\\`","bYFSu`#bxZA:{pJ=n/Tb","\\CAE*{c}{1?,3@},Ao)R","}Ast1b/r+xv5M%=)hn_w","Wdean+?JtH@mi_f{wXyO","fCTLh^]]%?\\L=(P>my^`","h$tEdVN[Z_gJW##guY`X","/fdB<k,{2[WqG4[,,E&{","N|l)WS~1:Ep^tprL>4yQ","O;$mT1I_cvMiOK,eVZ,l","`PBNp|Gf.NWWr_R(=V6s","?qt(}qFFLVD\\SP2N0|&L","Q;#FD5^9<4DA;~5>k.;t","ouOak~P.7mofH^fMkYyh","YmB~rC;b5D*^&XJ'C?.l","OJf4vHf4Ed'o&zqAeHS5","V8k}b>KqKOn'4'j;2?X+","h]XH2lq{kob.|*sWW*kh",":c'A@D_?[Xb6IH[kqWpk","v#IaIjPy/`xT@V<(3Gv6","&j'uW^+h,{<IxS7hsyNM","qVdorGR>]+^GdjcEdI<.","HxooyZmiN+r6BOo(_O+t","6|tv|ocY8m;j&%ur=\\sI","r~r'XS,|Bgo\\XXob^pO^","T6X~~0lT^f&t&N@*JL}M","0ONFWkBbxko5[3`Wly(&","xZMGzJn/ZFx8/|.sCLLy","g3xG9~kbM)#lkuh>kY<e","XXcL%3dCaDPml^WAqi|G","mr2'\\FMx_Rp0FI+SjKMm","Vqnm*tQ]o5NmDdF;zZ]E","9lK;5p=_~ta;(.Qv,<>R","}lVqg[dp(k]h;3apFR>}",">*&9oj@=7CQI@eGmhDnX","F8i(`9uw@~T=)x\\s6[=f","z;sS~%jzAMP5M]3L}6iP","hOt{saF6.fyaDx5&^My[","KuE/N%r&649axg3Uc)y;","TYluD+0RRK[h~^%SpWC[",">(w"])))))) (ai (n75 ["3yAm49dj<@|Y+ngG,:$0","W{]zsa+uW?2dyx/`%hR$","B%r1vL/V6LAz'+ZHL(3o","VmsSg@HW`GnJs}#'O+~)","_.N]4x<b$yxYJ/_Ogvw|","p=g&5}uin2~:+5)(`n.O","1^Y$oA12oYLA\\E}hpuP)","\\\\{[NT[75$vlU]XvR%K;","^2J8>|;ht[(N&IE9ep1z","V^JF\\Pm^4E+z)J~X:_#\\","nCz})5O(|YV}62wcYe`#","#UlpXgdZVl^Gc^i>NdOZ","*h`;R##.8Cz>w:`KC?l{","@W=:aljNw_u53=8r#sYf","tHgy7>aP_I]K0.?hG(<*","22O7r\\WzF)'xfNbdj[I}","d+O'qr(7s$D=mRXyAcC7","vga:xMcp5WN~`HnC=XWF","c=S)0zJZy:<5;?$A<ea9","fxmdwYJqX*ii.sM\\R/2}","yjZDC(T`~I6[.\\/jJ.@l","zl1KTB$U{(cpS\\93Ef4L","hrs3vvRcSo4QKaR}OC>}","~*dC5v>SC;Ef~o<A9skA","augQBya192(q(0{WXx=D","tETDX_*/SXNZXy(vK5t#","8y~?UkxNu4?Bym}x{yzU","N>|3=(&bGm%#'M3N(v8I","fV$lm|z5_LEgnEJ9HtFW","CW{+}'N/PY?deV4zy<Ze","Jj8pN74I*?i(R{L0'.b|","beLy@'^'wXl1H}P*IR,M","XtwYDG%h4)4X%Lj'4AhS","*mO;iR+_39XGv5>Vk_if","'?`)lJr==sE<cyOGhB8O","7UG%Q_$'o<9.Dmrn`|BF","H(f:CicJT;\\Ne{^Bxrh(","%)Qed_$8D4oxnvEPyA|`","9?]zD^jyo$$fmW*5Sq#'",":~{Q~W%A@e@/iK^1Tez]","7)E7dau14(If/J9^6b@o","JQ.|vEIk_P2|gk7bm(.i","EH*)9*iC2=>.=NH@4^3H",">za*=T4<9TV?lfVA)jz"])))))
  ⟨⟨⟨⟨⟨e5,⟨c3,M⟩⟩,⟨⟨b1,n⟩,⟨Q,j0⟩⟩⟩,⟨⟨⟨P,h⟩,⟨g0,k2⟩⟩,⟨⟨e8,a3⟩,⟨E,K⟩⟩⟩⟩,⟨⟨⟨a6,⟨q,b6⟩⟩,⟨⟨y,f⟩,⟨D,v9⟩⟩⟩,⟨⟨⟨b9,d8⟩,⟨G,b3⟩⟩,⟨⟨ap,e6⟩,⟨t,a8⟩⟩⟩⟩⟩,⟨⟨⟨⟨a4,⟨a7,C⟩⟩,⟨⟨S,c8⟩,⟨W,w0⟩⟩⟩,⟨⟨⟨j,c4⟩,⟨h6,U⟩⟩,⟨⟨q1,t3⟩,⟨c2,b8⟩⟩⟩⟩,⟨⟨⟨⟨u3,p9⟩,⟨ubc,uCra⟩⟩,⟨⟨uAjw,ucp⟩,⟨aw,utp⟩⟩⟩,⟨⟨⟨uCrt,plusintI⟩,⟨aq,av⟩⟩,⟨⟨uCsA,uCsB⟩,⟨uCsC,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem K57 (r:Cell .ea o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .ea k l s a d o i b yy P R H T v):
 0<=3*k-2*s+1*a+2*d-1*o+9*i+1*H+2*v:=by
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
 have aB:=r.data.second_wronskian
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
 have aD:=r.h0
 have r35:=r.hc
 have aF:=r.tp
 have aA:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,aC,r46,r47,dy⟩:=r.ze rfl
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
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩⟩:=he
 subst zd
 refine ao (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) (rB:=((xr+uu)%4)) (rC:=((R-T+xr+uu)%4)) (rD:=((xr)%4)) (rE:=((-yy+g)%4)) (rF:=((yr)%4)) (rG:=((-yy+g+xr+yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aD;omega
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
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-aw;omega
 ·clear*-aC;omega
 ·clear*-aF;omega
 ·clear*-aA;omega
 ·clear*-r24;omega
 ·clear*-r18 r23 r44 r6 r7 r9;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r10 r21 r8 r9;omega
 ·clear*-r18 r25 r43;omega
 ·clear*-r18 aB r41 r43 r8;omega
 ·clear*-r8 tr;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-tz;omega
 ·clear*-ex ey je op we;omega
 ·clear*-previous;omega
 ·clear*-pc;omega
 ·clear*-pd;omega
 ·clear*-pe;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-ex na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf ap;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-r26 ap r0 r11;omega
 ·clear*-ap;omega
 ·clear*-ap av na nb nc nd ne nf;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-r0;omega
 ·clear*-;omega
 ·clear*-ap av na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-ap na nb nc nd ne nf ey eu r47;omega
 ·clear*-ap na nb nc nd ne nf ey eu r47;omega
 ·clear*-ap na nb nc nd ne nf ey eu r47;omega
 ·clear*-ap na nb nc nd ne nf ey eu r47;omega
 ·clear*-ap na nb nc nd ne nf ey eu r47;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionEa66
