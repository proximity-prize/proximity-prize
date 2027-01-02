import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CpBoost62
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.afJ
open ProximityPrize.SubmissionBinaryLower.ue5
open ProximityPrize.SubmissionBinaryLower.IntSum67.ah6
open ProximityPrize.SubmissionBinaryLower.IntSum67.kB
section ProofsCompanionEightF64
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private lemma mL4{k l s a d o z i b yy R H T g e m π₀ xr yr uu zz kO:ℤ}
 (w:0<=H)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (C:sX o g m)
 (y:0<=k+2*i-m)
 (t:0<=1+2*d-o)
 (A:aab a d o i)
 (r:GB g yy)
 (p:aP4 s l o)
 (W:0<=k+3*i+T)
 (D:CJ a i R m)
 (I:Dy k a R H xr)
 (E:tC k a R H xr)
 (d0:AD l a o R g yr)
 (K:BL a o R T g uu)
 (d1:DV a o yy R g zz)
 (u:agg uu zz yr)
 (x:afe k s a d o z i b)
 (J:aky k l s a d o z i H)
 (v:a6Z k z xr)
 (n:aKz k l s a d o z i b H R)
 (q:0<=1-b)
 (h:EZ b i)
 (c:0<=0-g+yy\/0<=g-yy-8)
 (j:0<=i):
 0<=7*k-9*s+2*a+3*d-2*z+24*i-8*b+1*R+2*H:=by
 by_contra! f;obtain h|h:=h;rcases p with p|p;obtain v|v:=v;linarith only[B,G,I,t,f,v,d2,x,p,h,j,w,y];linarith only[D,E,G,t,f,v,d2,x,p,h,j,w,y];linarith only[D,J,f,n,p,h,y];rcases p with p|p;obtain r|r:=r;linarith only[B,D,G,r,C,t,f,d2,p,q,h,w,y];obtain c|c:=c;linarith only[B,D,G,r,C,t,f,d2,p,q,h,c,w,y];obtain u|u:=u;linarith only[G,W,A,t,u,f,d1,d2,x,K,p,q,h,c,w,y];linarith only[G,V,r,A,t,u,f,d0,d1,d2,n,p,q,h,w,y];linarith only[B,f,n,p,h,w]
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO:ℤ}
set_option maxHeartbeats 7000000 in
lemma hPj(r:Cell .aaD o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(I:aaj .aaD k l s a d o i b yy P R H T v){n:Bool}
 (j:ulN .aaD n false (k+4*H) o l a g yy R T v w kO):
 0<=7*k-9*s+2*a+3*d-2*(a%2)+24*i-8*b+1*R+2*H:=by
 have c:=bu0 r I
 simp only[grade] at c
 have t:=r.data.site
 have K:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have L:=r.data.wronskian
 have M:=r.data.plane
 have p:=r.data.plane_upper
 have u:=r.data.determinant
 have S:=r.data.OU
 have U:=r.data.source
 have x:=r.data.second_source
 have V:=r.data.denominator
 have q:=r.data.second_factor
 have F:=r.data.second_wronskian
 have wa:=r.data.polar
 have A:=r.data.polar_lower
 have wb:=r.data.leading_odd
 have wc:=r.data.quartic
 have wd:=r.data.GW
 have wf:=r.data.second_companion
 have wg:=r.data.parity37
 have wh:=r.g0
 have wi:=r.g1
 have wj:=r.node
 have B:=r.par
 have wk:=r.s0
 have C:=r.ke
 have wl:=r.lI
 have D:=r.h0
 have wm:=r.hc
 have E:=r.tp
 have wn:=r.ro
 have wo:=r.one
 have wp:=r.sharp
 have wq:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wr:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=I.2 rfl
 obtain⟨pa,pc⟩:=old₁ true
 obtain⟨pb,pd⟩:=old₁ false
 simp only[Tag.FL,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have O:=old₂ (by simp[Tag.FL])
 simp only[Tag.FL,uey] at O
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have G:=spec.new
 simp only[Tag.extra] at G
 have N:=G
 subst zd
 obtain⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=j
 rw[show x₀=xr by lia,show y₀=yr by lia,show u₀=uu by lia,show z₀=zz by lia] at det
 simp only[unC,Bool.false_eq_true,if_false,if_true] at det
 obtain⟨a₀,a₁,a₂⟩:=det
 refine mL4 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (kO:=kO) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-D;lia
 ·clear*-r5;lia
 ·clear*-;lia
 ·clear*-;lia
 ·clear*-M;lia
 ·clear*-p L;lia
 ·clear*-u;lia
 ·clear*-x q;lia
 ·clear*-q r44 r6 r7;lia
 ·clear*-red;lia
 ·clear*-r47;lia
 ·clear*-E;lia
 ·clear*-p A L M;lia
 ·clear*-ex;lia
 ·clear*-ex;lia
 ·clear*-ey;lia
 ·clear*-eu;lia
 ·clear*-ez;lia
 ·clear*-tv;lia
 ·clear*-previous;lia
 ·clear*-pa;lia
 ·clear*-ex ey je op we;lia
 ·clear*-c;lia
 ·clear*-K t;lia
 ·clear*-K t;lia
 ·clear*-C B N op we je ex ey a₀ a₁ a₂;lia
 ·clear*-t;lia
end ProximityPrize.SubmissionBinaryLower.ubQ.KV
end ProofsCompanionEightF64
section ProofsCompanionEightB64
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private lemma mL3{k l s a d o z i b yy R H T g e m π₀ xr yr uu zz kO creditW restG restX restY:ℤ}
 (d4:0<=b)
 (n:0<=-i+e)
 (a0:0<=1-e)
 (w:0<=H)
 (r:0<=1-i-H)
 (c1:0<=-H+e)
 (G:0<=a-z)
 (V:0<=z)
 (B:0<=1-z)
 (d2:0<=m)
 (b6:sX o g m)
 (y:0<=k+2*i-m)
 (A:0<=-2*d+o)
 (F:0<=1+2*d-o)
 (a7:aab a d o i)
 (b4:0<=g)
 (a9:0<=yy)
 (a2:GB g yy)
 (v:0<=-l+2*s-o)
 (W:0<=k+3*i+T)
 (U:ajx l i o g m)
 (D:CJ a i R m)
 (a4:Dy k a R H xr)
 (E:tC k a R H xr)
 (d0:AD l a o R g yr)
 (c3:tO l a o R g yr)
 (d6:BL a o R T g uu)
 (d1:DV a o yy R g zz)
 (b2:aky k l s a d o z i H)
 (a6:0<=yy-g\/0<=-4-yy+g)
 (wa:aVQ k l a d o z i b R H)
 (Q:aqx e o d g)
 (wb:0<=-a-2*R-uu+o+2*g+T)
 (S:0<=a+R+zz-o-g-yy)
 (wc:0<=1-i)
 (h:0<=restY-(yr)+(-8)\/0<=(yr)-restY-(0))
 (p:0<=(-8)-(g-yy-restG+-2*(g-yy))\/0<=(g-yy-restG+-2*(g-yy))-(0))
 (q:0<=(-8)-(xr-restX+(2)*(R-T))\/0<=(xr-restX+(2)*(R-T))-(0))
 (O:0<=4-restG)
 (L:0<=4-restX)
 (M:0<=4-restY)
 (J:ab4 H)
 (C:aP1 restX)
 (u:0<=creditW-g+yy+restG)
 (N:0<=creditW-g+yy+zz+restX)
 (P:0<=creditW-g+yy+zz-yr+xr+restY)
 (I:0<=i)
 (j:0<=(-4)-(k-2*z+4*i)\/0<=(k-2*z+4*i)-(0))
 (t:0<=(0)-(k-2*z+4*i)\/0<=(k-2*z+4*i)-(4))
 (c:0<=xr-yr/\0<=yr-xr/\0<=-xr/\0<=restX-restY/\0<=restY-restX\/0<=-yr/\0<=yr/\0<=xr/\0<=-restY\/0<=-xr/\0<=xr/\0<=yr/\0<=-restX)
 (f:0<=uu-zz/\0<=zz-uu/\0<=yr-uu\/0<=zz-yr/\0<=yr-zz/\0<=uu-yr\/0<=uu-yr/\0<=yr-uu/\0<=zz-yr)
 (K:0<=(0)-(xr+uu-4*(R-T)+8*g)\/0<=(xr+uu-4*(R-T)+8*g)-(8)):
 0<=2*k-2*l+1*s-1*a+1*d-1*z+8*i+2*yy-1*R+1*creditW:=by
 by_contra! x;obtain p|p:=p;rcases U with U|U;obtain j|j:=j;linarith only[B,d2,I,j,y];obtain c|c|c:=c;linarith only[E,G,U,a0,a7,a9,F,x,c1,d0,d1,p,O,M,P,c,v];linarith only[E,G,U,a0,a7,a9,F,x,c1,d0,d1,p,O,P,c,v];linarith only[U,F,x,d1,d2,N,j,c,v,y];obtain f|f|f:=f;linarith only[B,G,U,a7,a9,F,x,c3,S,p,O,u,I,f,v,y];linarith only[B,G,U,a7,a9,F,x,c3,S,p,O,u,I,f,v,y];obtain c|c|c:=c;linarith only[B,G,U,a4,a7,a9,F,x,c3,d1,p,O,L,N,I,c,v,w,y];obtain K|K:=K;linarith only[B,a4,a9,b2,x,wb,p,O,u,I,c,f,K,v,w];linarith only[B,E,U,a7,a9,F,x,c3,d6,p,O,u,I,c,f,K,r,v,y];linarith only[B,G,U,a4,a7,a9,F,x,c3,d1,p,O,N,I,c,v,w,y]
 rcases U with U|U;obtain h|h:=h;obtain c|c|c:=c;rcases J with J|J;obtain q|q:=q;obtain f|f|f:=f;linarith only[B,E,U,a7,a9,b4,F,x,d6,S,p,q,L,J,u,I,c,f,v];linarith only[B,E,U,a7,a9,b4,F,x,S,h,p,M,J,u,I,c,f,v];linarith only[B,E,U,a7,b4,F,x,d1,d6,q,L,M,J,P,I,c,f,v];obtain f|f|f:=f;linarith only[B,E,U,a7,a9,F,x,wb,S,h,p,q,M,J,u,I,c,f,v];linarith only[B,E,U,a7,a9,F,x,wb,S,h,p,q,M,J,u,I,c,f,v];linarith only[E,G,U,W,F,x,d0,d1,wb,q,J,P,c,f,v];obtain q|q:=q;obtain f|f|f:=f;linarith only[B,E,W,a0,a7,a9,b4,F,x,c1,c3,d6,S,p,q,L,u,I,c,f,v]
 obtain Q|Q|Q:=Q;linarith only[c1,Q,J];linarith only[B,E,U,a0,a7,a9,b4,x,c1,Q,S,h,p,M,u,I,c,f,v];linarith only[B,E,U,a0,a7,a9,F,x,c1,Q,S,h,p,M,u,I,c,f,v];linarith only[B,E,W,a0,a7,b4,F,x,c1,c3,d1,d6,q,L,M,P,I,c,f,v];obtain f|f|f:=f;linarith only[B,G,W,a7,a9,F,x,c3,wb,S,h,p,q,u,I,c,f,v];linarith only[B,G,W,a7,a9,F,x,c3,wb,S,h,p,q,u,I,c,f,v];obtain j|j:=j;linarith only[B,d2,I,j,y];linarith only[G,W,a4,F,x,c3,d1,d6,q,L,J,N,j,c,f,v];linarith only[h,c];linarith only[h,M,c];rcases J with J|J;linarith only[B,D,E,U,a7,b2,F,x,d1,d4,h,J,P,wa,v,y];obtain j|j:=j
 linarith only[B,d2,I,j,y];obtain Q|Q|Q:=Q;linarith only[c1,Q,J];linarith only[E,U,V,a7,b4,x,d1,d2,Q,h,p,u,P,j,r,v,y];linarith only[E,U,V,a7,F,x,d1,d2,Q,h,p,u,P,j,r,v,y];obtain j|j:=j;linarith only[B,d2,I,j,y];obtain q|q:=q;obtain f|f|f:=f;linarith only[U,a4,a7,a9,b4,F,x,c3,d2,d6,S,p,q,L,u,j,f,v,w,y];obtain h|h:=h;linarith only[U,a7,a9,b4,F,x,c3,S,h,p,M,u,j,f,v,y];obtain Q|Q|Q:=Q;obtain t|t:=t;linarith only[D,E,a7,b4,F,x,c1,d1,d4,n,Q,h,p,u,P,t,wa,v,y];linarith only[D,U,a7,a9,b4,F,x,c1,c3,d4,n,Q,S,p,u,t,f,wa,v,y];linarith only[B,D,U,a7,a9,b4,x,c3,Q,S,p,u,I,j,f,v,y];linarith only[B,D,U,a7,a9,F,x,c3,Q,S,p,u,I,j,f,v,y]
 linarith only[U,a4,a7,b4,F,x,c3,d1,d2,d6,q,L,M,P,j,f,v,w,y];obtain t|t:=t;obtain c|c|c:=c;rcases C with C|C;linarith only[U,a4,a7,b2,F,x,c3,d1,C,N,j,c,v,w,y];obtain a2|a2:=a2;obtain f|f|f:=f;linarith only[a2,a9,wb,S,q,C,c,f];linarith only[B,W,a2,a4,a9,b2,F,x,c3,d4,wb,S,p,q,C,u,c,f,wa,v,w];rcases J with J|J;linarith only[A,B,E,G,a2,b2,d0,wb,q,J,C,I,t,c,f,v];linarith only[G,U,W,a4,F,x,c3,d1,q,L,J,N,j,c,v,y];obtain a6|a6:=a6;obtain f|f|f:=f;linarith only[a6,wb,S,q,C,c,f];linarith only[a6,wb,S,q,C,c,f];rcases J with J|J;linarith only[A,B,E,G,a2,a6,b2,d0,wb,q,J,C,I,t,c,f,v]
 linarith only[G,U,W,a4,F,x,c3,d1,q,L,J,N,j,c,v,y];linarith only[B,G,U,a6,a7,a9,F,x,d1,L,N,I,t,v,y];obtain Q|Q|Q:=Q;linarith only[E,U,W,a7,b4,b6,F,x,c1,c3,d1,d4,n,Q,p,q,u,N,t,c,wa,v];linarith only[U,a0,a7,b4,b6,x,c1,c3,d4,Q,p,u,t,c,r,wa,v,y];linarith only[B,G,U,a7,F,x,c3,Q,p,u,I,t,c,v,y];linarith only[U,a4,a7,b2,F,x,c3,d1,N,j,c,v,w,y];obtain f|f|f:=f;linarith only[B,D,U,a7,a9,b4,F,x,c3,S,p,u,I,t,f,v,y];linarith only[B,D,U,a7,a9,b4,F,x,c3,S,p,u,I,t,f,v,y];rcases C with C|C;obtain K|K:=K;obtain c|c|c:=c;linarith only[U,V,a4,F,x,c3,d1,wc,C,N,t,c,v,w,y];linarith only[B,a4,b2,b4,x,wb,p,u,I,c,f,K,v,w]
 linarith only[U,V,a4,F,x,c3,d1,wc,C,N,t,c,v,w,y];linarith only[B,D,E,U,a0,a7,b4,F,x,c1,c3,d6,p,u,I,f,K,v,y];obtain h|h:=h;obtain c|c|c:=c;obtain Q|Q|Q:=Q;linarith only[U,V,a4,F,x,c3,d1,n,Q,L,N,t,c,v,w,y];linarith only[U,V,a4,x,c3,d1,Q,wc,L,N,t,c,v,w,y];obtain a2|a2:=a2;linarith only[a2,Q];obtain a6|a6:=a6;linarith only[a2,a6,Q];linarith only[G,U,a4,a6,a7,a9,F,x,c3,d1,L,N,t,c,v,w,y];linarith only[h,c];linarith only[C,c];obtain c|c|c:=c;linarith only[h,C,c];obtain K|K:=K;linarith only[B,a4,b2,b4,x,wb,p,u,I,c,f,K,v,w];linarith only[B,E,U,a7,b4,F,x,c3,d6,p,u,I,c,f,K,r,v,y];linarith only[C,c]
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO:ℤ}
set_option maxHeartbeats 7000000 in
lemma hPi(r:Cell .aaD o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(S:aaj .aaD k l s a d o i b yy P R H T v)
 (t:ulN .aaD false true (k+4*H) o l a g yy R T v w kO):
 0<=2*k-2*l+1*s-1*a+1*d-1*(a%2)+8*i+2*yy-1*R+1*w:=by
 have p:=b2C r S
 have u:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have N:=r.data.wronskian
 have U:=r.data.plane
 have x:=r.data.plane_upper
 have B:=r.data.determinant
 have C:=r.data.OU
 have F:=r.data.source
 have A:=r.data.second_source
 have D:=r.data.denominator
 have q:=r.data.second_factor
 have wa:=r.data.second_wronskian
 have wb:=r.data.polar
 have E:=r.data.polar_lower
 have wc:=r.data.leading_odd
 have wd:=r.data.quartic
 have wf:=r.data.GW
 have wg:=r.data.second_companion
 have wh:=r.data.parity37
 have G:=r.g0
 have wi:=r.g1
 have I:=r.node
 have c:=r.par
 have wj:=r.s0
 have j:=r.ke
 have wk:=r.lI
 have K:=r.h0
 have L:=r.hc
 have M:=r.tp
 have wl:=r.ro
 have wm:=r.one
 have wn:=r.sharp
 have wo:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wp:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=S.2 rfl
 obtain⟨pa,pc⟩:=old₁ true
 obtain⟨pb,pd⟩:=old₁ false
 simp only[Tag.FL,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have V:=old₂ (by simp[Tag.FL])
 simp only[Tag.FL,uey] at V
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have O:=spec.new
 simp only[Tag.extra] at O
 have n:=O
 subst zd
 obtain⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=t
 rw[show x₀=xr by lia,show y₀=yr by lia,show u₀=uu by lia,show z₀=zz by lia] at det
 simp only[unC,Bool.false_eq_true,ite_false,ite_true] at det
 obtain⟨a₀,a₁,a₂,a₃,a₄,a₅⟩:=det
 refine mL3 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (kO:=kO) (creditW:=w) (restG:=((g-yy)%8)) (restX:=((xr)%8)) (restY:=((yr)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r3;lia
 ·clear*-u;lia
 ·clear*-u;lia
 ·clear*-K;lia
 ·clear*-L;lia
 ·clear*-hh;lia
 ·clear*-r5;lia
 ·clear*-;lia
 ·clear*-;lia
 ·clear*-U;lia
 ·clear*-x N;lia
 ·clear*-B;lia
 ·clear*-A q;lia
 ·clear*-A q;lia
 ·clear*-q r44 r6 r7;lia
 ·clear*-G;lia
 ·clear*-D;lia
 ·clear*-red;lia
 ·clear*-r45;lia
 ·clear*-M;lia
 ·clear*-C N;lia
 ·clear*-x E N U;lia
 ·clear*-ex;lia
 ·clear*-ex;lia
 ·clear*-ey;lia
 ·clear*-ey;lia
 ·clear*-eu;lia
 ·clear*-ez;lia
 ·clear*-pa;lia
 ·clear*-ex ey je op we;lia
 ·clear*-p;lia
 ·clear*-I r44 q u;lia
 ·clear*-eu;lia
 ·clear*-ez;lia
 ·clear*-u;lia
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;lia
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;lia
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;lia
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;lia
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;lia
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;lia
 ·clear*-;lia
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;lia
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;lia
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;lia
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;lia
 ·clear*-u;lia
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;lia
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;lia
 ·clear*-tx ty tz;omega
 ·clear*-tu tv tw;lia
 ·clear*-j c n op we je ex ey a₀ a₁ a₂ a₃ a₄ a₅;lia
end ProximityPrize.SubmissionBinaryLower.ubQ.KV
end ProofsCompanionEightB64
section ProofsCompanionQb65
section UnitCompanionNq65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
set_option maxRecDepth 19000
private def lF:=IZ jP (fun i=>[gUe,kYt,kYu,kAs,kYv,kYw,dTu,kYx,kYy,kYz].getD i gUe) (fun i=>[(wDg),(wAy),(wDf),(wBu),(wBC),(wAT),(wCs),(wBz),(wI7),(wGP),(wBf),(wJj),(wBw),(wAo),(wBe),(wGq),(wBO),(wIf),(wJ4),(wKF),((fun t=>jD (t%268435456) (t >>> 28))),(wB5),(wB6),(wAw),(wC),(wUM),(wG3),(wBh),(wMJ),(wS),(wMI),(wTd),(wPh),(wBs),(wAk),(wD1),(wA),(wBB),(wDF),(wRb),(wKR),(wKg),(wCH),(wIk),(wYI),(wAb),(wA0),(wBq),(wMu),(wCl),(wCY),(wEr),(wAW),(wAd),(wD5),(wDt),(wDs),(wAU),(wAq),(wCT),(wKi),(wAM),(wAg)].getD i (wDg)) (wDg) 7 4 6
set_option maxHeartbeats 140000000 in
private lemma mNh{k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE exc:ℤ}
 (L:0<=i)
 (V:0<=b)
 (F:0<=-i+e)
 (c2:0<=1-e)
 (j:0<=H)
 (c3:0<=1-i-H)
 (d4:0<=-H+e)
 (b2:0<=a)
 (d9:0<=a-z)
 (a0:0<=z)
 (h3:0<=1-z)
 (e2:0<=m)
 (a9:sX o g m)
 (h:0<=k+2*i-m)
 (p:0<=-2*d+o)
 (e7:0<=1+2*d-o)
 (h9:0<=y)
 (I:0<=1-y)
 (a5:0<=g₁)
 (A:Dh a o i y)
 (c8:0<=g)
 (a1:0<=zd)
 (G:0<=yy)
 (q:0<=-d+P)
 (x:0<=d+P)
 (b0:ae7 i R g P a o m y)
 (r:0<=k+3*i+T)
 (K:ajx l i o g m)
 (t:sR l i m)
 (c1:CJ a i R m)
 (c:AU s R zd T g₁)
 (c0:RY a d o R g g₁ i e m)
 (D:MR g a d i e m g₁)
 (b1:Dy k a R H xr)
 (a7:tC k a R H xr)
 (c4:AD l a o R g yr)
 (n:tO l a o R g yr)
 (b3:BL a o R T g uu)
 (b4:GC a o R T g uu)
 (E:0<=a-o-yy+R-g+zz)
 (b7:Qj uu zz yr)
 (C:Gp yr uu zz)
 (M:0<=1+w)
 (Xh:CB k l s a d o z i b P)
 (d2:0<=1-rA)
 (c6:0<=w+rA)
 (e5:0<=rB)
 (W:0<=1-rB)
 (U:0<=1-rC)
 (v:ahf w yr rB zz rC)
 (c7:Ms d)
 (B7:oS yr)
 (d6:oS i)
 (x1:auv k o R rA)
 (j9:avs d o)
 (B5:aFG a z H)
 (j6:av6 k xr rB)
 (w2:awC g g₁)
 (u5:arO d R P)
 (Q9:eU2 k d z P rB)
 (A2:0<=-2-2*k-2*R-2*T-2*g₁\/0<=2*k+2*R+2*T+2*g₁)
 (N:Tp k l s d o i P R H w)
 (B:UE k l s a d z i b P R T w)
 (O:0<=1-i)
 (Q:0<=1-b)
 (wc:ace e g y)
 (wa:Gk e g₁ o d)
 (S:Ll e g₁ o d)
 (wb:0<=1+o)
 (f:bZo b m k i)
 (u:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<=-o-2*g+m+i+a+2*R):
 0<=7*k-3*l-6*s+1*a+3*d-1*z+25*i-1*b+3*P-2*R+2*w:=by
 by_contra! J
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.Ci
  (ebg k l s a d o z i b yy R H T w g e m π₀ xr yr uu zz y g₁ zd P rA rB rC rD rE exc)
   jF2
  (jP 30 (lF 0xd0c45098c4ce200f84c721a21e45617c50263a1fcc5d2afc160fd49daa4b888038b899c8d51e22123a45d2c26393e0d9d755607bc301b8b5fa1840b85709639c5b84504a11c0ad0be8660bc6f8e27dc8dca87f0722f76524a205e071885c185498780c1444c727ec6ec5c7e557e0b84f9415d269324c133c02d67a8c78a18a7ad4717f4999e6abf03de1987d91ab64f0c944ce02c258819b06395fc27e71f8220ba915af0000b09b8b4bc00406e7102b86b89078672bee5b7543f0620f62321b6a285822e069d000000891b1399f68d053b5101ef0b40e28213) (jP 30 (lF 0xd0d8c8d45a4ef3842d2002328a6758400491e73fe30642f9cfc15a5d485d22a0c400c0644b4458c24a680b4114a8036c34404c854e7fcc014a96aa2f83f4795ad0000b11b8346109b87828606e6e07003040747e603006537543f0708716d840b98a01a1f42870d41a828e18f0c8248eafebe70fe0bcfe6b2353a564b841a00c3430904845c0ec3c283bb38bf3a4a11f9c3f05e77326c6e47a5bdff0566b878f0d41783161b82b01a24c443391f5b0bd68f20990e0debd95f86336c1f5e1ac16434786303f119e3a79c9fe6054c1784af9ebc84321e99d1d2dde7c22da9481451c2f423c65c2200ec9bce57ea8f6807da390b64392f92a4e97a4600202e26e23660850e06e0867b21a801296a717e548456dd50fc1c17cc9ba3d2df0b02c03f618f1e45022c2b615906884e443391f5b0aad1e4264382bbda04286024ce57f12140e8c8304f244d0022dc01c0948bc05d2b847c3740bccf02f0428c8ce5fcd811a97aaef83c23821f) (jP 52 (lF 0x19189c439ba2007a130e01c83a1b8740108a36d399fda1d0352778318ba938874800d0b4261c039074370e8021146da733fb43a4694ef06317766a3632726655d23141a41244258284c14d8eec0e2b7008dcfd3aa804a0be7568b26f8b015643943a2321412025052fc6b9bafa5000061804c4a5853613c3cfa9c857484c09f3048023239c38110ec7150147ce37cb9cb49740a015c473643d83d3d15d226009fb03808c81a31eb08502ec851f38df28f2ce3d15815c4d0c878ff4082828484744e3aa4cc8900181b9befc09990ac0780138a0990a5efcb041f11e2c9e306ab21246ae048c39c9bef2fc233a233019c8a36047bc688c2e89a0a2033e25bbc4a200d3aa4cc88500089537df28265c2b01e004e282642d73e12441439012c76c8c1c84726a84ba9a14120cf9baf8120e42c0be17c09c20318b02990d1be7c205a8712513b19d2243871ac1e6ebf26ed1a021f87e51037e19b5cfa202ed1d5264c288d8005e713f8aab0812c03c008e282643067c20612439012c78c3eea3a400e2a508c5c044840da6ebe55486f62a880385413f90c17ec28c9df0c635870a6410605b69baf94a30d9f116e2c0322167219adc631ae74983174591518c41cb5a6ebcd4c6bd22b7354894256067c3557f401036520532ca334a31d2f8c26e72893d80602c6054a71678b713a392c127070800461f2cb9c5f535f939ec0a7c2c4f822d) (jP 67 (wC 0xc04868886) (jP 67 (jP 66 (wC 0xc04868884) (jP 65 (wC 0xc04868882) (jP 49 (jP 27 (jP 53 (jP 41 (wD1 0xc40204002742af001c3fdc438ab15b) (wBw 0xc900229300406213dc5e93150e801603dc7172620e212a3a5f90b7baa2fe)) (jD 800139 0x708d94206e52429df8713f2db969624fb)) (lF 0x229da30c901a9c9d07203389929e04194838686f3e955804606646e237040cb1190b6435e7b32b04d8a423da011c55e2533088b2c2921af11984ac5c0a000c74e27f2dec9af56590b21f71dc140b80bfb8c3028e446198b8f385bb3639bdead90aa630f189b1d48011e4009f0f5b8b0033c48df9406fc01629e10d0d0b467948646dcac203f1c0f86e6270985b82a5413e619680df887b73e8589877088e40a210b9a4381431c1c8f971c0382d1607782d5f9a28f4fe181a8ec18614393050b0241c389f8619e520320bca192321aebe09b1985e38898e017e5d4987ccd0a789380206459c1fc038e15211af222c30f8b905d6441d3a90a8020497711a960268771320d40c981084604e3fdb18816d3ba99f06f9f748a508ac6d03d1788f7856041966f3f81b8e1b0d05111e8bce586f14e1590d72f2a2f1d7f29c99e660c41711c080e46f3ee03868218ef45e84837c5e0ab21b21f124d4d509fd904c020583c6f3f00c1b1003856c49c383d893096435c7b209722240569894939c3fb026d419c9bc7e082a645948174026e26901c57054d09c83af0a800d31900a430a0aca7f0affa4381ad70de3f4c6071b38c1a32008260b09d4e6e12441439012c7c4dce26c52770c45206f3e0a385800a801b15b09b0e73900e90d81be2b78fb60cdf855c72cb07a84f419a39c1f9658a73cede4efa165e19cf2593225dfd40f9d22a28f901af2715a9ac329c170928ddfd52093a5b00d1520b7224e84809789f6179e440bbcb8117d937a90cb830946efec8192c022e0ba280bc5c18f2170fd9b0d052004c3cf0d0db2c9f034264ddbfaab20ffe1c919e8a019e4b7c803118483f53b638101b1e11478988165465c4be06c0365e15101e06ebe95554c022f0e58d02428f41400a3c5520d97c8a16f84d1279d9d813b1836287b140d8af79d80580498ec0dd7d804a893ca5279a3b190ceec19ddc4ec41a297914ace5381f1030dfc0fe12938d85b421017f10f847c29a15324b1c4ff69ce52a687f4f6934f223d7d01aa6c4c9b48788942638a3a22a162e1e379fc4dac0bc88087f0c724206fc39abc65042c749b850167c184c446f3e058e0a8085a083716d85d4f56900a90a014e2a993d3c2cc41823b68c9d4e0ff6c2eb6753269d060e1eb62527b10a8ed919087ce915147c7a400ce79a9b264f0941459251bbfae07814a34001a46e8a404bc59b61d99dd18e4f4c9cfbd888e829928ddfd703260043ab202f12fb0b47e8e76216edae31603ec2828ea5a1163363de22271beac12f42011fc1b4fdd22a2a32047cd48e8378608381f0048a1a274560bf8259bbb5d6a49bb2152703e9021430062a45a2b05c5b6134dc8f3e82ded8b1d807ecb0a3d4b612020290f7ce4fd140e7a47047f83697b268c1017dec63080d14c4cfb2e1dc1c8e07d214f9e221c46a53e2d361b9bcdc8088a01a4e5b)) (lF 0x101b0da30c9aae006096b111e8881a23c888ee510dd8c7a8144796cc23741644896e3b31bcfbd89397c4b72447810fd986ed657b0af4067c65f78b12306264034c449e0770a0a680424082830de7c913f14e103b913c871e74a1422866a1c8006871424dac2bd0a1d0e8900e0fdd0ae6c0c443cae62edb0f4ce4428a68e41068e288e1072c2b2147414470e27f2d8b111e59629b61b77cd18e4ee200f84c720d61007038cc2a1a188defeb8f42f0d7e0c3ae0b)))) (wAg 0x3011a012707f4eb4))))))
  ⟨⟨⟨⟨⟨⟨L,V⟩,⟨F,c2⟩⟩,⟨⟨j,c3⟩,⟨d4,⟨b2,d9⟩⟩⟩⟩,⟨⟨⟨a0,h3⟩,⟨e2,a9⟩⟩,⟨⟨h,p⟩,⟨e7,⟨h9,I⟩⟩⟩⟩⟩,⟨⟨⟨⟨a5,A⟩,⟨c8,a1⟩⟩,⟨⟨G,q⟩,⟨x,⟨b0,r⟩⟩⟩⟩,⟨⟨⟨K,t⟩,⟨c1,c⟩⟩,⟨⟨c0,D⟩,⟨b1,⟨a7,c4⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨n,b3⟩,⟨b4,E⟩⟩,⟨⟨b7,C⟩,⟨M,⟨Xh,d2⟩⟩⟩⟩,⟨⟨⟨c6,e5⟩,⟨W,U⟩⟩,⟨⟨v,c7⟩,⟨B7,⟨d6,x1⟩⟩⟩⟩⟩,⟨⟨⟨⟨j9,B5⟩,⟨j6,w2⟩⟩,⟨⟨u5,Q9⟩,⟨A2,⟨N,B⟩⟩⟩⟩,⟨⟨⟨O,Q⟩,⟨wc,wa⟩⟩,⟨⟨S,wb⟩,⟨f,⟨u,J⟩⟩⟩⟩⟩⟩⟩
  (by decide+kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO:ℤ}
set_option maxHeartbeats 7000000 in
lemma eOH(r:Cell .nq o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(J:aaj .nq k l s a d o i b yy P R H T v)
 (exc:ℤ)(we:0<=exc)(wf:e=1->i=0->H=0->0<a->1<=exc):
 0<=7*k-3*l-6*s+1*a+3*d-1*(a%2)+25*i-1*b+3*P-2*R+2*w:=by
 have n:=aXH r J
 simp only[grade] at n
 have p:=a2B r J
 have q:=r.data.site
 have U:=r.bs
 have I:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have A:=r.data.wronskian
 have r9:=r.data.plane
 have t:=r.data.plane_upper
 have B:=r.data.determinant
 have C:=r.data.OU
 have u:=r.data.source
 have D:=r.data.second_source
 have K:=r.data.denominator
 have c:=r.data.second_factor
 have E:=r.data.second_wronskian
 have L:=r.data.polar
 have M:=r.data.polar_lower
 have wg:=r.data.leading_odd
 have wh:=r.data.quartic
 have wi:=r.data.GW
 have N:=r.data.second_companion
 have wj:=r.data.parity37
 have O:=r.g0
 have S:=r.g1
 have x:=r.node
 have wk:=r.par
 have wl:=r.s0
 have G:=r.ke
 have V:=r.lI
 have W:=r.h0
 have F:=r.hc
 have wa:=r.tp
 have wm:=r.ro
 have wn:=r.one
 have wb:=r.sharp
 have wc:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wd:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46⟩:=r.nz rfl
 have j:=J.1 rfl
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he
 refine mNh (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((xr+uu)%2)) (rB:=((xr)%2)) (rC:=((-yy+g)%2)) (rD:=((yr)%2)) (rE:=((-yy+g+xr+yr)%2)) (exc:=exc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-q;omega
 ·clear*-U;omega
 ·clear*-q;omega
 ·clear*-q;omega
 ·clear*-W;omega
 ·clear*-F;omega
 ·clear*-hh;omega
 ·clear*-I;omega
 ·clear*-I;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-t A;omega
 ·clear*-B;omega
 ·clear*-D c;omega
 ·clear*-D c;omega
 ·clear*-u;omega
 ·clear*-u;omega
 ·clear*-S;omega
 ·clear*-r6 r7;omega
 ·clear*-O;omega
 ·clear*-K;omega
 ·clear*-wd;omega
 ·clear*-r43;omega
 ·clear*-r44;omega
 ·clear*-r46 r7 A;omega
 ·clear*-wa;omega
 ·clear*-C A;omega
 ·clear*-t C A r9;omega
 ·clear*-t M A r9;omega
 ·clear*-c N;omega
 ·clear*-c E wb A;omega
 ·clear*-c E wc;omega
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
 ·clear*-j;omega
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
 ·clear*-G;omega
 ·clear*-;omega
 ·clear*-r45;omega
 ·clear*-ex r45;omega
 ·clear*-na G;omega
 ·clear*-n;omega
 ·clear*-p;omega
 ·clear*-q;omega
 ·clear*-U q;omega
 ·clear*-q x;omega
 ·clear*-q x c;omega
 ·clear*-q x c;omega
 ·clear*-q r7 r6 I u;omega
 ·clear*-V q U I B;omega
 ·clear*-L A;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.KV
end UnitCompanionNq65
section UnitCompanionHb65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private lemma mNg{k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC:ℤ}
 (h:0<=i-b)
 (q:0<=-i+e)
 (y:0<=1-e)
 (K:0<=H)
 (p:0<=a-z)
 (J:0<=1-z)
 (D:0<=m)
 (U:sX o g m)
 (G:0<=k+2*i-m)
 (A:0<=1+2*d-o)
 (V:0<=g)
 (x:0<=yy)
 (L:GB g yy)
 (t:0<=-l+2*s-o)
 (e2:0<=-d+o-z+i)
 (d0:0<=k+3*i+T)
 (M:ajx l i o g m)
 (n:AU s yy R T g)
 (I:bZ7 a d o R g i e m)
 (S:Dy k a R H xr)
 (Q:tC k a R H xr)
 (P:BL a o R T g uu)
 (O:GC a o R T g uu)
 (N:0<=a-o-yy+R-g+zz)
 (E:DV a o yy R g zz)
 (W:axK k l s a d o z i b yy H v)
 (F:axL k l s a d z i b yy v)
 (l6:0<=rB)
 (h3:0<=2-rB)
 (e7:ak6 k z)
 (e5:bv5 uu rB)
 (g4:aHQ k a zz)
 (r:0<=2*k-l-s+a+2*d-o-z+7*i-3*b+2*yy+v)
 (u:Ha a e i m k z)
 (w:aqx e o d g)
 (B:0<=(0)-(R-1*T+xr+uu)\/0<=(R-1*T+xr+uu)-(4))
 (C:eU4 g xr rB)
 (f:0<=i)
 (c:0<=2*o+4*g-3*m\/0<=o+2*g-m-i-a-2*R/\0<=-o-2*g+m+i+a+2*R):
 0<=2*k-1*l-1*s+1*a+2*d-1*o-2*z+8*i-3*b+2*yy+1*H+1*v:=by
 by_contra! j
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.Ci
  (ebZ k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA rB rC)
   jF3
  (jP 29 (wQl 0x4db8214f2fdd) (jP 16 (jD 795788 0x1bb215802f189382081a9373c5f31010f) (jP 38 (jP 34 (jP 33 (wDS 0x2d89f81810570ac2b07cecfc0de0438cd0) (jP 33 (wG6 0xe31149ec061c6020709f3b3f0240e98d0) (jP 33 (wNq 0xac17980c7401028581e767e03b020c1870) gZp))) (jP 34 (wDf 0x119972a7e09228c081189f3b3f03c40cd0) (wDf 0x119972a8601228c081189f3b3f03c40cd0))) (jP 35 (wMx 0x2e090910401445a4f3b3e5294b9010f) (jP 31 (jP 36 (jP 18 (jD 1201168 0x117eadb310e02a4a1a2bbe06f1c8a6e8abceecbc648811fec65020f) (wRr 0x303cf5c23c4a06246b086600fea70c039249f1639d9e3891e047ce2b8087)) (jP 30 (jP 12 (wQb 0x155b3a2bc028690907908ae62e9d1a19057a5139d9fd87207932d68cdfc) (jP 18 (wB4 0xe2d4d60688840c978109711f253cecfa0922015b0933ac) (jP 33 (jD 1070354 0x33ad95ae41c43386356e09ecb9d1df4b2f765f30c70da1a193064b3c58) (jP 33 (jD 795924 0x716eb3e181ab1bf19bee508b081a08f765fd24c17e3de32b90347578) (jP 33 (wbT 0x5acda8a370e7e841681e379d9f11313012cec) gZp))))) (jP 17 (wHK 0x108a16409a3a001173c5ead811f) (jP 17 (jD 803858 0x18761da1cc62b30b0f4761c0a8ec9d159eecbf0c6047fa12020f) (jD 803858 0x4fd6ee8cccfe505b9dc38101c7130d757eecbf482bf019ff022f))))) (wJW 0x714914158654588261cb9d9f4cb8810f))))))
  ⟨⟨⟨⟨⟨h,q⟩,⟨y,⟨K,p⟩⟩⟩,⟨⟨J,D⟩,⟨U,⟨G,A⟩⟩⟩⟩,⟨⟨⟨V,x⟩,⟨L,⟨t,e2⟩⟩⟩,⟨⟨d0,M⟩,⟨n,⟨I,S⟩⟩⟩⟩⟩,⟨⟨⟨⟨Q,P⟩,⟨O,⟨N,E⟩⟩⟩,⟨⟨W,F⟩,⟨l6,⟨h3,e7⟩⟩⟩⟩,⟨⟨⟨e5,g4⟩,⟨r,⟨u,w⟩⟩⟩,⟨⟨B,C⟩,⟨f,⟨c,j⟩⟩⟩⟩⟩⟩
  (by decide+kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO:ℤ}
set_option maxHeartbeats 7000000 in
lemma jTx(r:Cell .hb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(V:aaj .hb k l s a d o i b yy P R H T v):
 0<=2*k-1*l-1*s+1*a+2*d-1*o-2*(a%2)+8*i-3*b+2*yy+1*H+1*v:=by
 have c:=dNX r V
 simp only[grade] at c
 have p:=r.data.site
 have r3:=r.bs
 have F:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have x:=r.data.wronskian
 have r9:=r.data.plane
 have A:=r.data.plane_upper
 have q:=r.data.determinant
 have B:=r.data.OU
 have C:=r.data.source
 have t:=r.data.second_source
 have D:=r.data.denominator
 have j:=r.data.second_factor
 have E:=r.data.second_wronskian
 have G:=r.data.polar
 have wa:=r.data.polar_lower
 have wb:=r.data.leading_odd
 have wc:=r.data.quartic
 have wd:=r.data.GW
 have I:=r.data.second_companion
 have K:=r.data.parity37
 have L:=r.g0
 have wf:=r.g1
 have M:=r.node
 have u:=r.par
 have wg:=r.s0
 have n:=r.ke
 have wh:=r.lI
 have N:=r.h0
 have wi:=r.hc
 have O:=r.tp
 have wj:=r.ro
 have wk:=r.one
 have S:=r.sharp
 have wl:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wm:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=V.2 rfl
 obtain⟨pa,pc⟩:=old₁ true
 obtain⟨pb,pd⟩:=old₁ false
 simp only[Tag.FL,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.FL])
 simp only[Tag.FL,uey] at pe
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have U:=spec.new
 simp only[Tag.extra] at U
 obtain⟨⟨na,nb,nc,nd,ne,nf⟩,ng,⟨nh,ni⟩⟩:=U
 subst zd
 refine mNg (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r3;omega
 ·clear*-p;omega
 ·clear*-p;omega
 ·clear*-N;omega
 ·clear*-F;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-A x;omega
 ·clear*-q;omega
 ·clear*-t j;omega
 ·clear*-L;omega
 ·clear*-D;omega
 ·clear*-red;omega
 ·clear*-r45;omega
 ·clear*-p C t j r44 F r6 r7;omega
 ·clear*-O;omega
 ·clear*-B x;omega
 ·clear*-j I r43;omega
 ·clear*-j E S r43 x;omega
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
 ·clear*-c;omega
 ·clear*-K n p q;omega
 ·clear*-M r44 j p;omega
 ·clear*-n u na nb nc nd ne nf ng op we je ex ey;omega
 ·clear*-n u na nb nc nd ne nf ng op we je ex ey;omega
 ·clear*-p;omega
 ·clear*-G x;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.KV
end UnitCompanionHb65
section UnitCompanionQb65
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
open O5
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private lemma mNl{k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC:ℤ}
 (G:0<=i)
 (I:0<=-i+e)
 (Q:0<=1-e)
 (y:0<=H)
 (E:0<=a-z)
 (e1:0<=1-z)
 (L:0<=m)
 (U:0<=k+2*i-m)
 (M:0<=1+2*d-o)
 (u:aab a d o i)
 (B:0<=g)
 (C:0<=yy)
 (j:0<=-l+2*s-o)
 (W:0<=-d+o-z+i)
 (A:0<=k+3*i+T)
 (r:sR l i m)
 (P:auw k a R H l o g)
 (V:Dy k a R H xr)
 (D:tO l a o R g yr)
 (S:BL a o R T g uu)
 (d9:0<=a-o-yy+R-g+zz)
 (h:DV a o yy R g zz)
 (w:Pq xr yr)
 (K:Gp yr uu zz)
 (d2:0<=1+yy+v-g)
 (F:PD yy v g zz)
 (J:0<=k-2*s+a+2*d-z+6*i-2*b+4*yy+2*v)
 (t:0<=1-rB)
 (N:0<=yy+v-g+zz+rB)
 (x:oS H)
 (O:aHQ k z rB)
 (d1:cD9 k z rB)
 (p:0<=2*k-2*l-a+2*o+10*i-3*b+4*yy-2*R+2*v)
 (q:Ha a e i m k z)
 (c:ab4 i)
 (f:0<=b):
 0<=1*k-1*l+1*o-2*z+5*i+2*yy-1*R+1*v:=by
 by_contra! n
 exact ProximityPrize.SubmissionBinaryLower.IntSum67.Ci
  (ebY k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rB rC)
   jF4
  (jP 34 (jP 23 (jP 22 (jP 30 (jP 16 (jD 398226 0x38700fe1684050f138003c7fd9a150087) (jP 29 (wUG 0x2c03f403432c52478bcdc1aac0087) (jD 263055 0x40575a5081380042d3c5fa840b7))) (wP0 0x5d6450402650cb3c3e320816f)) (wOf 0xa1613204683822004c1e1fb481016f)) (wbb 0xd86d1560528b2037861cb85043c7db015f80bf)) (jP 31 (wFr 0x175951e1c13c9e01ff) (jP 22 (jP 23 (wVu 0x18453450402650cf07e43a0816f) gZq) (jP 33 (jP 23 (jD 668308 0x99401f5c458026024402832c05151dfed29a00f81005b) gZq) (jP 33 (jD 668555 0x13148a2e69d54015f8f0f8c22680ff) (jP 33 (wEc 0x1e1a10e54489061800ba09159dffa82eb016f) (jD 262791 0x94018e8a3bfc087)))))))
  ⟨⟨⟨⟨⟨G,I⟩,⟨Q,y⟩⟩,⟨⟨E,e1⟩,⟨L,⟨U,M⟩⟩⟩⟩,⟨⟨⟨u,B⟩,⟨C,j⟩⟩,⟨⟨W,A⟩,⟨r,⟨P,V⟩⟩⟩⟩⟩,⟨⟨⟨⟨D,S⟩,⟨d9,h⟩⟩,⟨⟨w,K⟩,⟨d2,⟨F,J⟩⟩⟩⟩,⟨⟨⟨t,N⟩,⟨x,⟨O,d1⟩⟩⟩,⟨⟨p,q⟩,⟨c,⟨f,n⟩⟩⟩⟩⟩⟩
  (by decide+kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w kO:ℤ}
set_option maxHeartbeats 7000000 in
lemma jTz(r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(K:aaj .qb k l s a d o i b yy P R H T v):
 0<=1*k-1*l+1*o-2*(a%2)+5*i+2*yy-1*R+1*v:=by
 have c:=dNU r K
 simp only[grade] at c
 have n:=r.data.site
 have r3:=r.bs
 have L:=r.data.leading
 have M:=r.data.middle
 have N:=r.data.factor
 have O:=r.data.wronskian
 have S:=r.data.plane
 have t:=r.data.plane_upper
 have p:=r.data.determinant
 have u:=r.data.OU
 have x:=r.data.source
 have q:=r.data.second_source
 have A:=r.data.denominator
 have j:=r.data.second_factor
 have U:=r.data.second_wronskian
 have V:=r.data.polar
 have F:=r.data.polar_lower
 have wa:=r.data.leading_odd
 have wb:=r.data.quartic
 have wc:=r.data.GW
 have wd:=r.data.second_companion
 have B:=r.data.parity37
 have C:=r.g0
 have wf:=r.g1
 have wg:=r.node
 have wh:=r.par
 have wi:=r.s0
 have D:=r.ke
 have wj:=r.lI
 have E:=r.h0
 have wk:=r.hc
 have G:=r.tp
 have wl:=r.ro
 have wm:=r.one
 have wn:=r.sharp
 have wo:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wp:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=K.2 rfl
 obtain⟨pa,pc⟩:=old₁ true
 obtain⟨pb,pd⟩:=old₁ false
 simp only[Tag.FL,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have I:=spec.new
 simp only[Tag.extra] at I
 obtain⟨na,nb,⟨nc,nd⟩⟩:=I
 subst zd
 refine mNl (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-n;omega
 ·clear*-n;omega
 ·clear*-n;omega
 ·clear*-E;omega
 ·clear*-L;omega
 ·clear*-;omega
 ·clear*-S;omega
 ·clear*-p;omega
 ·clear*-q j;omega
 ·clear*-j r44 M N;omega
 ·clear*-C;omega
 ·clear*-A;omega
 ·clear*-r45;omega
 ·clear*-n x q j r44 L M N;omega
 ·clear*-G;omega
 ·clear*-t u O S;omega
 ·clear*-O tr;omega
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
 ·clear*-c;omega
 ·clear*-B D n p;omega
 ·clear*-;omega
 ·clear*-r3;omega
