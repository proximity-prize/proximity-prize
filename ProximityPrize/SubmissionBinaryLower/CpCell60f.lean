import ProximityPrize.SubmissionBinaryLower.CpTree60f
import ProximityPrize.SubmissionBinaryLower.CpPrior60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
set_option maxRecDepth 9200
set_option maxHeartbeats 9828000
open O5
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma dNV(r:Cell .ea o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:aaj .ea k l s a d o i b yy P R H T v):
 0<=grade .ea k l s a d o (a%2) i b yy P R H T v w:=by
 have p:=r.data.site
 have r3:=r.bs
 have G:=r.data.leading
 have I:=r.data.middle
 have u:=r.data.factor
 have x:=r.data.wronskian
 have K:=r.data.plane
 have q:=r.data.plane_upper
 have A:=r.data.determinant
 have B:=r.data.OU
 have t:=r.data.source
 have n:=r.data.second_source
 have L:=r.data.denominator
 have c:=r.data.second_factor
 have C:=r.data.second_wronskian
 have M:=r.data.polar
 have N:=r.data.polar_lower
 have wj:=r.data.leading_odd
 have D:=r.data.quartic
 have O:=r.data.GW
 have S:=r.data.second_companion
 have U:=r.data.parity37
 have E:=r.g0
 have wk:=r.g1
 have V:=r.node
 have F:=r.par
 have wa:=r.s0
 have j:=r.ke
 have wl:=r.lI
 have wb:=r.h0
 have wc:=r.hc
 have wd:=r.tp
 have wf:=r.ro
 have wm:=r.one
 have wg:=r.sharp
 have wh:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wi:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain⟨pa,pc⟩:=old₁ true
 obtain⟨pb,pd⟩:=old₁ false
 simp only[Tag.FL,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.FL])
 simp only[Tag.FL,uey] at pe
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩⟩:=he
 subst zd
 clear*-eu ex ey ez hh je la na nb nc nd ne nf ng nh ni nj nk op pa pc pd pe previous p q A B t n L c C M N D O S U E V r3 F wa j wb wc wd wf wg wh r43 r44 r45 G I u x K red tr tu tv tw tx ty tz we wi
 refine jdb (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) (rB:=((xr+uu)%4)) (rC:=((R-T+xr+uu)%4)) (rD:=((xr)%4)) (rE:=((-yy+g)%4)) (rF:=((yr)%4)) (rG:=((-yy+g+xr+yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-p;omega
 ·clear*-r3;omega
 ·clear*-p;omega
 ·clear*-p;omega
 ·clear*-wb;omega
 ·clear*-wc;omega
 ·clear*-hh;omega
 ·clear*-G;omega
 ·clear*-G;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-K;omega
 ·clear*-q x;omega
 ·clear*-A;omega
 ·clear*-A K;omega
 ·clear*-n c;omega
 ·clear*-n c;omega
 ·clear*-c r44 I u;omega
 ·clear*-E;omega
 ·clear*-wa;omega
 ·clear*-L;omega
 ·clear*-wi;omega
 ·clear*-red;omega
 ·clear*-r45;omega
 ·clear*-p t n c r44 G I u;omega
 ·clear*-p t n c r44 G I u;omega
 ·clear*-p t n c r44 G I u;omega
 ·clear*-wd;omega
 ·clear*-wf;omega
 ·clear*-O;omega
 ·clear*-c D r44 u;omega
 ·clear*-c D r44 I u K;omega
 ·clear*-B x;omega
 ·clear*-q B x K;omega
 ·clear*-q N x K;omega
 ·clear*-M x;omega
 ·clear*-p c E V r43 r44 u;omega
 ·clear*-p U G;omega
 ·clear*-c S r43;omega
 ·clear*-c C wg r43 x;omega
 ·clear*-c C wh r43;omega
 ·clear*-x tr;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ey;omega
 ·clear*-eu;omega
 ·clear*-eu;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-tx;omega
 ·clear*-ty;omega
 ·clear*-tz;omega
 ·clear*-tu;omega
 ·clear*-tv;omega
 ·clear*-tw;omega
 ·clear*-la;omega
 ·clear*-la;omega
 ·clear*-ex ey je op we;omega
 ·clear*-previous;omega
 ·clear*-pa;omega
 ·clear*-pc;omega
 ·clear*-pd;omega
 ·clear*-pe;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf ng;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf nj;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf nh;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf ni;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf nk;omega
 ·clear*-ne;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ne;omega
 ·clear*-nf;omega
 ·clear*-j;omega
 ·clear*-ex ey je nf op we;omega
 ·clear*-nd ne;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-nd;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex nc;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-nd nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-ex na nb nc nd ne nf;omega
 ·clear*-ex nc;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex nc;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-j;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-nf;omega
 ·clear*-ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je nd op we;omega
 ·clear*-nd nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex nc;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-eu ne c F;omega
 ·clear*-;omega
 ·clear*-ex ey je nd op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf j;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op j we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je nd nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ne;omega
 ·clear*-;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-nd nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex nc;omega
 ·clear*-ex ey je op we;omega
 ·clear*-nd nf;omega
 ·clear*-eu ex ey je nd ne op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je op j we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-j;omega
 ·clear*-nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je nd op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je nf op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ne nf;omega
 ·clear*-ex ey je nf op we;omega
 ·clear*-ex nc;omega
