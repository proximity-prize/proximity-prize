import ProximityPrize.SubmissionBinaryLower.CpTree60r
import ProximityPrize.SubmissionBinaryLower.CpPrior60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
set_option maxRecDepth 9200
set_option maxHeartbeats 8190000
open O5
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma bCc(r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:aaj .nr k l s a d o i b yy P R H T v):
 0<=grade .nr k l s a d o (a%2) i b yy P R H T v w:=by
 have t:=r.data.site
 have S:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have u:=r.data.wronskian
 have O:=r.data.plane
 have x:=r.data.plane_upper
 have A:=r.data.determinant
 have B:=r.data.OU
 have C:=r.data.source
 have D:=r.data.second_source
 have V:=r.data.denominator
 have j:=r.data.second_factor
 have E:=r.data.second_wronskian
 have W:=r.data.polar
 have G:=r.data.polar_lower
 have wk:=r.data.leading_odd
 have I:=r.data.quartic
 have F:=r.data.GW
 have J:=r.data.second_companion
 have wa:=r.data.parity37
 have K:=r.g0
 have L:=r.g1
 have M:=r.node
 have p:=r.par
 have wb:=r.s0
 have c:=r.ke
 have N:=r.lI
 have wc:=r.h0
 have wd:=r.hc
 have we:=r.tp
 have wf:=r.ro
 have wg:=r.one
 have wh:=r.sharp
 have wi:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wj:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46⟩:=r.nz rfl
 have q:=pr.1 rfl
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have n:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain⟨na,nb,⟨nc,nd⟩⟩:=he
 clear*-eu ex n ey ez hh na nb nc nd q t x A B C D V j E W G I F J wa K L M S p wb c N wc wd we wf wg wh wi r43 r44 r45 r46 r5 r6 r7 u O red tr tu tv tw tx ty tz wj
 suffices U:0<=4*k-l-5*s+a+d+2*o-(a%2)+16*i-3*b+4*yy-R+2*v+P by simp only[grade];clear*-U;omega
 refine jdj (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-t;omega
 ·clear*-S;omega
 ·clear*-S;omega
 ·clear*-t;omega
 ·clear*-t;omega
 ·clear*-wc;omega
 ·clear*-wd;omega
 ·clear*-hh;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-O;omega
 ·clear*-x u;omega
 ·clear*-A;omega
 ·clear*-A O;omega
 ·clear*-D j;omega
 ·clear*-D j;omega
 ·clear*-C;omega
 ·clear*-C;omega
 ·clear*-L;omega
 ·clear*-r6 r7;omega
 ·clear*-K;omega
 ·clear*-wb;omega
 ·clear*-V;omega
 ·clear*-wj;omega
 ·clear*-red;omega
 ·clear*-r43;omega
 ·clear*-r44;omega
 ·clear*-r46 r7 u;omega
 ·clear*-we;omega
 ·clear*-wf;omega
 ·clear*-F;omega
 ·clear*-I r7;omega
 ·clear*-I r6 r7 O;omega
 ·clear*-B u;omega
 ·clear*-x B u O;omega
 ·clear*-G u;omega
 ·clear*-x G u O;omega
 ·clear*-W u;omega
 ·clear*-t j K M;omega
 ·clear*-t j L M;omega
 ·clear*-t S N r5;omega
 ·clear*-t S N;omega
 ·clear*-t A S wg O;omega
 ·clear*-t wa r5;omega
 ·clear*-j J;omega
 ·clear*-j J;omega
 ·clear*-j E wh u;omega
 ·clear*-j E wi;omega
 ·clear*-u tr;omega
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
 ·clear*-n;omega
 ·clear*-nc;omega
 ·clear*-nd;omega
 ·clear*-q;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-n;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-nc;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-nd;omega
 ·clear*-;omega
 ·clear*-eu ex na nb;omega
 ·clear*-ex;omega
 ·clear*-;omega
 ·clear*-na;omega
 ·clear*-nb;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-nb;omega
 ·clear*-eu ex nb;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ex;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-j p c;omega
 ·clear*-eu ex na nb;omega
 ·clear*-na;omega
 ·clear*-r45;omega
 ·clear*-nb;omega
 ·clear*-;omega
 ·clear*-eu ex nb j p;omega
 ·clear*-eu ex nb j p;omega
 ·clear*-;omega
 ·clear*-eu ex na nb;omega
 ·clear*-na c;omega
 ·clear*-c;omega
 ·clear*-eu ex na nb;omega
 ·clear*-c;omega
 ·clear*-eu ex nb j p c;omega
 ·clear*-c;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ex;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ex;omega
 ·clear*-na;omega
 ·clear*-nb c;omega
 ·clear*-nb;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r45;omega
 ·clear*-r45;omega
 ·clear*-na nb r45;omega
 ·clear*-r45;omega
 ·clear*-na;omega
 ·clear*-r45;omega
 ·clear*-na;omega
 ·clear*-r45;omega
 ·clear*-eu ex nb;omega
 ·clear*-;omega
 ·clear*-eu ex na nb;omega
 ·clear*-na j p;omega
 ·clear*-c;omega
 ·clear*-;omega
 ·clear*-ex;omega
 ·clear*-na;omega
 ·clear*-c;omega
 ·clear*-;omega
 ·clear*-c;omega
 ·clear*-c;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-eu ex nb;omega
 ·clear*-ex nb;omega
 ·clear*-j p c;omega
 ·clear*-ex nb;omega
 ·clear*-;omega
 ·clear*-ex;omega
 ·clear*-nb;omega
 ·clear*-r45;omega
 ·clear*-eu ex nb j p;omega
 ·clear*-nb r45;omega
 ·clear*-;omega
 ·clear*-ex j p;omega
 ·clear*-na nb;omega
 ·clear*-nb;omega
 ·clear*-;omega
 ·clear*-ex nb;omega
 ·clear*-ex;omega
 ·clear*-eu ex na nb;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-na r45;omega
 ·clear*-nb;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-eu ex na nb;omega
 ·clear*-;omega
 ·clear*-eu ex na nb;omega
 ·clear*-nb c;omega
 ·clear*-eu ex na nb;omega
 ·clear*-nb c;omega
 ·clear*-eu ex nb;omega
 ·clear*-;omega
 ·clear*-eu ex nb;omega
 ·clear*-ex;omega
 ·clear*-;omega
 ·clear*-c;omega
 ·clear*-;omega
 ·clear*-c;omega
 ·clear*-c;omega
