import ProximityPrize.SubmissionBinaryLower.CpTree60b
import ProximityPrize.SubmissionBinaryLower.CpPrior60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
set_option maxRecDepth 9200
set_option maxHeartbeats 7350000
open O5
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma jUg(r:Cell .pa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:aaj .pa k l s a d o i b yy P R H T v):
 0<=grade .pa k l s a d o (a%2) i b yy P R H T v w:=by
 have p:=r.data.site
 have M:=r.bs
 have A:=r.data.leading
 have N:=r.data.middle
 have B:=r.data.factor
 have K:=r.data.wronskian
 have L:=r.data.plane
 have t:=r.data.plane_upper
 have u:=r.data.determinant
 have C:=r.data.OU
 have x:=r.data.source
 have q:=r.data.second_source
 have O:=r.data.denominator
 have c:=r.data.second_factor
 have S:=r.data.second_wronskian
 have U:=r.data.polar
 have V:=r.data.polar_lower
 have wl:=r.data.leading_odd
 have D:=r.data.quartic
 have F:=r.data.GW
 have wa:=r.data.second_companion
 have E:=r.data.parity37
 have G:=r.g0
 have wm:=r.g1
 have wb:=r.node
 have n:=r.par
 have wc:=r.s0
 have j:=r.ke
 have I:=r.lI
 have wd:=r.h0
 have wf:=r.hc
 have wg:=r.tp
 have wh:=r.ro
 have wi:=r.one
 have wn:=r.sharp
 have wj:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wk:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl
 obtain⟨J,W,je,we,op⟩:=ahE r.raw rfl
 simp only[Tag.FL,VG.DJ] at op
 obtain⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain⟨pb,pc⟩:=old₁ true
 obtain⟨pa,pd⟩:=old₁ false
 simp only[Tag.FL,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.FL])
 simp only[Tag.FL,uey] at pe
 obtain⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain⟨na,nb,nc⟩:=he
 subst zd
 clear*-eu ex ey ez hh je la na nb nc op pa pb pc pd pe previous p t u C x q O c S U V D F wa E G wb M n wc j I wd wf wg wh wi wj r43 r44 r45 r47 A N B K L red tr tu tv tw tx ty tz we wk
 refine jc7 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) (rB:=((uu)%2)) (rC:=((xr)%2)) (rD:=((zz)%2)) (rE:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-p;omega
 ·clear*-M;omega
 ·clear*-M;omega
 ·clear*-p;omega
 ·clear*-p;omega
 ·clear*-wd;omega
 ·clear*-wf;omega
 ·clear*-hh;omega
 ·clear*-A;omega
 ·clear*-A;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-L;omega
 ·clear*-t K;omega
 ·clear*-u;omega
 ·clear*-u L;omega
 ·clear*-q c;omega
 ·clear*-q c;omega
 ·clear*-c r44 N B;omega
 ·clear*-G;omega
 ·clear*-wc;omega
 ·clear*-O;omega
 ·clear*-wk;omega
 ·clear*-red;omega
 ·clear*-r45;omega
 ·clear*-r47;omega
 ·clear*-p x q c r44 A N B;omega
 ·clear*-p x q c r44 A N B;omega
 ·clear*-p x q c r44 A N B;omega
 ·clear*-wg;omega
 ·clear*-wh;omega
 ·clear*-F;omega
 ·clear*-c D r44 B;omega
 ·clear*-c D r44 N B L;omega
 ·clear*-C K;omega
 ·clear*-t C K L;omega
 ·clear*-t V K L;omega
 ·clear*-U K;omega
 ·clear*-p c G wb r43 r44 B;omega
 ·clear*-p M I A;omega
 ·clear*-p M I;omega
 ·clear*-p u M wi L;omega
 ·clear*-p E A;omega
 ·clear*-c wa r43;omega
 ·clear*-c S wj r43;omega
 ·clear*-K tr;omega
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
 ·clear*-na;omega
 ·clear*-nb;omega
 ·clear*-previous;omega
 ·clear*-pa;omega
 ·clear*-pb;omega
 ·clear*-pc;omega
 ·clear*-pd;omega
 ·clear*-pe;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-na;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-nb;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-nc;omega
 ·clear*-j;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-c n;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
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
 ·clear*-c n j;omega
 ·clear*-j;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-j;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ex;omega
 ·clear*-j;omega
 ·clear*-ex;omega
 ·clear*-c n;omega
 ·clear*-;omega
 ·clear*-j;omega
 ·clear*-j;omega
 ·clear*-j;omega
 ·clear*-;omega
 ·clear*-j;omega
 ·clear*-eu;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-j;omega
 ·clear*-j;omega
 ·clear*-;omega
 ·clear*-c n j;omega
 ·clear*-c n j;omega
 ·clear*-;omega
 ·clear*-j;omega
 ·clear*-j;omega
 ·clear*-;omega
 ·clear*-eu c n;omega
 ·clear*-j;omega
 ·clear*-ex;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ex;omega
 ·clear*-eu c n;omega
 ·clear*-;omega
 ·clear*-j;omega
 ·clear*-;omega
 ·clear*-p E A;omega
 ·clear*-;omega
 ·clear*-c n;omega
 ·clear*-;omega
 ·clear*-j;omega
 ·clear*-j;omega
 ·clear*-;omega
 ·clear*-c n;omega
 ·clear*-eu c n;omega
 ·clear*-eu c n;omega
 ·clear*-eu;omega
