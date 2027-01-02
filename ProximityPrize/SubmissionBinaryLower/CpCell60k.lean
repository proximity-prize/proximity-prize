import ProximityPrize.SubmissionBinaryLower.CpTree60l
import ProximityPrize.SubmissionBinaryLower.CpPrior60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.KV
set_option maxRecDepth 9200
set_option maxHeartbeats 7266000
open O5
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma dNY(r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:aaj .four k l s a d o i b yy P R H T v):
 0<=grade .four k l s a d o (a%2) i b yy P R H T v w:=by
 have q:=r.data.site
 have r3:=r.bs
 have M:=r.data.leading
 have r6:=r.data.middle
 have L:=r.data.factor
 have x:=r.data.wronskian
 have N:=r.data.plane
 have t:=r.data.plane_upper
 have A:=r.data.determinant
 have B:=r.data.OU
 have C:=r.data.source
 have p:=r.data.second_source
 have O:=r.data.denominator
 have c:=r.data.second_factor
 have D:=r.data.second_wronskian
 have S:=r.data.polar
 have E:=r.data.polar_lower
 have wk:=r.data.leading_odd
 have G:=r.data.quartic
 have U:=r.data.GW
 have I:=r.data.second_companion
 have V:=r.data.parity37
 have K:=r.g0
 have wl:=r.g1
 have F:=r.node
 have u:=r.par
 have wa:=r.s0
 have j:=r.ke
 have wb:=r.lI
 have wc:=r.h0
 have wd:=r.hc
 have wf:=r.tp
 have wg:=r.ro
 have wm:=r.one
 have wh:=r.sharp
 have wi:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have wj:=r.yr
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
 have n:=he
 subst zd
 clear*-eu ex ey ez hh je la n op pa pb pc pd pe previous q t A B C p O c D S E G U I V K F r3 u wa j wb wc wd wf wg wh wi r43 r44 r45 r47 M r6 L x N red tr tu tv tx ty tz we wj
 refine jdg (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-q;omega
 ·clear*-r3;omega
 ·clear*-r3;omega
 ·clear*-q;omega
 ·clear*-q;omega
 ·clear*-wc;omega
 ·clear*-wd;omega
 ·clear*-hh;omega
 ·clear*-M;omega
 ·clear*-M;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-N;omega
 ·clear*-t x;omega
 ·clear*-A;omega
 ·clear*-A N;omega
 ·clear*-p c;omega
 ·clear*-p c;omega
 ·clear*-c r44 r6 L;omega
 ·clear*-K;omega
 ·clear*-wa;omega
 ·clear*-O;omega
 ·clear*-wj;omega
 ·clear*-red;omega
 ·clear*-r45;omega
 ·clear*-r47;omega
 ·clear*-q C p c r44 M r6 L;omega
 ·clear*-q C p c r44 M r6 L;omega
 ·clear*-wf;omega
 ·clear*-wg;omega
 ·clear*-U;omega
 ·clear*-c G r44 L;omega
 ·clear*-c G r44 r6 L N;omega
 ·clear*-B x;omega
 ·clear*-t B x N;omega
 ·clear*-E x;omega
 ·clear*-t E x N;omega
 ·clear*-S x;omega
 ·clear*-q c K F r43 r44 L;omega
 ·clear*-q r3 wb;omega
 ·clear*-c I r43;omega
 ·clear*-c I r43;omega
 ·clear*-c D wh r43 x;omega
 ·clear*-c D wi r43;omega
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
 ·clear*-la;omega
 ·clear*-la;omega
 ·clear*-la;omega
 ·clear*-ex ey je op we;omega
 ·clear*-previous;omega
 ·clear*-pa;omega
 ·clear*-pd;omega
 ·clear*-pb;omega
 ·clear*-pc;omega
 ·clear*-pe;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-j;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-n;omega
 ·clear*-;omega
 ·clear*-ex ey je n op we;omega
 ·clear*-ex ey je n op we;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-j;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op j we;omega
 ·clear*-n j;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je n op we;omega
 ·clear*-ex ey je op j we;omega
 ·clear*-ex ey je op j we;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-n;omega
 ·clear*-ex ey je op j we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je n op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op j we;omega
 ·clear*-;omega
 ·clear*-ex ey je op j we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je n op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op j we;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je n op we;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-eu n c u;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je n op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-eu n;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-q V M;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je n op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je n op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je n op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je n op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je n op we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op j we;omega
 ·clear*-ex ey je op we;omega
 ·clear*-ex ey je op c u we;omega
 ·clear*-c u j;omega
 ·clear*-ex ey je op we;omega
 ·clear*-eu n;omega
 ·clear*-ex ey je op we;omega
