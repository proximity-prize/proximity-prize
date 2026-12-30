import ProximityPrize.SubmissionBinaryLower.CpTree60r
import ProximityPrize.SubmissionBinaryLower.CpPrior60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
set_option maxRecDepth 9200
set_option maxHeartbeats 8190000
open ucs
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma row_r (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:Prior .nr k l s a d o i b yy P R H T v):
 0<=grade .nr k l s a d o (a%2) i b yy P R H T v w:=by
 have n:=r.data.site;have x:=r.bs;have r5:=r.data.leading;have r6:=r.data.middle;have r7:=r.data.factor;have p:=r.data.wronskian;have t:=r.data.plane;have aa:=r.data.plane_upper;have ab:=r.data.determinant;have ad:=r.data.companion;have ae:=r.data.source;have af:=r.data.second_source;have ap:=r.data.denominator;have j:=r.data.second_factor;have ag:=r.data.second_wronskian;have aq:=r.data.polar;have ah:=r.data.polar_lower;have aF:=r.data.leading_odd;have ai:=r.data.quartic;have ar:=r.data.fourth;have aj:=r.data.second_companion;have au:=r.data.parity37;have ak:=r.g0;have al:=r.g1;have am:=r.node;have q:=r.par;have av:=r.s0;have c:=r.ke;have an:=r.boost;have aw:=r.h0;have ax:=r.hc;have ay:=r.tp;have az:=r.ro;have aA:=r.one;have aB:=r.sharp;have aC:=r.sharper;have tr:=r.tr;have red:=r.red;have aD:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl;have ao:=pr.1 rfl;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have ac:=spec.quo rfl;have he:=spec.new;simp only[Tag.extra] at he;obtain ⟨na,nb,⟨nc,nd⟩⟩:=he;clear*-eu ex ac ey ez hh na nb nc nd ao n aa ab ad ae af ap j ag aq ah ai ar aj au ak al am x q av c an aw ax ay az aA aB aC r43 r44 r45 r46 r5 r6 r7 p t red tr tu tv tw tx ty tz aD
 suffices aE:0<=4*k-l-5*s+a+d+2*o-(a%2)+16*i-3*b+4*yy-R+2*v+P by simp only[grade];clear*-aE;omega
 refine tree_r (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear*-n;omega
 .clear*-x;omega
 .clear*-x;omega
 .clear*-n;omega
 .clear*-n;omega
 .clear*-aw;omega
 .clear*-ax;omega
 .clear*-hh;omega
 .clear*-r5;omega
 .clear*-r5;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-t;omega
 .clear*-aa p;omega
 .clear*-ab;omega
 .clear*-ab t;omega
 .clear*-af j;omega
 .clear*-af j;omega
 .clear*-ae;omega
 .clear*-ae;omega
 .clear*-al;omega
 .clear*-r6 r7;omega
 .clear*-ak;omega
 .clear*-av;omega
 .clear*-ap;omega
 .clear*-aD;omega
 .clear*-red;omega
 .clear*-r43;omega
 .clear*-r44;omega
 .clear*-r46 r7 p;omega
 .clear*-ay;omega
 .clear*-az;omega
 .clear*-ar;omega
 .clear*-ai r7;omega
 .clear*-ai r6 r7 t;omega
 .clear*-ad p;omega
 .clear*-aa ad p t;omega
 .clear*-ah p;omega
 .clear*-aa ah p t;omega
 .clear*-aq p;omega
 .clear*-n j ak am;omega
 .clear*-n j al am;omega
 .clear*-n x an r5;omega
 .clear*-n x an;omega
 .clear*-n ab x aA t;omega
 .clear*-n au r5;omega
 .clear*-j aj;omega
 .clear*-j aj;omega
 .clear*-j ag aB p;omega
 .clear*-j ag aC;omega
 .clear*-p tr;omega
 .clear*-ex;omega
 .clear*-ex;omega
 .clear*-ey;omega
 .clear*-ey;omega
 .clear*-eu;omega
 .clear*-eu;omega
 .clear*-ez;omega
 .clear*-ez;omega
 .clear*-tx;omega
 .clear*-ty;omega
 .clear*-tz;omega
 .clear*-tu;omega
 .clear*-tv;omega
 .clear*-tw;omega
 .clear*-ac;omega
 .clear*-nc;omega
 .clear*-nd;omega
 .clear*-ao;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-ac;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-nc;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-nd;omega
 .clear*-;omega
 .clear*-eu ex na nb;omega
 .clear*-ex;omega
 .clear*-;omega
 .clear*-na;omega
 .clear*-nb;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-nb;omega
 .clear*-eu ex nb;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-ex;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-j q c;omega
 .clear*-eu ex na nb;omega
 .clear*-na;omega
 .clear*-r45;omega
 .clear*-nb;omega
 .clear*-;omega
 .clear*-eu ex nb j q;omega
 .clear*-eu ex nb j q;omega
 .clear*-;omega
 .clear*-eu ex na nb;omega
 .clear*-na c;omega
 .clear*-c;omega
 .clear*-eu ex na nb;omega
 .clear*-c;omega
 .clear*-eu ex nb j q c;omega
 .clear*-c;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-ex;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-ex;omega
 .clear*-na;omega
 .clear*-nb c;omega
 .clear*-nb;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-r45;omega
 .clear*-r45;omega
 .clear*-na nb r45;omega
 .clear*-r45;omega
 .clear*-na;omega
 .clear*-r45;omega
 .clear*-na;omega
 .clear*-r45;omega
 .clear*-eu ex nb;omega
 .clear*-;omega
 .clear*-eu ex na nb;omega
 .clear*-na j q;omega
 .clear*-c;omega
 .clear*-;omega
 .clear*-ex;omega
 .clear*-na;omega
 .clear*-c;omega
 .clear*-;omega
 .clear*-c;omega
 .clear*-c;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-eu ex nb;omega
 .clear*-ex nb;omega
 .clear*-j q c;omega
 .clear*-ex nb;omega
 .clear*-;omega
 .clear*-ex;omega
 .clear*-nb;omega
 .clear*-r45;omega
 .clear*-eu ex nb j q;omega
 .clear*-nb r45;omega
 .clear*-;omega
 .clear*-ex j q;omega
 .clear*-na nb;omega
 .clear*-nb;omega
 .clear*-;omega
 .clear*-ex nb;omega
 .clear*-ex;omega
 .clear*-eu ex na nb;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-na r45;omega
 .clear*-nb;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-eu ex na nb;omega
 .clear*-;omega
 .clear*-eu ex na nb;omega
 .clear*-nb c;omega
 .clear*-eu ex na nb;omega
 .clear*-nb c;omega
 .clear*-eu ex nb;omega
 .clear*-;omega
 .clear*-eu ex nb;omega
 .clear*-ex;omega
 .clear*-;omega
 .clear*-c;omega
 .clear*-;omega
 .clear*-c;omega
 .clear*-c;omega
