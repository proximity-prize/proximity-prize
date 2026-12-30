import ProximityPrize.SubmissionBinaryLower.CpTree60l
import ProximityPrize.SubmissionBinaryLower.CpPrior60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
set_option maxRecDepth 9200
set_option maxHeartbeats 7266000
open ucs
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma row_k (r:Cell .four o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:Prior .four k l s a d o i b yy P R H T v):
 0<=grade .four k l s a d o (a%2) i b yy P R H T v w:=by
 have n:=r.data.site;have r3:=r.bs;have t:=r.data.leading;have r6:=r.data.middle;have q:=r.data.factor;have p:=r.data.wronskian;have x:=r.data.plane;have ab:=r.data.plane_upper;have ad:=r.data.determinant;have ae:=r.data.companion;have af:=r.data.source;have aa:=r.data.second_source;have al:=r.data.denominator;have c:=r.data.second_factor;have ag:=r.data.second_wronskian;have am:=r.data.polar;have ah:=r.data.polar_lower;have aB:=r.data.leading_odd;have ai:=r.data.quartic;have an:=r.data.fourth;have aj:=r.data.second_companion;have ao:=r.data.parity37;have ak:=r.g0;have aC:=r.g1;have ap:=r.node;have ac:=r.par;have aq:=r.s0;have j:=r.ke;have ar:=r.boost;have au:=r.h0;have av:=r.hc;have aw:=r.tp;have ax:=r.ro;have aD:=r.one;have ay:=r.sharp;have az:=r.sharper;have tr:=r.tr;have red:=r.red;have aA:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl;obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl;simp only[Tag.route,Route.point] at op;obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl;obtain ⟨pa,pc⟩:=old₁ true;obtain ⟨pb,pd⟩:=old₁ false;simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd;have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have he:=spec.new;simp only[Tag.extra] at he;have na:=he;subst zd;clear*-eu ex ey ez hh je la na op pa pb pc pd pe previous n ab ad ae af aa al c ag am ah ai an aj ao ak ap r3 ac aq j ar au av aw ax ay az r43 r44 r45 r47 t r6 q p x red tr tu tv tx ty tz we aA;refine tree_k (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear*-n;omega
 .clear*-r3;omega
 .clear*-r3;omega
 .clear*-n;omega
 .clear*-n;omega
 .clear*-au;omega
 .clear*-av;omega
 .clear*-hh;omega
 .clear*-t;omega
 .clear*-t;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-x;omega
 .clear*-ab p;omega
 .clear*-ad;omega
 .clear*-ad x;omega
 .clear*-aa c;omega
 .clear*-aa c;omega
 .clear*-c r44 r6 q;omega
 .clear*-ak;omega
 .clear*-aq;omega
 .clear*-al;omega
 .clear*-aA;omega
 .clear*-red;omega
 .clear*-r45;omega
 .clear*-r47;omega
 .clear*-n af aa c r44 t r6 q;omega
 .clear*-n af aa c r44 t r6 q;omega
 .clear*-aw;omega
 .clear*-ax;omega
 .clear*-an;omega
 .clear*-c ai r44 q;omega
 .clear*-c ai r44 r6 q x;omega
 .clear*-ae p;omega
 .clear*-ab ae p x;omega
 .clear*-ah p;omega
 .clear*-ab ah p x;omega
 .clear*-am p;omega
 .clear*-n c ak ap r43 r44 q;omega
 .clear*-n r3 ar;omega
 .clear*-c aj r43;omega
 .clear*-c aj r43;omega
 .clear*-c ag ay r43 p;omega
 .clear*-c ag az r43;omega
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
 .clear*-la;omega
 .clear*-la;omega
 .clear*-la;omega
 .clear*-ex ey je op we;omega
 .clear*-previous;omega
 .clear*-pa;omega
 .clear*-pd;omega
 .clear*-pb;omega
 .clear*-pc;omega
 .clear*-pe;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-j;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-na;omega
 .clear*-;omega
 .clear*-ex ey je na op we;omega
 .clear*-ex ey je na op we;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-j;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op j we;omega
 .clear*-na j;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je na op we;omega
 .clear*-ex ey je op j we;omega
 .clear*-ex ey je op j we;omega
 .clear*-;omega
 .clear*-ex ey je op we;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-na;omega
 .clear*-ex ey je op j we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je na op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op j we;omega
 .clear*-;omega
 .clear*-ex ey je op j we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je na op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op j we;omega
 .clear*-;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je na op we;omega
 .clear*-;omega
 .clear*-ex ey je op we;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-ex ey je op we;omega
 .clear*-eu na c ac;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je na op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-eu na;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-n ao t;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je na op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je na op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je na op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je na op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je na op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op j we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op c ac we;omega
 .clear*-c ac j;omega
 .clear*-ex ey je op we;omega
 .clear*-eu na;omega
 .clear*-ex ey je op we;omega
