import ProximityPrize.SubmissionBinaryLower.CpTree60f
import ProximityPrize.SubmissionBinaryLower.CpPrior60
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
set_option maxRecDepth 9200
set_option maxHeartbeats 9828000
open ucs
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma row_f (r:Cell .ea o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:Prior .ea k l s a d o i b yy P R H T v):
 0<=grade .ea k l s a d o (a%2) i b yy P R H T v w:=by
 have j:=r.data.site;have r3:=r.bs;have t:=r.data.leading;have r6:=r.data.middle;have n:=r.data.factor;have p:=r.data.wronskian;have r9:=r.data.plane;have aa:=r.data.plane_upper;have ac:=r.data.determinant;have ad:=r.data.companion;have ab:=r.data.source;have x:=r.data.second_source;have ah:=r.data.denominator;have c:=r.data.second_factor;have ae:=r.data.second_wronskian;have ai:=r.data.polar;have aj:=r.data.polar_lower;have az:=r.data.leading_odd;have af:=r.data.quartic;have ak:=r.data.fourth;have al:=r.data.second_companion;have am:=r.data.parity37;have ag:=r.g0;have aA:=r.g1;have an:=r.node;have ao:=r.par;have ap:=r.s0;have q:=r.ke;have aB:=r.boost;have aq:=r.h0;have ar:=r.hc;have au:=r.tp;have av:=r.ro;have aC:=r.one;have aw:=r.sharp;have ax:=r.sharper;have tr:=r.tr;have red:=r.red;have ay:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl;obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl;simp only[Tag.route,Route.point] at op;obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl;obtain ⟨pa,pc⟩:=old₁ true;obtain ⟨pb,pd⟩:=old₁ false;simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd;have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have he:=spec.new;simp only[Tag.extra] at he;obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩⟩:=he;subst zd;clear*-eu ex ey ez hh je la na nb nc nd ne nf ng nh ni nj nk op pa pc pd pe previous j aa ac ad ab x ah c ae ai aj af ak al am ag an r3 ao ap q aq ar au av aw ax r43 r44 r45 t r6 n p r9 red tr tu tv tw tx ty tz we ay;refine tree_f (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) (rB:=((xr+uu)%4)) (rC:=((R-T+xr+uu)%4)) (rD:=((xr)%4)) (rE:=((-yy+g)%4)) (rF:=((yr)%4)) (rG:=((-yy+g+xr+yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear*-j;omega
 .clear*-r3;omega
 .clear*-j;omega
 .clear*-j;omega
 .clear*-aq;omega
 .clear*-ar;omega
 .clear*-hh;omega
 .clear*-t;omega
 .clear*-t;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-r9;omega
 .clear*-aa p;omega
 .clear*-ac;omega
 .clear*-ac r9;omega
 .clear*-x c;omega
 .clear*-x c;omega
 .clear*-c r44 r6 n;omega
 .clear*-ag;omega
 .clear*-ap;omega
 .clear*-ah;omega
 .clear*-ay;omega
 .clear*-red;omega
 .clear*-r45;omega
 .clear*-j ab x c r44 t r6 n;omega
 .clear*-j ab x c r44 t r6 n;omega
 .clear*-j ab x c r44 t r6 n;omega
 .clear*-au;omega
 .clear*-av;omega
 .clear*-ak;omega
 .clear*-c af r44 n;omega
 .clear*-c af r44 r6 n r9;omega
 .clear*-ad p;omega
 .clear*-aa ad p r9;omega
 .clear*-aa aj p r9;omega
 .clear*-ai p;omega
 .clear*-j c ag an r43 r44 n;omega
 .clear*-j am t;omega
 .clear*-c al r43;omega
 .clear*-c ae aw r43 p;omega
 .clear*-c ae ax r43;omega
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
 .clear*-la;omega
 .clear*-la;omega
 .clear*-ex ey je op we;omega
 .clear*-previous;omega
 .clear*-pa;omega
 .clear*-pc;omega
 .clear*-pd;omega
 .clear*-pe;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ex ey je op we;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf ng;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf nj;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf nh;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf ni;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf nk;omega
 .clear*-ne;omega
 .clear*-ex ey je op we;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-ne;omega
 .clear*-nf;omega
 .clear*-q;omega
 .clear*-ex ey je nf op we;omega
 .clear*-nd ne;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-nd;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ex ey je op we;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ex nc;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-nd nf;omega
 .clear*-ex ey je op we;omega
 .clear*-;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ex ey je op we;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ex ey je op we;omega
 .clear*-;omega
 .clear*-ex na nb nc nd ne nf;omega
 .clear*-ex nc;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-ex nc;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-q;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-nf;omega
 .clear*-ne nf;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-ex ey je nd op we;omega
 .clear*-nd nf;omega
 .clear*-ex ey je op we;omega
 .clear*-ex na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ex ey je op we;omega
 .clear*-ex nc;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-eu ne c ao;omega
 .clear*-;omega
 .clear*-ex ey je nd op we;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ex ey je nf op we;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf q;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ex ey je op q we;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ex ey je nd nf op we;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-ne;omega
 .clear*-;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-nd nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ex nc;omega
 .clear*-ex ey je op we;omega
 .clear*-nd nf;omega
 .clear*-eu ex ey je nd ne op we;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-ex ey je op q we;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-ex ey je op we;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ex na nb nc nd ne nf;omega
 .clear*-ex ey je op we;omega
 .clear*-q;omega
 .clear*-nd ne nf;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-ex ey je nd op we;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ex ey je nf op we;omega
 .clear*-ex ey je op we;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ex ey je na nb nc nd ne nf op we;omega
 .clear*-na nb nc nd ne nf;omega
 .clear*-ne nf;omega
 .clear*-ex ey je nf op we;omega
 .clear*-ex nc;omega
