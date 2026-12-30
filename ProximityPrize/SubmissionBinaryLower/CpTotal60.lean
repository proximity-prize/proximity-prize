import ProximityPrize.SubmissionBinaryLower.CpCell60a
import ProximityPrize.SubmissionBinaryLower.CpCell60f
import ProximityPrize.SubmissionBinaryLower.CpCell60i
import ProximityPrize.SubmissionBinaryLower.CpCell60k
import ProximityPrize.SubmissionBinaryLower.CpCell60q
import ProximityPrize.SubmissionBinaryLower.CpCell60r
import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
set_option Elab.async false
set_option linter.all false
section UnitCpCharge60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
set_option maxRecDepth 9200
section
set_option maxHeartbeats 5880000
open ucs
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma row_j (r:Cell .hb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:Prior .hb k l s a d o i b yy P R H T v):
 0<=grade .hb k l s a d o (a%2) i b yy P R H T v w:=by have j:=r.data.site;have r3:=r.bs;have p:=r.data.leading;have r6:=r.data.middle;have q:=r.data.factor;have n:=r.data.wronskian;have x:=r.data.plane;have ab:=r.data.plane_upper;have ac:=r.data.determinant;have ae:=r.data.companion;have ad:=r.data.source;have aa:=r.data.second_source;have al:=r.data.denominator;have c:=r.data.second_factor;have af:=r.data.second_wronskian;have am:=r.data.polar;have ag:=r.data.polar_lower;have aA:=r.data.leading_odd;have ah:=r.data.quartic;have an:=r.data.fourth;have ai:=r.data.second_companion;have ao:=r.data.parity37;have aj:=r.g0;have aB:=r.g1;have ap:=r.node;have aC:=r.par;have aD:=r.s0;have t:=r.ke;have ak:=r.boost;have aq:=r.h0;have ar:=r.hc;have au:=r.tp;have av:=r.ro;have aw:=r.one;have ax:=r.sharp;have ay:=r.sharper;have tr:=r.tr;have red:=r.red;have az:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl;obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl;simp only[Tag.route,Route.point] at op;obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl;obtain ⟨pa,pc⟩:=old₁ true;obtain ⟨pb,pd⟩:=old₁ false;simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd;have pe:=old₂ (by simp[Tag.route]);simp only[Tag.route,uey] at pe;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have he:=spec.new;simp only[Tag.extra] at he;obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,⟨nh,ni⟩⟩:=he;subst zd;clear*-eu ex ey ez hh je la na nb nc nd ne nf ng nh ni op pa pb pc pd pe previous j ab ac ae ad aa al c af am ag ah an ai ao aj ap r3 t ak aq ar au av aw ax ay r43 r44 r45 r47 p r6 q n x red tr tu tw ty tz we az;refine tree_j (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr)%4)) (rC:=((yr)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_;{clear*-r3;omega};{clear*-j;omega};{clear*-j;omega};{clear*-aq;omega};{clear*-ar;omega};{clear*-hh;omega};{clear*-p;omega};{clear*-p;omega};{clear*-;omega};{clear*-;omega};{clear*-x;omega};{clear*-ab n;omega};{clear*-ac;omega};{clear*-ac x;omega};{clear*-aa c;omega};{clear*-aa c;omega};{clear*-c r44 r6 q;omega};{clear*-aj;omega};{clear*-al;omega};{clear*-az;omega};{clear*-red;omega};{clear*-r45;omega};{clear*-r47;omega};{clear*-j ad aa c r44 p r6 q;omega};{clear*-j ad aa c r44 p r6 q;omega};{clear*-j ad aa c r44 p r6 q;omega};{clear*-au;omega};{clear*-av;omega};{clear*-an;omega};{clear*-c ah r44 q;omega};{clear*-c ah r44 r6 q x;omega};{clear*-ae n;omega};{clear*-ab ae n x;omega};{clear*-ag n;omega};{clear*-ab ag n x;omega};{clear*-am n;omega};{clear*-j c aj ap r43 r44 q;omega};{clear*-j r3 ak p;omega};{clear*-j r3 ak;omega};{clear*-j ac r3 aw x;omega};{clear*-j ao p;omega};{clear*-c ai r43;omega};{clear*-c ai r43;omega};{clear*-c af ax r43 n;omega};{clear*-c af ay r43;omega};{clear*-n tr;omega};{clear*-ex;omega};{clear*-ex;omega};{clear*-ey;omega};{clear*-ey;omega};{clear*-eu;omega};{clear*-eu;omega};{clear*-ez;omega};{clear*-ez;omega};{clear*-ty;omega};{clear*-tz;omega};{clear*-tu;omega};{clear*-tw;omega};{clear*-la;omega};{clear*-la;omega};{clear*-ex ey je op we;omega};{clear*-na nb nc nd ne nf nh;omega};{clear*-na nb nc nd ne nf ni;omega};{clear*-previous;omega};{clear*-pa;omega};{clear*-pb;omega};{clear*-pc;omega};{clear*-pd;omega};{clear*-pe;omega};{clear*-na nb nc nd ne nf;omega};{clear*-na nb nc nd ne nf;omega};{clear*-ex ey je op we;omega};{clear*-na nb nc nd ne nf;omega};{clear*-na nb nc nd ne nf;omega};{clear*-na nb nc nd ne nf nh;omega};{clear*-na nb nc nd ne nf;omega};{clear*-na nb nc nd ne nf;omega};{clear*-na nb nc nd ne nf ni;omega};{clear*-ex ey je op we;omega};{clear*-ne nf;omega};{clear*-ex nc;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-ex ey je op we;omega};{clear*-na nb nc nd ne nf;omega};{clear*-ex nc;omega};{clear*-ne;omega};{clear*-nd;omega};{clear*-t;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-nd ne;omega};{clear*-ex nc;omega};{clear*-na nb nc nd ne nf ng;omega};{clear*-na nb nc nd ne nf;omega};{clear*-na nb nc nd ne nf;omega};{clear*-na nb nc nd ne nf ng;omega};{clear*-ex ey je na nb nc nd ne nf ng op we;omega};{clear*-na nb nc nd ne nf;omega};{clear*-nf;omega};{clear*-ex ey je na nb nc nd ne nf ng op we;omega};{clear*-ex nc nf;omega};{clear*-ex ey je op we;omega};{clear*-nf;omega};{clear*-nd;omega};{clear*-ex ey je op t we;omega};{clear*-na nb nc nd ne nf;omega};{clear*-ex ey je nf op we;omega};{clear*-;omega};{clear*-na nb nc nd ne nf;omega};{clear*-ex ey je op t we;omega};{clear*-na nb nc nd ne nf;omega};{clear*-na nb nc nd ne nf;omega};{clear*-;omega};{clear*-na nb nc nd ne nf;omega};{clear*-na nb nc nd ne nf;omega};{clear*-na nb nc nd ne nf ng;omega};{clear*-na nb nc nd ne nf;omega};{clear*-nf t;omega};{clear*-nb;omega};{clear*-ex ey je op we;omega};{clear*-ex ey je op t we;omega};{clear*-ex ey je nd op we;omega};{clear*-na nb nc nd ne nf ng;omega};{clear*-t;omega};{clear*-na nb nc nd ne nf;omega};{clear*-;omega};{clear*-ex ey je op we;omega};{clear*-na nb nc nd ne nf;omega};{clear*-ex ey je nf op we;omega};{clear*-ex ey je nf op we;omega};{clear*-na nb nc nd ne nf ng;omega};{clear*-ex ey je na nb nc nd ne nf ng op we;omega};{clear*-ex na nb nc nd ne nf ng;omega}
end
section
set_option maxHeartbeats 4830000
open ucs
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma row_b (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:Prior .pb k l s a d o i b yy P R H T v):
 0<=grade .pb k l s a d o (a%2) i b yy P R H T v w:=by have n:=r.data.site;have r3:=r.bs;have t:=r.data.leading;have r6:=r.data.middle;have q:=r.data.factor;have r8:=r.data.wronskian;have r9:=r.data.plane;have aa:=r.data.plane_upper;have ac:=r.data.determinant;have af:=r.data.companion;have ab:=r.data.source;have x:=r.data.second_source;have ag:=r.data.denominator;have c:=r.data.second_factor;have av:=r.data.second_wronskian;have ah:=r.data.polar;have ai:=r.data.polar_lower;have aw:=r.data.leading_odd;have ad:=r.data.quartic;have aj:=r.data.fourth;have ak:=r.data.second_companion;have al:=r.data.parity37;have ae:=r.g0;have ax:=r.g1;have am:=r.node;have p:=r.par;have an:=r.s0;have j:=r.ke;have ay:=r.boost;have ao:=r.h0;have ap:=r.hc;have aq:=r.tp;have ar:=r.ro;have az:=r.one;have aA:=r.sharp;have aB:=r.sharper;have tr:=r.tr;have red:=r.red;have au:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl;obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl;simp only[Tag.route,Route.point] at op;obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl;obtain ⟨pb,pc⟩:=old₁ true;obtain ⟨pa,pd⟩:=old₁ false;simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd;have pe:=old₂ (by simp[Tag.route]);simp only[Tag.route,uey] at pe;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have he:=spec.new;simp only[Tag.extra] at he;have na:=he;subst zd;clear*-eu ex ey ez hh je la na op pa pb pc pd pe previous n aa ac af ab x ag c ah ai ad aj ak al ae am r3 p an j ao ap aq ar r43 r44 r45 r47 t r6 q r8 r9 red tr tv tw tx ty tz we au;refine tree_b (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_;{clear*-n;omega};{clear*-r3;omega};{clear*-n;omega};{clear*-n;omega};{clear*-ao;omega};{clear*-ap;omega};{clear*-hh;omega};{clear*-t;omega};{clear*-t;omega};{clear*-;omega};{clear*-;omega};{clear*-r9;omega};{clear*-aa r8;omega};{clear*-ac;omega};{clear*-ac r9;omega};{clear*-x c;omega};{clear*-x c;omega};{clear*-c r44 r6 q;omega};{clear*-ae;omega};{clear*-an;omega};{clear*-ag;omega};{clear*-au;omega};{clear*-red;omega};{clear*-r45;omega};{clear*-r47;omega};{clear*-n ab x c r44 t r6 q;omega};{clear*-n ab x c r44 t r6 q;omega};{clear*-n ab x c r44 t r6 q;omega};{clear*-aq;omega};{clear*-ar;omega};{clear*-aj;omega};{clear*-c ad r44 q;omega};{clear*-c ad r44 r6 q r9;omega};{clear*-aa af r8 r9;omega};{clear*-aa ai r8 r9;omega};{clear*-ah r8;omega};{clear*-n c ae am r43 r44 q;omega};{clear*-n al t;omega};{clear*-c ak r43;omega};{clear*-r8 tr;omega};{clear*-ex;omega};{clear*-ex;omega};{clear*-ey;omega};{clear*-ey;omega};{clear*-eu;omega};{clear*-eu;omega};{clear*-ez;omega};{clear*-ez;omega};{clear*-tx;omega};{clear*-ty;omega};{clear*-tz;omega};{clear*-tv;omega};{clear*-tw;omega};{clear*-la;omega};{clear*-ex ey je op we;omega};{clear*-previous;omega};{clear*-pa;omega};{clear*-pb;omega};{clear*-pc;omega};{clear*-pd;omega};{clear*-pe;omega};{clear*-;omega};{clear*-ex ey je op we;omega};{clear*-na;omega};{clear*-j;omega};{clear*-c p j;omega};{clear*-;omega};{clear*-na c p;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-j;omega};{clear*-na j;omega};{clear*-na j;omega};{clear*-eu na c p;omega};{clear*-eu na;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-c p;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-j;omega};{clear*-na;omega};{clear*-c p j;omega};{clear*-eu na;omega};{clear*-eu na;omega};{clear*-;omega};{clear*-c p;omega};{clear*-eu na;omega};{clear*-eu na;omega};{clear*-;omega};{clear*-;omega};{clear*-na j;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-j;omega};{clear*-eu na;omega};{clear*-eu na;omega};{clear*-;omega};{clear*-eu na;omega};{clear*-;omega};{clear*-eu na;omega};{clear*-eu na;omega};{clear*-na;omega};{clear*-na;omega};{clear*-eu na c p;omega};{clear*-;omega};{clear*-;omega};{clear*-eu na;omega}
end
section
set_option maxHeartbeats 4032000
open ucs
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma row_h (r:Cell .tilt o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:Prior .tilt k l s a d o i b yy P R H T v):
 0<=grade .tilt k l s a d o (a%2) i b yy P R H T v w:=by have j:=r.data.site;have x:=r.bs;have n:=r.data.leading;have r6:=r.data.middle;have q:=r.data.factor;have p:=r.data.wronskian;have r9:=r.data.plane;have aa:=r.data.plane_upper;have ab:=r.data.determinant;have ad:=r.data.companion;have ac:=r.data.source;have t:=r.data.second_source;have aj:=r.data.denominator;have c:=r.data.second_factor;have ae:=r.data.second_wronskian;have ak:=r.data.polar;have al:=r.data.polar_lower;have az:=r.data.leading_odd;have am:=r.data.quartic;have aA:=r.data.fourth;have af:=r.data.second_companion;have an:=r.data.parity37;have ag:=r.g0;have aB:=r.g1;have ao:=r.node;have aC:=r.par;have ap:=r.s0;have ah:=r.ke;have ai:=r.boost;have aq:=r.h0;have ar:=r.hc;have au:=r.tp;have aD:=r.ro;have av:=r.one;have aw:=r.sharp;have ax:=r.sharper;have tr:=r.tr;have red:=r.red;have ay:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl;obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl;simp only[Tag.route,Route.point] at op;obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have he:=spec.new;simp only[Tag.extra] at he;obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni,nj,nk⟩:=he;subst zd;clear*-eu ex ey ez hh na nb nc nd ne nf ng nh ni nj nk previous j aa ab ad ac t aj c ae ak al am af an ag ao x ap ah ai aq ar au av aw ax r43 r44 r45 n r6 q p r9 red tr tw ty tz ay;refine tree_h (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((yr)%4)) (rB:=((xr)%4)) (rC:=((uu)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_;{clear*-j;omega};{clear*-x;omega};{clear*-x;omega};{clear*-j;omega};{clear*-j;omega};{clear*-aq;omega};{clear*-ar;omega};{clear*-hh;omega};{clear*-n;omega};{clear*-n;omega};{clear*-;omega};{clear*-;omega};{clear*-r9;omega};{clear*-aa p;omega};{clear*-ab;omega};{clear*-ab r9;omega};{clear*-t c;omega};{clear*-t c;omega};{clear*-c r44 r6 q;omega};{clear*-ag;omega};{clear*-ap;omega};{clear*-aj;omega};{clear*-ay;omega};{clear*-red;omega};{clear*-r45;omega};{clear*-j ac t c r44 n r6 q;omega};{clear*-j ac t c r44 n r6 q;omega};{clear*-j ac t c r44 n r6 q;omega};{clear*-au;omega};{clear*-c am r44 q;omega};{clear*-ad p;omega};{clear*-aa ad p r9;omega};{clear*-aa al p r9;omega};{clear*-ak p;omega};{clear*-j c ag ao r43 r44 q;omega};{clear*-j x ai n;omega};{clear*-j x ai;omega};{clear*-j ab x av r9;omega};{clear*-j an n;omega};{clear*-c af r43;omega};{clear*-c af r43;omega};{clear*-c ae aw r43 p;omega};{clear*-c ae ax r43;omega};{clear*-p tr;omega};{clear*-ex;omega};{clear*-ex;omega};{clear*-ey;omega};{clear*-ey;omega};{clear*-eu;omega};{clear*-eu;omega};{clear*-ez;omega};{clear*-ez;omega};{clear*-ty;omega};{clear*-tz;omega};{clear*-tw;omega};{clear*-na nb nc nd ne nf ni;omega};{clear*-na nb nc nd ne nf nj;omega};{clear*-na nb nc nd ne nf nk;omega};{clear*-previous;omega};{clear*-na nb nc nd ne nf;omega};{clear*-na nb nc nd ne nf ni;omega};{clear*-na nb nc nd ne nf;omega};{clear*-na nb nc nd ne nf nj;omega};{clear*-na nb nc nd ne nf;omega};{clear*-na nb nc nd ne nf nk;omega};{clear*-ne;omega};{clear*-nd;omega};{clear*-na nb nc nd ne nf nh;omega};{clear*-na nb nc nd ne nf ng;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-nf;omega};{clear*-ne;omega};{clear*-na nb nc nd ne nf;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-ah;omega};{clear*-;omega};{clear*-na nb nc nd ne nf;omega};{clear*-ex nc;omega};{clear*-;omega};{clear*-na nb nc nd ne nf;omega};{clear*-na nb nc nd ne nf;omega};{clear*-na nb nc nd ne nf;omega};{clear*-;omega};{clear*-nc;omega};{clear*-na nb nc nd ne nf;omega};{clear*-nc ah;omega};{clear*-ex ey nc nd;omega};{clear*-ex nc nf;omega};{clear*-na nb nc nd ne nf ng;omega}
end
section
set_option maxHeartbeats 4494000
open ucs
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
lemma row_c (r:Cell .qa o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:Prior .qa k l s a d o i b yy P R H T v):
 0<=grade .qa k l s a d o (a%2) i b yy P R H T v w:=by have p:=r.data.site;have r3:=r.bs;have r5:=r.data.leading;have r6:=r.data.middle;have q:=r.data.factor;have j:=r.data.wronskian;have t:=r.data.plane;have aa:=r.data.plane_upper;have ab:=r.data.determinant;have ac:=r.data.companion;have ad:=r.data.source;have x:=r.data.second_source;have ai:=r.data.denominator;have c:=r.data.second_factor;have ar:=r.data.second_wronskian;have aj:=r.data.polar;have ae:=r.data.polar_lower;have au:=r.data.leading_odd;have af:=r.data.quartic;have av:=r.data.fourth;have ag:=r.data.second_companion;have aw:=r.data.parity37;have ah:=r.g0;have ax:=r.g1;have ak:=r.node;have ay:=r.par;have al:=r.s0;have n:=r.ke;have az:=r.boost;have am:=r.h0;have an:=r.hc;have ao:=r.tp;have ap:=r.ro;have aA:=r.one;have aB:=r.sharp;have aC:=r.sharper;have tr:=r.tr;have red:=r.red;have aq:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl;obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl;simp only[Tag.route,Route.point] at op;obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have he:=spec.new;simp only[Tag.extra] at he;obtain ⟨na,nb,⟨nc,nd,ne,nf,ng⟩⟩:=he;subst zd;clear*-eu ex ey ez hh je la nb nd ne op previous p aa ab ac ad x ai c aj ae af ag ah ak r3 al n am an ao ap r43 r44 r45 r47 r5 r6 q j t tr tv tw tx ty tz we aq;refine tree_c (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%2)) (rB:=((xr+uu)%2)) (rC:=((xr)%2)) (rD:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_;{clear*-p;omega};{clear*-r3;omega};{clear*-p;omega};{clear*-p;omega};{clear*-am;omega};{clear*-an;omega};{clear*-hh;omega};{clear*-r5;omega};{clear*-r5;omega};{clear*-;omega};{clear*-t;omega};{clear*-aa j;omega};{clear*-ab;omega};{clear*-ab t;omega};{clear*-x c;omega};{clear*-x c;omega};{clear*-c r44 r6 q;omega};{clear*-ah;omega};{clear*-al;omega};{clear*-ai;omega};{clear*-aq;omega};{clear*-r45;omega};{clear*-r47;omega};{clear*-p ad x c r44 r5 r6 q;omega};{clear*-p ad x c r44 r5 r6 q;omega};{clear*-ao;omega};{clear*-ap;omega};{clear*-c af r44 q;omega};{clear*-c af r44 r6 q t;omega};{clear*-ac j;omega};{clear*-aa ac j t;omega};{clear*-ae j;omega};{clear*-aa ae j t;omega};{clear*-aj j;omega};{clear*-p c ah ak r43 r44 q;omega};{clear*-c ag r43;omega};{clear*-c ag r43;omega};{clear*-j tr;omega};{clear*-ex;omega};{clear*-ex;omega};{clear*-ey;omega};{clear*-ey;omega};{clear*-eu;omega};{clear*-eu;omega};{clear*-ez;omega};{clear*-ez;omega};{clear*-tx;omega};{clear*-ty;omega};{clear*-tz;omega};{clear*-tv;omega};{clear*-tw;omega};{clear*-la;omega};{clear*-la;omega};{clear*-la;omega};{clear*-nb;omega};{clear*-nd;omega};{clear*-previous;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-nb;omega};{clear*-;omega};{clear*-;omega};{clear*-nd;omega};{clear*-;omega};{clear*-;omega};{clear*-ne;omega};{clear*-n;omega};{clear*-ex ey je op we;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-ex;omega};{clear*-;omega};{clear*-n;omega};{clear*-n;omega};{clear*-;omega};{clear*-;omega};{clear*-ex ey je op we;omega};{clear*-n;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-eu ex;omega};{clear*-eu ex ey je op we;omega};{clear*-eu ex ey je op we;omega};{clear*-;omega};{clear*-eu ex ey je op we;omega};{clear*-;omega};{clear*-n;omega};{clear*-n;omega};{clear*-;omega}
end
section
set_option maxHeartbeats 3600000
open ucs
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
section
lemma row_g (r:Cell .eb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:Prior .eb k l s a d o i b yy P R H T v):
 0<=grade .eb k l s a d o (a%2) i b yy P R H T v w:=by have n:=r.data.site;have r3:=r.bs;have t:=r.data.leading;have r6:=r.data.middle;have p:=r.data.factor;have j:=r.data.wronskian;have x:=r.data.plane;have aa:=r.data.plane_upper;have ab:=r.data.determinant;have ac:=r.data.companion;have ad:=r.data.source;have q:=r.data.second_source;have ah:=r.data.denominator;have c:=r.data.second_factor;have ae:=r.data.second_wronskian;have ai:=r.data.polar;have af:=r.data.polar_lower;have ax:=r.data.leading_odd;have aj:=r.data.quartic;have ak:=r.data.fourth;have al:=r.data.second_companion;have ay:=r.data.parity37;have ag:=r.g0;have az:=r.g1;have am:=r.node;have aA:=r.par;have an:=r.s0;have aB:=r.ke;have aC:=r.boost;have ao:=r.h0;have ap:=r.hc;have aq:=r.tp;have ar:=r.ro;have aD:=r.one;have au:=r.sharp;have av:=r.sharper;have tr:=r.tr;have red:=r.red;have aw:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl;obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl;simp only[Tag.route,Route.point] at op;obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl;obtain ⟨pa,pc⟩:=old₁ true;obtain ⟨pb,pd⟩:=old₁ false;simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd;have pe:=old₂ (by simp[Tag.route]);simp only[Tag.route,uey] at pe;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have he:=spec.new;simp only[Tag.extra] at he;obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,ng,nh,ni⟩:=he;subst zd;clear*-eu ex ey ez hh je na nb nc nd ne nf ng nh op pc pd pe previous n aa ab ac ad q ah c ae ai af aj ak al ag am r3 an ao ap aq ar au av r43 r44 r45 r47 t r6 p j x red tu tv tz we aw;refine tree_g (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R-T)%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_;{clear*-n;omega};{clear*-r3;omega};{clear*-n;omega};{clear*-n;omega};{clear*-ao;omega};{clear*-ap;omega};{clear*-hh;omega};{clear*-t;omega};{clear*-t;omega};{clear*-;omega};{clear*-x;omega};{clear*-aa j;omega};{clear*-ab;omega};{clear*-ab x;omega};{clear*-q c;omega};{clear*-q c;omega};{clear*-c r44 r6 p;omega};{clear*-ag;omega};{clear*-an;omega};{clear*-ah;omega};{clear*-aw;omega};{clear*-red;omega};{clear*-r45;omega};{clear*-r47;omega};{clear*-n ad q c r44 t r6 p;omega};{clear*-n ad q c r44 t r6 p;omega};{clear*-aq;omega};{clear*-ar;omega};{clear*-ak;omega};{clear*-c aj r44 p;omega};{clear*-ac j;omega};{clear*-aa ac j x;omega};{clear*-af j;omega};{clear*-aa af j x;omega};{clear*-ai j;omega};{clear*-n c ag am r43 r44 p;omega};{clear*-c al r43;omega};{clear*-c ae au r43 j;omega};{clear*-c ae av r43;omega};{clear*-ex;omega};{clear*-ex;omega};{clear*-ey;omega};{clear*-eu;omega};{clear*-eu;omega};{clear*-ez;omega};{clear*-ez;omega};{clear*-tz;omega};{clear*-tu;omega};{clear*-tv;omega};{clear*-ex ey je op we;omega};{clear*-previous;omega};{clear*-pc;omega};{clear*-pd;omega};{clear*-pe;omega};{clear*-na nb nc nd ne nf;omega};{clear*-ex ey je op we;omega};{clear*-;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-;omega};{clear*-na nb nc nd ne nf;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega};{clear*-ex ey je na nb nc nd ne nf ng nh op we;omega}
end
section
lemma row_l (r:Cell .eight o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:Prior .eight k l s a d o i b yy P R H T v):
 0<=grade .eight k l s a d o (a%2) i b yy P R H T v w:=by
 have n:=r.data.site;have x:=r.bs;have r5:=r.data.leading;have r6:=r.data.middle;have q:=r.data.factor;have j:=r.data.wronskian;have p:=r.data.plane;have aa:=r.data.plane_upper;have ab:=r.data.determinant;have ad:=r.data.companion;have ai:=r.data.source;have ac:=r.data.second_source;have aj:=r.data.denominator;have c:=r.data.second_factor;have ak:=r.data.second_wronskian;have al:=r.data.polar;have ae:=r.data.polar_lower;have az:=r.data.leading_odd;have af:=r.data.quartic;have am:=r.data.fourth;have ag:=r.data.second_companion;have aA:=r.data.parity37;have ah:=r.g0;have aB:=r.g1;have an:=r.node;have aC:=r.par;have aD:=r.s0;have t:=r.ke;have ao:=r.boost;have ap:=r.h0;have aq:=r.hc;have ar:=r.tp;have au:=r.ro;have av:=r.one;have aw:=r.sharp;have aE:=r.sharper;have tr:=r.tr;have red:=r.red;have ax:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl;obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl;simp only[Tag.route,Route.point] at op;obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl;obtain ⟨pa,pc⟩:=old₁ true;obtain ⟨pb,pd⟩:=old₁ false;simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd;have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have he:=spec.new;simp only[Tag.extra] at he;have na:=he;subst zd;clear*-eu ex ey ez hh je la op pa pb pc pd pe previous n aa ab ad ai ac aj c ak al ae af am ag ah an x t ao ap aq ar au av aw r43 r44 r45 r47 r5 r6 q j p red tr tv we ax
 suffices ay:0<=7*k-l-7*s+2*a+3*d-o-(a%2)+23*i-8*b+R+H by simp only[grade];clear*-ay;omega
 refine tree_l (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 .clear*-x;omega
 .clear*-x;omega
 .clear*-n;omega
 .clear*-n;omega
 .clear*-ap;omega
 .clear*-aq;omega
 .clear*-hh;omega
 .clear*-r5;omega
 .clear*-r5;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-p;omega
 .clear*-aa j;omega
 .clear*-ab;omega
 .clear*-ab p;omega
 .clear*-ac c;omega
 .clear*-ac c;omega
 .clear*-c r44 r6 q;omega
 .clear*-ah;omega
 .clear*-aj;omega
 .clear*-ax;omega
 .clear*-red;omega
 .clear*-r45;omega
 .clear*-r47;omega
 .clear*-n ai ac c r44 r5 r6 q;omega
 .clear*-ar;omega
 .clear*-au;omega
 .clear*-am;omega
 .clear*-c af r44 q;omega
 .clear*-c af r44 r6 q p;omega
 .clear*-ad j;omega
 .clear*-aa ad j p;omega
 .clear*-ae j;omega
 .clear*-aa ae j p;omega
 .clear*-al j;omega
 .clear*-n c ah an r43 r44 q;omega
 .clear*-n x ao;omega
 .clear*-n ab x av p;omega
 .clear*-c ag r43;omega
 .clear*-c ag r43;omega
 .clear*-c ak aw r43 j;omega
 .clear*-j tr;omega
 .clear*-ex;omega
 .clear*-ex;omega
 .clear*-ey;omega
 .clear*-ey;omega
 .clear*-eu;omega
 .clear*-ez;omega
 .clear*-tv;omega
 .clear*-la;omega
 .clear*-previous;omega
 .clear*-pa;omega
 .clear*-pd;omega
 .clear*-pb;omega
 .clear*-pc;omega
 .clear*-pe;omega
 .clear*-t;omega
 .clear*-ex ey je op we;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-;omega
 .clear*-ex ey je op we;omega
 .clear*-;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op t we;omega
 .clear*-ex ey je op t we;omega
 .clear*-ex ey je op t we;omega
 .clear*-ex ey je op we;omega
 .clear*-ex ey je op we;omega
end
section
lemma row_d (r:Cell .qb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(pr:Prior .qb k l s a d o i b yy P R H T v):
 0<=grade .qb k l s a d o (a%2) i b yy P R H T v w:=by have j:=r.data.site;have r3:=r.bs;have n:=r.data.leading;have x:=r.data.middle;have p:=r.data.factor;have t:=r.data.wronskian;have r9:=r.data.plane;have aa:=r.data.plane_upper;have ac:=r.data.determinant;have af:=r.data.companion;have ab:=r.data.source;have q:=r.data.second_source;have ag:=r.data.denominator;have c:=r.data.second_factor;have ah:=r.data.second_wronskian;have ai:=r.data.polar;have aj:=r.data.polar_lower;have ax:=r.data.leading_odd;have ak:=r.data.quartic;have al:=r.data.fourth;have am:=r.data.second_companion;have ay:=r.data.parity37;have ad:=r.g0;have az:=r.g1;have an:=r.node;have aA:=r.par;have ao:=r.s0;have ap:=r.ke;have ae:=r.boost;have aq:=r.h0;have ar:=r.hc;have au:=r.tp;have aB:=r.ro;have aC:=r.one;have aD:=r.sharp;have av:=r.sharper;have tr:=r.tr;have red:=r.red;have aw:=r.yr;have hh:=r.hh;have la:=r.large;obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl;obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl;simp only[Tag.route,Route.point] at op;obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl;obtain ⟨pa,pc⟩:=old₁ true;obtain ⟨pb,pd⟩:=old₁ false;simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace;have he:=spec.new;simp only[Tag.extra] at he;obtain ⟨na,nb,⟨nc,nd⟩⟩:=he;subst zd;clear*-eu ex ey ez je la nc nd op pa pb previous j aa ac af ab q ag c ah ai aj ak al am ad an r3 ao ap ae aq ar au av r43 r44 r45 n x p t r9 red tr tu tw ty we aw;refine tree_d (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rB:=((xr)%2)) (rC:=((yr)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_;{clear*-j;omega};{clear*-r3;omega};{clear*-j;omega};{clear*-j;omega};{clear*-aq;omega};{clear*-ar;omega};{clear*-n;omega};{clear*-n;omega};{clear*-;omega};{clear*-;omega};{clear*-r9;omega};{clear*-aa t;omega};{clear*-ac;omega};{clear*-ac r9;omega};{clear*-q c;omega};{clear*-q c;omega};{clear*-c r44 x p;omega};{clear*-ad;omega};{clear*-ao;omega};{clear*-ag;omega};{clear*-aw;omega};{clear*-red;omega};{clear*-r45;omega};{clear*-j ab q c r44 n x p;omega};{clear*-j ab q c r44 n x p;omega};{clear*-j ab q c r44 n x p;omega};{clear*-au;omega};{clear*-al;omega};{clear*-c ak r44 p;omega};{clear*-aa af t r9;omega};{clear*-aa aj t r9;omega};{clear*-ai t;omega};{clear*-j c ad an r43 r44 p;omega};{clear*-j r3 ae n;omega};{clear*-j r3 ae;omega};{clear*-c am r43;omega};{clear*-c ah av r43;omega};{clear*-t tr;omega};{clear*-ex;omega};{clear*-ex;omega};{clear*-ey;omega};{clear*-ey;omega};{clear*-eu;omega};{clear*-eu;omega};{clear*-ez;omega};{clear*-ez;omega};{clear*-ty;omega};{clear*-tu;omega};{clear*-tw;omega};{clear*-la;omega};{clear*-ex ey je op we;omega};{clear*-nc;omega};{clear*-nd;omega};{clear*-previous;omega};{clear*-pa;omega};{clear*-pb;omega};{clear*-;omega};{clear*-;omega};{clear*-nc;omega};{clear*-;omega};{clear*-;omega};{clear*-ap;omega};{clear*-;omega};{clear*-ex ey je op we;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-;omega};{clear*-ex;omega};{clear*-ex;omega};{clear*-ex;omega};{clear*-ex;omega};{clear*-;omega};{clear*-ex;omega}
end
end
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
set_option maxRecDepth 6400
set_option maxHeartbeats 1700000
open ucs
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}
section
set_option maxHeartbeats 3900000 in
lemma row_e (r:Cell .lg o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):
 0<=grade .lg k l s a d o (a%2) i b yy P R H T v w:=by simp only[grade];have r0:=r.data.site;have r3:=r.bs;have r5:=r.data.leading;have r6:=r.data.middle;have r7:=r.data.factor;have r8:=r.data.wronskian;have r9:=r.data.plane;have c:=r.data.determinant;have j:=r.data.companion;have n:=r.data.denominator;have p:=r.data.quartic;have q:=r.data.second_companion;have t:=r.g0;have x:=r.node;have z:=r.par;have aa:=r.ke;have ab:=r.h0;have ac:=r.tp;have ad:=r.ro;obtain ⟨r43,r44,r45,r46,r47,dy⟩:=r.ze rfl;obtain ⟨J,W,r48,r49,op⟩:=loc_old r.raw rfl;simp only[Tag.route,Route.point] at op;obtain ⟨r50,r51,r52⟩:=op;have ae:=r.tr;have af:=r.hh;subst zd;clear*-r0 c j n p q t x r3 z aa ab ac ad r44 r45 r48 r49 r5 r51 r52 ae af r6 r7 r8 r9;grind (liaSteps:=96471) (splits:=44) -ring
end
section
lemma row_p (r:Cell .np o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):
 0<=grade .np k l s a d o (a%2) i b yy P R H T v w:=by simp only[grade];have r0:=r.data.site;have r6:=r.data.middle;have r7:=r.data.factor;have r8:=r.data.wronskian;have r9:=r.data.plane;have j:=r.data.plane_upper;have n:=r.data.companion;have p:=r.data.source;have q:=r.data.second_source;have t:=r.data.second_factor;have x:=r.data.quartic;have z:=r.data.fourth;have aa:=r.tp;have ab:=r.ro;obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl;have ac:=r.tr;have ad:=r.hh;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,t1,t2,spec⟩:=r.raw.atPlace;have c:=spec.prod rfl;clear*-ex c r0 j n p q t x z aa ab r43 r44 r45 r46 ac ad r6 r7 r8 r9;grind -ring
end
section
lemma row_s (r:Cell .ns o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w):
 0<=grade .ns k l s a d o (a%2) i b yy P R H T v w:=by simp only[grade];have z:=r.bs;have r5:=r.data.leading;have r6:=r.data.middle;have r8:=r.data.wronskian;have r9:=r.data.plane;have j:=r.data.plane_upper;have n:=r.data.determinant;have p:=r.data.companion;have q:=r.data.second_factor;have t:=r.data.polar;have x:=r.par;obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl;obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,t1,t2,spec⟩:=r.raw.atPlace;have c:=spec.new;simp only[Tag.extra] at c;obtain ⟨hg,hh,hx,hy,hu,hz⟩:=c;clear*-ex hg hh hu hx hy hz j n p q t z x r44 r46 r5 r6 r8 r9;grind -ring
end
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
lemma charge {c:Tag} {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w:ℤ}(r:Cell c o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w)(p:Prior c k l s a d o i b yy P R H T v):0<=grade c k l s a d o (a%2) i b yy P R H T v w:=by
 cases c with
 | pa=>exact row_a r p
 | pb=>exact row_b r p
 | qa=>exact row_c r p
 | qb=>exact row_d r p
 | lg=>exact row_e r
 | ea=>exact row_f r p
 | eb=>exact row_g r p
 | tilt=>exact row_h r p
 | ha=>exact row_i r p
 | hb=>exact row_j r p
 | four=>exact row_k r p
 | eight=>exact row_l r p
 | np=>exact row_p r
 | nq=>exact row_q r p
 | nr=>exact row_r r p
 | ns=>exact row_s r
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end UnitCpCharge60
section UnitCpTotal60
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
section
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open ucs
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
local notation "deg" => spatialDegree
attribute [local irreducible] Ndom
private lemma nz38 (p:K[X])(a:p≠0):planeMap p≠0:=
 fun z=> a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
variable {D:ubN} {s:ubh D} {p q:K[X]} {R T:E} {r:K[X]}
 {A:NativeAlphaData s p q R T} {c:Tag} {v w:G}
lemma uCNg (A:NativeAlphaData s p q R T)(b:D.gj 1≠0):
 4*(height A+(A.layer.den.natDegree:ℤ))<= ((D.gj 2).natDegree:ℤ)+(((D.gj 1).natDegree:ℤ)-2097152)-
  2*deg A.layer.next:=by
 have g:Ndom≠0:=by
  intro z;have d:=udu;rw[z,natDegree_zero] at d;omega
 have e:planeMap A.Y≠0 :=
  nz38 _ (uic (c:=C A.eta) A.layer.coprime).ne_zero
 have f:udN D=A.layer.next^2*planeMap A.Y:=A.layer.factor;have a:=congrArg spatialDegree f;unfold udN at a
 rw[ufz (nz38 _ (mul_ne_zero D.ucc b)) (nz38 _ g),
   uc8 (pow_ne_zero 2 A.layer.next_ne) e,udA A.layer.next_ne,
   spatialDegree_algebraMap,spatialDegree_algebraMap,spatialDegree_algebraMap,
   natDegree_mul D.ucc b,udu] at a
 have h:4*max A.layer.num.natDegree A.layer.den.natDegree<= A.Y.natDegree :=
  uAZZ (C A.eta) A.layer.num A.layer.den (natDegree_C _) A.layer.den_ne
 unfold height;omega
private lemma uAFs (A:NativeAlphaData s p q R T):524288<=A.nu.natDegree:=by
 let U:=((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
 have e:((C A.gamma)^4*U).natDegree<=2:=by
  have t:U.natDegree<=2:=by
   have a:=natDegree_add_le (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2);have b:=natDegree_mul_le (p:=(C A.eta)^2) (q:=(Polynomial.X:K[X])^2);simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at a b;exact a.trans (max_le (by decide) b)
  have d:=natDegree_mul_le (p:=(C A.gamma)^4) (q:=U);rw[natDegree_pow,natDegree_C,mul_zero,zero_add] at d;exact d.trans t
 have c:Ndom=A.nu^4+(C A.gamma)^4*U:=A.loc;have d:=natDegree_add_le (A.nu^4) ((C A.gamma)^4*U);rw[<-c,udu,natDegree_pow] at d;omega
lemma exactT (A:NativeAlphaData s p q R T)(k:R≠0)(c:T≠0)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(m:NativeAlphaData.bound4 D s-2097152<4*spatialDegree R)(l:spatialDegree T+524288 <= spatialDegree R):
  deg R=deg T+524288:=by
 have j:=A.u2l c norm
 have f:A.nu.natDegree=524288:=by
  have r:=uAFs A;let U:=((Polynomial.X:K[X])+(C A.eta)^2*Polynomial.X^2)
  have n:((C A.gamma)^4*U).natDegree<=2:=by
   have t:U.natDegree<=2:=by
    have a:=natDegree_add_le (Polynomial.X:K[X]) ((C A.eta)^2*Polynomial.X^2);have b:=natDegree_mul_le (p:=(C A.eta)^2) (q:=(Polynomial.X:K[X])^2);simp only[natDegree_pow,natDegree_C,natDegree_X,mul_zero,zero_add,mul_one] at a b;exact a.trans (max_le (by decide) b)
   have d:=natDegree_mul_le (p:=(C A.gamma)^4) (q:=U);rw[natDegree_pow,natDegree_C,mul_zero,zero_add] at d;exact d.trans t
  have i:Ndom=A.nu^4+(C A.gamma)^4*U:=A.loc;have e:((C A.gamma)^4*U).natDegree<(A.nu^4).natDegree:=by rw[natDegree_pow];omega
  have d:=natDegree_add_eq_left_of_natDegree_lt e;rw[<-i,udu,natDegree_pow] at d;omega
 have g:planeMap A.nu≠0:=by
  intro z;have nu:A.nu=0:=(IsFractionRing.injective K[X] E) (by simpa [planeMap] using z)
  rw[nu,natDegree_zero] at f;omega
 have lo:spatialDegree R <= spatialDegree T+524288:=by
  by_contra! h
  have e:spatialDegree (planeMap A.nu*T)<spatialDegree R:=by
   rw[uc8 g c,spatialDegree_algebraMap,f];omega
  obtain ⟨un,eq⟩:=usV (mul_ne_zero g c) k e;rw[add_comm] at un eq;have o:=j.2.resolve_left un;omega
 exact le_antisymm lo l
lemma uAzp
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(b:A.P=0):height A=(max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree:=by
 obtain ⟨u,un,hd,hn,_⟩:=A.u1t B b
 have a (p:K[X]):(C u*p).natDegree=p.natDegree:=by
  by_cases h:p=0
  .rw[h,mul_zero]
  rw[natDegree_mul (C_ne_zero.mpr un) h,natDegree_C,zero_add]
 rw[hd,hn,a,a]
 rfl
lemma Pass.old (j:Pass A r c v w)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):
 A.P=0->v≠0 /\
   spatialDegree v<=c.route.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T)
    ((max B.num.natDegree B.den.natDegree:ℤ)-A.layer.den.natDegree) (spatialDegree R) /\
   ∀ x:L,
    let o:=ord x (ext A.layer.next);let l:=-ord x (ext (ud5 s q r));let a:=ord x (ext (planeMap (D.gj 2)));let g:=ord x (ext (planeMap A.G));let z:=ord x (ext (planeMap B.den));let H:=ord x (ext (udG p q r))
    ∃ J W:ℤ,2*J=o-l+2*z-2*a/\2*W=H-2*a /\
     c.route.point (g-z) J W (ord x (ext R)) (ord x (ext T)) (ord x v):=by
 intro b;refine ⟨j.vn,by rw[<-uAzp B b];exact j.vc,?_⟩
 intro x;obtain ⟨u,un,hd,_⟩:=A.u1t B b
 have d:ord x (ext (planeMap B.den))=ord x (ext (planeMap A.layer.den)):=by
  rw[hd,map_mul,map_mul,ord_mul x ((_root_.map_ne_zero ext).mpr (nz38 _ (C_ne_zero.mpr un)))
   ((_root_.map_ne_zero ext).mpr (nz38 _ A.layer.den_ne)),uiZ,zero_add]
 dsimp only;rw[d];exact loc_old (j.atSite x) (j.same.mpr b)
lemma uBly (A:NativeAlphaData s p q R T)(p0:s.P0≠0)(d:q≠0)(r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(a:q^2=(D.gj 2*D.gj 1).derivative)(b:r^2=(D.gj 1*D.gj 0).derivative)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(o:ℤ)(f:o=deg A.layer.next+2*(A.layer.den.natDegree:ℤ))(e:(q.natDegree:ℤ)=1048576+o):
  2*distance A=deg (planeMap q*ud5 s q r)-2*o:=by
 have c:=A.phi_ne r p0 p2 a b norm;have un:=ukT s p0 q r a b
 rw[uc8 (nz38 _ d) un,spatialDegree_algebraMap,A.shifted_eq r p2 a b norm,
   uc8 A.layer.next_ne (pow_ne_zero 2 c),udA c]
 unfold distance;omega
end
section
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ucs
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
private lemma nz (p:K[X])(a:p≠0):planeMap p≠0:=
 fun z=> a ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
attribute [local irreducible] Ndom
private noncomputable def support (u:G):Finset L:=
 (ratModel u).num.roots.toFinset∪(ratModel u).denom.roots.toFinset
private lemma ujZ (u:E)(un:u≠0)(s:Finset L)(h:support (ext u)⊆s):
  (∑ x∈s,ord x (ext u))=spatialDegree u:=by rw[ujp _ _ (Finset.subset_union_left.trans h) (Finset.subset_union_right.trans h)];exact uec jK u un
lemma collect {D:ubN} {s:ubh D}
  {p q:K[X]} {R T:E}(A:NativeAlphaData s p q R T)(B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)(p0:s.P0≠0)(bn:D.gj 1≠0)(qn:q≠0)(r:K[X])(p2:p^2=(D.gj 2*D.gj 0).derivative)(q2:q^2=(D.gj 2*D.gj 1).derivative)(r2:r^2=(D.gj 1*D.gj 0).derivative)(Rn:R≠0)(Tn:T≠0)(Φn:A.secondPhi B≠0)(norm:(D.f1.map planeMap).eval (planeValue s)/planeMap (D.gj 2)=
   (planeMap Ndom)^3*R^4+(planeMap Ndom)^4*T^4)(width:D.W_F+1-5*wY+2*(D.n0+D.n1)<531402)(cap: ∀ i,D.k i<=3)(ab: ∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 \/
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0)
  {c:Tag} {v w:G}(j:Pass A r c v w):
  let k:=spatialDegree (udG p q r)-4*(D.n3:ℤ);let l:=-spatialDegree (ud5 s q r);let f:ℤ:=A.secondPhiPoleDegree B;let i:ℤ:=(D.n0+D.n1:ℕ);let a:ℤ:=(D.gj 2).natDegree;let d:=spatialDegree B.next;let o:=spatialDegree A.layer.next;let b:ℤ:=D.n1;let z:ℤ:=(uby.denominator (D.gj 2)).natDegree;let y:ℤ:=A.layer.den.natDegree
  0<=grade c k l f a d o z i b y (spatialDegree A.P) (spatialDegree R) D.n3 (spatialDegree T)
   (c.route.cap ((NativeAlphaData.bound4 D s-2097152)/2+2*spatialDegree T) (height A) (spatialDegree R))
   (slit72 c (c.limit (NativeAlphaData.bound4 D s) (distance A) (height A))
    (a+2*spatialDegree R-(k+4*(D.n3:ℤ))/2) (height A+spatialDegree R-distance A)):=by
 let k:=udG p q r;let u:=ud5 s q r;let a:=planeMap (D.gj 2);let Φ:=ext (A.secondPhi B);let ai:=(ratModel Φ).denom.roots.toFinset;let al:=support (ext k)∪support (ext u);let am:=support (ext B.next)∪(support (ext A.P)∪support (ext a));let ag:=((D.gj 2).map jK).roots.toFinset;let ad:=(ai∪uil D)∪((ui8 D∪ag)∪support (ext A.layer.next));let den:=planeMap A.layer.den;let ae:=support (ext den)∪(support v∪((support (ext R)∪support (ext T))∪support w));let set:=(al∪am)∪(ad∪ae)
 have ck:support (ext k)⊆set:=
  Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
 have cu:support (ext u)⊆set:=
  Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
 have cf:support (ext B.next)⊆set:=
  Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left)
 have cp:support (ext A.P)⊆set:=Finset.subset_union_left.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
 have ca:support (ext a)⊆set:=Finset.subset_union_right.trans
  (Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left))
 have g:ad⊆set:=Finset.subset_union_left.trans Finset.subset_union_right;have n:ae⊆set:=Finset.subset_union_right.trans Finset.subset_union_right;have cd:support (ext den)⊆set:=Finset.subset_union_left.trans n;have cv:support v⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans n)
 have ah:support (ext R)∪support (ext T)⊆set:=
  Finset.subset_union_left.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans n))
 have cw:support w⊆set:=
  Finset.subset_union_right.trans (Finset.subset_union_right.trans (Finset.subset_union_right.trans n))
 have cr:support (ext R)⊆set:=Finset.subset_union_left.trans ah;have aq:=ujZ T Tn set (Finset.subset_union_right.trans ah);have rs:=ujZ R Rn set cr;have ct:ai⊆set:=Finset.subset_union_left.trans (Finset.subset_union_left.trans g);have cc:uil D⊆set:=Finset.subset_union_right.trans (Finset.subset_union_left.trans g);have co:ui8 D∪ag⊆set:=Finset.subset_union_left.trans (Finset.subset_union_right.trans g);have cl:support (ext A.layer.next)⊆set:=Finset.subset_union_right.trans (Finset.subset_union_right.trans g);have ks:=ujZ k (ukF s p q r p2 q2 r2) set ck;have us:=ujZ u (ukT s p0 q r q2 r2) set cu;have fs:=ujZ B.next B.next_ne set cf;have ts:=uxK Φ set ct;have ac:=uo9 D cap set cc;have ak:=umP D set;have aa:=ujZ a (nz _ D.ucc) set ca
 have aj:(∑ x∈set,ord x (ext a))=((D.gj 2).natDegree:ℤ):=by
  dsimp only[a] at aa;rw[spatialDegree_algebraMap] at aa;exact aa
 let z:ℤ:=(uby.denominator (D.gj 2)).natDegree;let t (x:L):=ord x (ext a)%2
 have ao:(∑ x∈set,t x)=z:=by
  have h:=unq jK (D.gj 2) D.ucc set
   (Finset.subset_union_right.trans co)
  unfold z;rw[h,Nat.cast_sum];apply Finset.sum_congr rfl;intro x _;dsimp only[t,a];rw[ucj];omega
 let b:=uem D;have bs:(∑ x∈set,b x)=(D.n1:ℤ):=urE D set (Finset.subset_union_left.trans co);have ls:=ujZ A.layer.next A.layer.next_ne _ cl;let f (x:L):=((-ord x Φ).toNat:ℤ)
 have zs:(∑ x∈set,f x)=((A.secondPhiPoleDegree B):ℤ):=by
  dsimp only[f];rw[<- Nat.cast_sum,ts]
  rfl
 have pn (x:L):f x=max 0 (-ord x Φ):=by dsimp only[f];omega
 let val (x:L):=ord x (ext k)-4*udQ D x
 have vs:(∑ x∈set,val x)=spatialDegree k-4*(D.n3:ℤ):=by
  dsimp only[val];rw[Finset.sum_sub_distrib,<- Finset.mul_sum,ks,ac]
 have ds:(∑ x∈set,ord x (ext den))=(A.layer.den.natDegree:ℤ):=by
  have h:=ujZ den (nz _ A.layer.den_ne) set cd;dsimp only[den] at h;rwa[spatialDegree_algebraMap] at h
 have dv:(∑ x∈set,ord x v)=spatialDegree v:=
  ujp v set (Finset.subset_union_left.trans cv) (Finset.subset_union_right.trans cv)
 have dw:(∑ x∈set,ord x w)=spatialDegree w:=
  ujp w set (Finset.subset_union_left.trans cw) (Finset.subset_union_right.trans cw)
 have ps:(∑ x∈set,ord x (ext A.P))=spatialDegree A.P:=by
  by_cases h:A.P=0
  .rw[ujp _ _ (Finset.subset_union_left.trans cp) (Finset.subset_union_right.trans cp),
     h,map_zero]
   simp[spatialDegree]
  exact ujZ A.P h set cp
 have ap (x:L) (_:x∈set):
   0<=grade c (val x) (-ord x (ext u)) (f x) (ord x (ext a)) (ord x (ext B.next))
    (ord x (ext A.layer.next)) (t x) (ucY D x) (b x) (ord x (ext den))
    (ord x (ext A.P)) (ord x (ext R)) (udQ D x) (ord x (ext T)) (ord x v) (ord x w):=by
  obtain ⟨e,m,π₀,rw₀⟩:=site A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap ab x j;rw[pn];exact charge rw₀ (prior A B p0 bn qn r p2 q2 r2 Rn Tn Φn norm width cap ab x j)
 have af:=Finset.sum_nonneg ap
 have an:=uCMo c set val (fun x=> -ord x (ext u)) f (fun x=> ord x (ext a))
    (fun x=>ord x (ext B.next)) (fun x=>ord x (ext A.layer.next)) t (ucY D) b
    (fun x=>ord x (ext den)) (fun x=>ord x (ext A.P)) (fun x=>ord x (ext R)) (udQ D)
    (fun x=>ord x (ext T)) (fun x=>ord x v) (fun x=>ord x w)
 rw[an,vs,Finset.sum_neg_distrib,us,zs,aj,fs,ls,ao,bs,ds,ps,rs,ac,aq,dv,dw] at af;exact uCMn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ af ak j.vc (by simpa only[sub_add_cancel] using j.lc72)
end
