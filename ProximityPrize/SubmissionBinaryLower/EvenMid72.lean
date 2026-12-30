import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.PayD53
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucl
def uADD (active:Bool)(i b v k r e w a g c D:ℤ) : Prop :=
 ugh.EvenSite47 16 i b v k r e w a g c /\
 0<=g /\ c=g-16*((g/16)%2) /\
 (if active then ∃ z u n:ℤ,T60.EFrame false 4 3 i b v k r e w g a z u n D else 16 ∣ k-r+w)
lemma uh2 {d t:ℤ}(b:d∣t)(a:0<d)(n:ℤ):t<=d*n\/d*(n+1)<=t:=by
 obtain ⟨w,rfl⟩:=b;obtain h|h:=le_or_gt w n
 .exact .inl (mul_le_mul_of_nonneg_left h a.le)
 exact .inr (mul_le_mul_of_nonneg_left (by omega) a.le)
lemma ugX (x n:ℤ):x<=n\/n+1<=x:=by omega
variable {i b v k r e w a g c D:ℤ}
lemma uCBL (h:uADD false i b v k r e w a g c D):
  84205*v-202568*i+(113359)*b<=16375*k+54000*r-44250*w-25000*e+18125*c:=by
  obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h;have d:e<=r:=by clear*-rn er eu;omega
  have f:2∣r-e:=Int.dvd_of_emod_eq_zero er;have j:g<=c+16:=by clear*-hc;omega
  have o:32∣c:=by clear*-gd hc;omega
  have m:a-1<=a-a%2:=by omega
  have n:0<=a-a%2:=by clear*-an;omega
  have p:2∣a-a%2:=by omega
  have l:v=0\/v=1:=by clear*-ii iv vn;omega
  have h16:16∣k-r+w:=fr;have vc:v=0\/v=1/\a=1:=l.imp_right fun hv=>⟨hv,av hv⟩
  rcases cs with hw|⟨we,wu,wp,hg⟩
  .rcases vc with nv0|⟨hv,va⟩
   .rcases ugX (k) (0) with p1|p1
    .clear*-bi cn ii p1 d rn so vn;lia
    .clear*-bi cn eu hw ii nv0 p1 d;lia
   .rcases uh2 h16 (by decide) (0) with p1|p1
    .rcases ugX (w-r) (-2) with p2|p2
     .clear*-bi cn hv ii p1 p2 d so;lia
     .clear*-bn hv iv p1 p2 rn so;lia
    .clear*-bi cn eu hv hw ii p1 d;lia
  rcases hg with g16|⟨ge,gr⟩
  .rcases uh2 h16 (by decide) (1) with p0|p0
   .rcases ugX (w-r) (6) with p1|p1
    .rcases vc with nv0|⟨hv,va⟩
     .rcases ugX (k) (9) with p3|p3
      .clear*-an bi cn eu g16 p1 p3 so vn we;lia
      .clear*-an bi cn eu g16 ii nv0 p0 p3 we;lia
     .clear*-bi cn eu g16 hv ii p0 so va we;lia
    .clear*-an bi cn eu g16 p0 p1 so vn we;lia
   .rcases vc with nv0|⟨hv,va⟩
    .rcases ugX (w-r) (10) with p2|p2
     .clear*-an bi cn eu g16 ii nv0 p0 p2 we;lia
     .rcases uh2 f (by decide) (5) with p3|p3
      .rcases ugX (r) (10) with p4|p4
       .clear*-an g16 iv p4 vn we wu;lia
       .rcases ugX (i) (0) with p5|p5
        .clear*-g16 p2 p3 p4 p5 wp;lia
        .rcases ugX (w-r) (11) with p6|p6
         .clear*-bi cn eu nv0 p0 p4 p5 p6;lia
         .clear*-g16 iv p3 p4 p6 vn wp;lia
      .rcases ugX (i) (0) with p4|p4
       .clear*-en g16 p2 p3 p4 wp;lia
       .clear*-bi cn en g16 nv0 p0 p3 p4 wp;lia
    .clear*-bi cn eu g16 hv ii p0 va we wu;lia
  .rcases uh2 h16 (by decide) (2) with p0|p0
   .clear*-an bi eu ge gr ii p0 so vn we;lia
   .rcases uh2 f (by decide) (11) with p1|p1
    .clear*-bi eu gr ii p0 p1 vn wp wu;lia
    .rcases uh2 gd (by decide) (2) with p2|p2
     .clear*-bi eu gr ii p1 p2 so wp wu;lia
     .rcases uh2 f (by decide) (15) with p3|p3
      .clear*-an bi eu j p2 p3 so vn we wu;lia
      .rcases uh2 h16 (by decide) (4) with p4|p4
       .clear*-bi ii j p2 p3 p4 so vn wu;lia
       .clear*-bi eu ii j p4 so vn wp wu;lia
end ProximityPrize.SubmissionBinaryLower.ucl
end
section ProofsEvenMid72
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucl
variable {i b v k r e w a g c D:ℤ}
lemma uAuW (h:uADD true i b v k r e w a g c D):
  4415204*v-9178672*i+(4589904)*b<=2397478*k+1215826*r-1715826*w-2613304*e+386696*(a-a%2)+517087*c+2886696*(if 0<g then e else 0)-465826*g+3726608*D:=by
  obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h;have o:e<=r:=by clear*-rn er eu;omega
  have m:2∣r-e:=Int.dvd_of_emod_eq_zero er;have p:g<=c+16:=by clear*-hc;omega
  have x:32∣c:=by clear*-gd hc;omega
  have j:a-1<=a-a%2:=by omega
  have d:0<=a-a%2:=by clear*-an;omega
  have s:2∣a-a%2:=by omega
  have q:v=0\/v=1:=by clear*-ii iv vn;omega
  simp only[if_true] at fr;obtain ⟨z,u,n,_,_,zn,_,zd,ord,lo,parts⟩:=fr;norm_num at parts zd ord;have f:-1<=D:=by clear*-lo;omega
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
  .have od:8*(u-z/8)=k-r+w:=by clear*-ord zd;omega
   have vc:v=0\/v=1/\a=1/\2<=r/\w<=0:=
    q.imp_right fun hv=>⟨hv,av hv,(three hv).1,(three hv).2.1⟩
   have aa:0<=w\/w<= -1/\-w<=k:=by
    obtain hw0|hl:=le_or_gt 0 w
    .exact .inl hw0
    .exact .inr ⟨by omega,neg hl⟩
   simp only[if_neg (show ¬0<g by omega)]
   rcases away with aw|aw
   .rcases vc with nv0|⟨hv,va,vr,vl⟩
    .rcases ugX (k) (0) with p2|p2
     .rcases ugX (u-z/8) (-1) with p3|p3
      .clear*-d bi cn eu gz ii kn f nv0 od p3 so;lia
      .rcases ugX (i) (0) with p4|p4
       .clear*-aw d bi cn gz od p2 p3 p4 o so vn;lia
       .rcases ugX (u-z/8) (0) with p5|p5
        .clear*-aw d bi cn eu gz od p4 p5 o so vn;lia
        .clear*-bn iv od p2 p5 rn so vn;lia
     .rcases uh2 m (by decide) (0) with p3|p3
      .rcases ugX (u-z/8) (0) with p4|p4
       .clear*-aw d bi cn eu gz ii nv0 od p2 p3 p4;lia
       .clear*-d bi cn eu gz hw ii f nv0 od p3 p4;lia
      .rcases ugX (u-z/8) (0) with p4|p4
       .clear*-aw d bi cn eu gz ii od p3 p4 so vn;lia
       .clear*-d bi cn eu gz hw ii f nv0 od p4 so;lia
    .clear*-aw d bi cn eu gz hv ii so vl vr;lia
   .rcases ugX (u-z/8) (-1) with p1|p1
    .clear*-d bi cn eu gz ii iv kn f od p1 so;lia
    .rcases ugX (w-r) (-1) with p2|p2
     .rcases vc with nv0|⟨hv,va,vr,vl⟩
      .clear*-aw d bi cn eu gz ii nv0 od p1 p2 so;lia
      .clear*-aw d bi cn eu gz hv ii od p1 so vr;lia
     .rcases ugX (k) (0) with p3|p3
      .rcases ugX (i) (0) with p4|p4
       .clear*-aw d bi cn gz od p1 p3 p4 o so vn;lia
       .clear*-aw d bi cn eu gz od p1 p4 o so vn;lia
      .rcases vc with nv0|⟨hv,va,vr,vl⟩
       .rcases uh2 m (by decide) (0) with p5|p5
        .rcases ugX (u-z/8) (0) with p6|p6
         .clear*-aw d bi cn eu gz ii nv0 od p3 p5 p6;lia
         .clear*-d bi cn eu gz hw ii f nv0 od p5 p6;lia
        .clear*-aw d bi cn eu gz ii p3 p5 so vn;lia
       .clear*-aw d bi cn eu gz hv ii od p1 so vr;lia
  have l:16<=g:=by clear*-gp gd;omega
  have y:0<g:=by omega
  have od:8*u=k-r+w:=by clear*-ord zz;omega
  have ua:0<=u%2:=by omega
  have ub:u%2<=1:=by omega
  have ud:2∣u-u%2:=by omega
  have vc:v=0\/v=1/\a=1/\e=1:=q.imp_right fun hv=>⟨hv,av hv,ve0 hv⟩
  simp only[if_pos y];rcases cs with hw|⟨we,wu,wp,hg⟩
  .have t (gr0:g<=r) (bg:5*g<=4*r\/2*g<=w+r):4415204*v-9178672*i+(4589904)*b<=2397478*k+1215826*r-1715826*w-2613304*e+386696*(a-a%2)+517087*c+2886696*e-465826*g+3726608*D:=by
    clear*-d bi cn en l gr0 hw ii f so vn;lia
   rcases pp with ⟨gr0,_,bg,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨wr,wl,ww,va0⟩
   .exact t gr0 bg
   .have vc:v=0\/v=1/\a=1/\e=1/\2<=r:=q.imp_right fun hv=>⟨hv,av hv,ve0 hv,vr0 hv⟩
    have d2:8<=r\/2<=D:=by clear*-alt kr ii iv vn kn an l nd;omega
    have nr:0<=D:=by clear*-hn nd;omega
    have ke:e<=k+i:=by clear*-kr so o bn vn eu;omega
    have ta:2*g+a<=w+r+8*(D+1)\/2*g<=r+i+16*(D+1):=by clear*-alt nd;omega
    have gt:2*g<=2*r+i+16*D+16:=by clear*-ta hw nr rn an;omega
    obtain dr|dd:=d2
    .rcases ta with ta1|ta2
     .clear*-an d bi cn dr en l ii kr so ta1 vn;lia
     .clear*-d bi cn dr en ii kr so ta2 vn;lia
    .clear*-d bi cn dd en ii kr p rn so vn;lia
   .exact t (by clear*-hw wr an ii iv vn;omega) (.inr (by omega))
  rcases hg with g16|⟨ge,gr⟩
  .rcases ugX (u) (2) with p0|p0
   .rcases uh2 ud (by decide) (0) with p1|p1
    .clear*-an d bi cn en l ii f od p1 so ub vn we;lia
    .rcases uh2 m (by decide) (6) with p2|p2
     .rcases ugX (w-r) (6) with p3|p3
      .rcases vc with nv0|⟨hv,va,ve⟩
       .clear*-d bi cn eu g16 ii lo nv0 od p1 p2 p3 ua;lia
       .clear*-bn eu l hv iv od p0 p2 so va we;lia
      .rcases ugX (r) (12) with p4|p4
       .clear*-an bn l iv od p0 p4 so vn we;lia
       .clear*-d bi cn g16 lo od p0 p1 p2 p3 p4 so vn;lia
     .rcases uh2 s (by decide) (0) with p3|p3
      .clear*-j bi cn en g16 ii lo od p0 p1 p2 p3 so we;lia
      .clear*-bi cn en g16 ii lo od p0 p1 p2 p3 so vn;lia
   .rcases vc with nv0|⟨hv,va,ve⟩
    .rcases uh2 m (by decide) (5) with p2|p2
     .rcases ugX (w-r) (10) with p3|p3
      .clear*-d bi cn eu g16 ii f nv0 od p0 p2 p3;lia
      .rcases ugX (r) (10) with p4|p4
       .clear*-an l iv p4 vn we wu;lia
       .rcases ugX (i) (0) with p5|p5
        .clear*-g16 p2 p3 p4 p5 wp;lia
        .rcases ugX (w-r) (11) with p6|p6
         .clear*-j bi cn g16 f nv0 od p0 p2 p4 p5 p6 we;lia
         .clear*-g16 iv p2 p4 p6 vn wp;lia
     .rcases ugX (w-r) (10) with p3|p3
      .rcases uh2 s (by decide) (0) with p4|p4
       .clear*-j bi cn en g16 ii f nv0 od p0 p2 p4 we;lia
       .rcases ugX (r) (12) with p5|p5
        .clear*-bi cn en g16 ii f nv0 od p0 p3 p4 p5;lia
        .rcases uh2 m (by decide) (6) with p6|p6
         .clear*-j bi cn g16 ii f nv0 od p0 p3 p5 p6 we;lia
         .clear*-j bi cn en g16 ii f nv0 od p0 p3 p6 we;lia
      .rcases ugX (i) (0) with p4|p4
       .clear*-en g16 p2 p3 p4 wp;lia
       .rcases uh2 s (by decide) (1) with p5|p5
        .clear*-j bi cn en g16 f nv0 od p0 p2 p4 p5 we;lia
        .rcases ugX (w-r) (11) with p6|p6
         .clear*-j bi cn en g16 f nv0 od p0 p4 p5 p6 we;lia
         .clear*-en g16 iv p2 p6 vn wp;lia
    .clear*-d bi cn g16 hv ii f od p0 va ve we wu;lia
  .rcases uh2 x (by decide) (0) with p0|p0
   .clear*-ge p p0;lia
   .rcases uh2 ud (by decide) (3) with p1|p1
    .rcases uh2 gd (by decide) (2) with p2|p2
     .clear*-an d bi en ii f p0 p2 so vn we wu;lia
     .clear*-an d bi en ii f od p0 p1 p2 so ub vn we;lia
    .rcases uh2 gd (by decide) (3) with p2|p2
     .rcases ugX (w-r) (32) with p3|p3
      .clear*-d bi en ii lo od p0 p1 p2 p3 so vn wu;lia
      .clear*-j bi en lo od p0 p1 p2 p3 so vn we wp wu;lia
     .rcases uh2 x (by decide) (1) with p3|p3
      .clear*-p p2 p3;lia
      .clear*-an d bi en ii f p p3 so vn we wu;lia
end ProximityPrize.SubmissionBinaryLower.ucl
end ProofsEvenMid72
section ProofsEvenHigh72
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucl
variable {i b v k r e w a g c D:ℤ}
lemma uCBE (h:uADD true i b v k r e w a g c D):
  1526070290*v-3205167044*i+(1602654522)*b<=882150250*k+374611750*r-471285750*w-1063414000*e+48337000*(a-a%2)+90631875*c-229600750*g+1836806000*D:=by
  obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h;have p:e<=r:=by clear*-rn er eu;omega
  have l:2∣r-e:=Int.dvd_of_emod_eq_zero er;have m:g<=c+16:=by clear*-hc;omega
  have s:32∣c:=by clear*-gd hc;omega
  have o:a-1<=a-a%2:=by omega
  have d:0<=a-a%2:=by clear*-an;omega
  have y:2∣a-a%2:=by omega
  have q:v=0\/v=1:=by clear*-ii iv vn;omega
  simp only[if_true] at fr;obtain ⟨z,u,n,_,_,zn,_,zd,ord,lo,parts⟩:=fr;norm_num at parts zd ord;have f:-1<=D:=by clear*-lo;omega
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
  .have od:8*(u-z/8)=k-r+w:=by clear*-ord zd;omega
   have vc:v=0\/v=1/\a=1/\2<=r/\w<=0:=
    q.imp_right fun hv=>⟨hv,av hv,(three hv).1,(three hv).2.1⟩
   have aa:0<=w\/w<= -1/\-w<=k:=by
    obtain hw0|hl:=le_or_gt 0 w
    .exact .inl hw0
    .exact .inr ⟨by omega,neg hl⟩
   rcases away with aw|aw
   .rcases vc with nv0|⟨hv,va,vr,vl⟩
    .rcases ugX (k) (0) with p2|p2
     .rcases ugX (u-z/8) (-1) with p3|p3
      .clear*-d bi cn eu gz ii kn f nv0 od p3 so;lia
      .rcases ugX (i) (0) with p4|p4
       .clear*-aw d bi cn gz od p2 p3 p4 p so vn;lia
       .rcases ugX (u-z/8) (0) with p5|p5
        .rcases ugX (w-r) (0) with p6|p6
         .clear*-aw d bi cn eu gz nv0 od p3 p4 p6 so;lia
         .clear*-aw d bi cn gz iv od p5 p6 p so vn;lia
        .clear*-bn iv od p2 p5 rn so vn;lia
     .rcases uh2 l (by decide) (0) with p3|p3
      .rcases ugX (u-z/8) (0) with p4|p4
       .clear*-aw d bi cn eu gz ii nv0 od p2 p3 p4;lia
       .clear*-d bi cn eu gz hw ii f nv0 od p3 p4;lia
      .rcases ugX (u-z/8) (0) with p4|p4
       .clear*-aw d bi cn eu gz ii od p3 p4 so vn;lia
       .clear*-d bi cn eu gz hw ii f nv0 od p4 so;lia
    .rcases uh2 l (by decide) (0) with p2|p2
     .clear*-eu p2 vr;lia
     .clear*-aw d bi cn eu gz hv ii p2 so vl;lia
   .rcases vc with nv0|⟨hv,va,vr,vl⟩
    .rcases ugX (u-z/8) (-1) with p2|p2
     .clear*-d bi cn eu gz ii kn f nv0 od p2 so;lia
     .rcases ugX (w-r) (-1) with p3|p3
      .clear*-aw d bi cn eu gz ii nv0 od p2 p3 so;lia
      .rcases ugX (k) (0) with p4|p4
       .rcases ugX (i) (0) with p5|p5
        .clear*-aw d bi cn gz od p2 p4 p5 p so vn;lia
        .rcases ugX (w-r) (0) with p6|p6
         .clear*-aw d bi cn eu gz nv0 od p2 p5 p6 so;lia
         .clear*-aw d bi cn eu gz p5 p6 p so vn;lia
       .rcases uh2 l (by decide) (0) with p5|p5
        .rcases ugX (u-z/8) (0) with p6|p6
         .clear*-aw d bi cn eu gz ii nv0 od p4 p5 p6;lia
         .clear*-d bi cn eu gz hw ii f nv0 od p5 p6;lia
        .clear*-aw d bi cn eu gz ii nv0 p4 p5 so;lia
    .rcases aa with wn|⟨wl,ww⟩
     .rcases uh2 l (by decide) (0) with p3|p3
      .clear*-eu p3 vr;lia
      .clear*-aw d bi cn eu gz hv ii p3 so wn;lia
     .rcases uh2 l (by decide) (0) with p3|p3
      .clear*-eu p3 vr;lia
      .rcases ugX (u-z/8) (-1) with p4|p4
       .clear*-d bi cn eu gz hv ii f od p4 so ww;lia
       .clear*-d bi cn gz hv ii f od p3 p4 vr wl;lia
  have j:16<=g:=by clear*-gp gd;omega
  have ab:0<g:=by omega
  have od:8*u=k-r+w:=by clear*-ord zz;omega
  have ua:0<=u%2:=by omega
  have ub:u%2<=1:=by omega
  have ud:2∣u-u%2:=by omega
  have vc:v=0\/v=1/\a=1/\e=1:=q.imp_right fun hv=>⟨hv,av hv,ve0 hv⟩
  rcases cs with hw|⟨we,wu,wp,hg⟩
  .have t (gr0:g<=r) (bg:5*g<=4*r\/2*g<=w+r):1526070290*v-3205167044*i+(1602654522)*b<=882150250*k+374611750*r-471285750*w-1063414000*e+48337000*(a-a%2)+90631875*c-229600750*g+1836806000*D:=by
    rcases uh2 l (by decide) (7) with p0|p0
    .clear*-eu j gr0 p0;lia
    .rcases ugX (k) (8) with p1|p1
     .rcases bg with bg1|bg2
      .clear*-d bg1 bi cn eu j ii f p1 so vn;lia
      .rcases ugX (u) (0) with p3|p3
       .clear*-d bg2 bi cn eu j ii f od p3 so vn;lia
       .rcases ugX (i) (0) with p4|p4
        .clear*-d bi gr0 f m od p0 p1 p3 p4 so vn;lia
        .rcases ugX (u) (1) with p5|p5
         .rcases ugX (w-r) (0) with p6|p6
          .clear*-d bi eu gr0 iv f m od p3 p4 p6 so;lia
          .clear*-d cn eu j gr0 iv f od p5 p6 so vn;lia
         .clear*-hw iv od p1 p5 vn;lia
     .rcases vc with nv0|⟨hv,va,ve⟩
      .rcases uh2 l (by decide) (8) with p3|p3
       .rcases ugX (u) (1) with p4|p4
        .clear*-d bi eu gr0 ii f m nv0 od p1 p3 p4;lia
        .clear*-d bi eu gr0 hw ii f m nv0 od p3 p4;lia
       .rcases ugX (u) (1) with p4|p4
        .rcases bg with bg1|bg2
         .clear*-d bg1 bi eu ii f m od p3 p4 so vn;lia
         .rcases uh2 gd (by decide) (1) with p6|p6
          .clear*-d bi cn eu ii f od p3 p4 p6 so vn;lia
          .clear*-d bi eu gr0 hw ii f m p6 so vn;lia
        .clear*-d bi eu gr0 hw ii f m nv0 od p4 so;lia
      .rcases ugX (u) (1) with p3|p3
       .rcases bg with bg1|bg2
        .clear*-d bg1 bi cn eu j hv hw ii f so;lia
        .rcases ugX (w-r) (-2) with p5|p5
         .rcases ugX (k) (9) with p6|p6
          .rcases ugX (u) (0) with p7|p7
           .clear*-d bi eu gr0 hv ii f m od p1 p7 so;lia
           .clear*-bn hv iv od p0 p6 p7 so ve;lia
          .rcases uh2 l (by decide) (8) with p7|p7
           .clear*-d bg2 bi eu hv ii f m od p3 p6 p7;lia
           .clear*-d bg2 bi eu hv ii f m od p3 p7 so;lia
         .clear*-bn hv iv od p0 p3 p5 so ve;lia
       .clear*-d bi eu gr0 hv hw ii f m od p3 so;lia
   rcases pp with ⟨gr0,_,bg,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨wr,wl,ww,va0⟩
   .exact t gr0 bg
   .have vc:v=0\/v=1/\a=1/\e=1/\2<=r:=q.imp_right fun hv=>⟨hv,av hv,ve0 hv,vr0 hv⟩
    have x:8<=r\/2<=D:=by clear*-alt kr ii iv vn kn an j nd;omega
    have nr:0<=D:=by clear*-hn nd;omega
    have ke:e<=k+i:=by clear*-kr so p bn vn eu;omega
    have ta:2*g+a<=w+r+8*(D+1)\/2*g<=r+i+16*(D+1):=by clear*-alt nd;omega
    have gt:2*g<=2*r+i+16*D+16:=by clear*-ta hw nr rn an;omega
    rcases vc with nv0|⟨hv,va,ve,vr⟩
    .obtain dr|dd:=x
     .rcases ta with ta1|ta2
      .clear*-an d bi cn eu j ii kr nr so ta1 vn;lia
      .rcases uh2 l (by decide) (3) with p3|p3
       .clear*-dr eu p3;lia
       .rcases ugX (D) (0) with p4|p4
        .clear*-d bi cn eu j ii kr p4 so ta2 vn;lia
        .rcases uh2 gd (by decide) (1) with p5|p5
         .clear*-d bi cn eu ii kr p3 p4 p5 so vn;lia
         .clear*-d bi eu ii kr m p3 p5 so ta2 vn;lia
     .rcases ta with ta1|ta2
      .clear*-an d bi cn dd eu j ii kr so ta1 vn;lia
      .rcases uh2 gd (by decide) (1) with p3|p3
       .clear*-d bi cn dd ii ke kr nv0 p3 so;lia
       .rcases uh2 s (by decide) (0) with p4|p4
        .clear*-m p3 p4;lia
        .clear*-d bi eu gt ii kr p4 rn so vn;lia
    .obtain dr|dd:=x
     .rcases ta with ta1|ta2
      .clear*-d bi cn eu j hv ii kr nr so ta1 va;lia
      .rcases uh2 l (by decide) (3) with p3|p3
       .clear*-dr eu p3;lia
       .rcases ugX (D) (0) with p4|p4
        .clear*-d bi cn eu j hv ii kr p4 so ta2;lia
        .rcases uh2 gd (by decide) (1) with p5|p5
         .clear*-d bi cn eu hv ii kr p3 p4 p5 so;lia
         .clear*-d bi eu hv ii kr m p3 p5 so ta2;lia
     .rcases ta with ta1|ta2
      .clear*-d bi cn dd eu j hv ii kr so ta1 va;lia
      .rcases uh2 gd (by decide) (1) with p3|p3
       .rcases uh2 l (by decide) (0) with p4|p4
        .clear*-eu p4 vr;lia
        .clear*-d bi cn dd eu hv ii kr p3 p4 so;lia
       .rcases uh2 s (by decide) (0) with p4|p4
        .clear*-m p3 p4;lia
        .clear*-d bi eu gt hv ii kr p4 so vr;lia
   .exact t (by clear*-hw wr an ii iv vn;omega) (.inr (by omega))
  rcases hg with g16|⟨ge,gr⟩
  .rcases ugX (u) (2) with p0|p0
   .rcases uh2 ud (by decide) (0) with p1|p1
    .rcases uh2 l (by decide) (7) with p2|p2
     .clear*-an bn eu j iv od p1 p2 so ub vn we;lia
     .rcases ugX (u) (0) with p3|p3
      .clear*-an d bi cn eu j ii f od p3 so vn we;lia
      .rcases uh2 y (by decide) (0) with p4|p4
       .rcases vc with nv0|⟨hv,va,ve⟩
        .rcases ugX (r) (16) with p6|p6
         .clear*-d bi cn g16 ii f od p1 p2 p6 so ub vn;lia
         .clear*-o bi cn eu g16 ii f nv0 od p3 p4 p6 we;lia
        .rcases ugX (r) (17) with p6|p6
         .clear*-bn j hv iv od p1 p6 so ub va we;lia
         .clear*-d bi cn eu g16 hv ii f od p3 p6 va we;lia
       .rcases ugX (w-r) (-1) with p5|p5
        .rcases vc with nv0|⟨hv,va,ve⟩
         .clear*-o bi cn eu g16 ii f nv0 od p3 p5 we;lia
         .rcases ugX (r) (17) with p7|p7
          .clear*-bn j hv iv od p1 p7 so ub va we;lia
          .clear*-bi cn eu g16 hv ii f p4 p7 so va we;lia
        .rcases ugX (i) (0) with p6|p6
         .clear*-bi cn g16 f od p1 p2 p4 p5 p6 so ub vn;lia
         .clear*-an o bi cn eu g16 f p2 p6 so vn we;lia
    .rcases ugX (w-r) (6) with p2|p2
     .rcases vc with nv0|⟨hv,va,ve⟩
      .rcases ugX (r) (13) with p4|p4
       .clear*-d bi cn eu g16 ii lo nv0 od p1 p2 p4 ua;lia
       .rcases uh2 l (by decide) (6) with p5|p5
        .clear*-eu p4 p5;lia
        .clear*-o bi cn eu g16 ii lo od p0 p1 p5 so vn we;lia
      .clear*-d bi cn eu j hv ii lo od p0 p1 so va we;lia
     .rcases ugX (r) (12) with p3|p3
      .clear*-an bn j iv od p0 p3 so vn we;lia
      .clear*-d bi cn eu g16 lo od p0 p1 p2 p3 so vn;lia
   .rcases vc with nv0|⟨hv,va,ve⟩
    .rcases ugX (w-r) (10) with p2|p2
     .rcases ugX (r) (11) with p3|p3
      .clear*-d bi cn eu g16 ii f nv0 od p0 p2 p3;lia
      .rcases uh2 l (by decide) (5) with p4|p4
       .clear*-eu p3 p4;lia
       .rcases uh2 y (by decide) (1) with p5|p5
        .clear*-o bi cn g16 ii f nv0 od p0 p2 p4 p5 we;lia
        .rcases ugX (r) (13) with p6|p6
         .clear*-bi cn eu g16 ii f nv0 od p0 p2 p5 p6;lia
         .rcases uh2 l (by decide) (6) with p7|p7
          .clear*-eu p6 p7;lia
          .clear*-o bi cn eu g16 ii f nv0 od p0 p7 we wp;lia
     .rcases ugX (r) (10) with p3|p3
      .clear*-an j iv p3 vn we wu;lia
      .rcases ugX (i) (0) with p4|p4
       .rcases uh2 l (by decide) (5) with p5|p5
        .clear*-g16 p2 p3 p4 p5 wp;lia
        .clear*-en g16 p2 p4 p5 wp;lia
       .rcases ugX (w-r) (11) with p5|p5
        .clear*-o bi cn eu g16 f nv0 od p0 p4 p5 we;lia
        .clear*-o bi cn g16 iv f nv0 od p0 p3 p5 we wp;lia
    .clear*-d bi cn eu g16 hv ii f od p0 va we wu;lia
  .rcases uh2 s (by decide) (0) with p0|p0
   .clear*-ge m p0;lia
   .rcases uh2 ud (by decide) (3) with p1|p1
    .rcases uh2 gd (by decide) (2) with p2|p2
     .rcases ugX (u) (5) with p3|p3
      .rcases uh2 l (by decide) (10) with p4|p4
       .clear*-an bn eu ge iv od p3 p4 so vn we;lia
       .clear*-d bi eu ii f od p0 p2 p3 p4 so vn;lia
      .clear*-d bi eu ii f od p0 p2 p3 so vn wu;lia
     .clear*-an d bi eu ii f od p0 p1 p2 so ub vn we;lia
    .rcases uh2 gd (by decide) (3) with p2|p2
     .clear*-o bi eu ii lo od p0 p1 p2 so vn we wu;lia
     .clear*-an d bi eu ii f m p2 so vn we wu;lia
end ProximityPrize.SubmissionBinaryLower.ucl
end ProofsEvenHigh72
