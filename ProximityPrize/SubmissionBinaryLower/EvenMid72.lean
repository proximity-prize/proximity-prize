import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.PayD53
set_option linter.all false

set_option Elab.async false

local notation "oQ" => (by decide)
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucl
def bNg(active:Bool)(i b v k r e w a g c D:ℤ):Prop:=
 ugh.fJ8 16 i b v k r e w a g c /\
 0<=g/\c=g-16*((g/16)%2) /\
 (if active then ∃ z u n:ℤ,T60.aBV false 4 3 i b v k r e w g a z u n D else 16∣k-r+w)
lemma uh2{d t:ℤ}(a:d∣t)(b:0<d)(n:ℤ):t<=d*n\/d*(n+1)<=t:=by
 obtain⟨w,rfl⟩:=a
 obtain h|h:=le_or_gt w n
 ·exact .inl (mul_le_mul_of_nonneg_left h b.le)
 exact .inr (mul_le_mul_of_nonneg_left (by omega) b.le)
lemma IR(x n:ℤ):x<=n\/n+1<=x:=by omega
variable {i b v k r e w a g c D:ℤ}
lemma lM6(h:bNg false i b v k r e w a g c D):
  84205*v-202568*i+(113359)*b<=16375*k+54000*r-44250*w-25000*e+18125*c:=by
  obtain⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
  have s:e<=r:=by clear*-rn er eu;omega
  have u:2∣r-e:=Int.dvd_of_emod_eq_zero er
  have B:g<=c+16:=by clear*-hc;omega
  have N:32∣c:=by clear*-gd hc;omega
  have L:a-1<=a-a%2:=by omega
  have M:0<=a-a%2:=by clear*-an;omega
  have O:2∣a-a%2:=by omega
  have H:v=0\/v=1:=by clear*-ii iv vn;omega
  have q:16∣k-r+w:=fr
  have G:v=0\/v=1/\a=1:=H.imp_right fun p=>⟨p,av p⟩
  rcases cs with I|⟨t,y,x,K⟩
  ·rcases G with j|⟨p,z⟩
   ·rcases IR (k) (0) with f|f
    ·clear*-bi cn ii f s rn so vn;lia
    ·clear*-bi cn eu I ii j f s;lia
   ·rcases uh2 q oQ (0) with f|f
    ·rcases IR (w-r) (-2) with l|l
     ·clear*-bi cn p ii f l s so;lia
     ·clear*-bn p iv f l rn so;lia
    ·clear*-bi cn eu p I ii f s;lia
  rcases K with d|⟨J,A⟩
  ·rcases uh2 q oQ (1) with o|o
   ·rcases IR (w-r) (6) with f|f
    ·rcases G with j|⟨p,z⟩
     ·rcases IR (k) (9) with m|m
      ·clear*-an bi cn eu d f m so vn t;lia
      ·clear*-an bi cn eu d ii j o m t;lia
     ·clear*-bi cn eu d p ii o so z t;lia
    ·clear*-an bi cn eu d o f so vn t;lia
   ·rcases G with j|⟨p,z⟩
    ·rcases IR (w-r) (10) with l|l
     ·clear*-an bi cn eu d ii j o l t;lia
     ·rcases uh2 u oQ (5) with m|m
      ·rcases IR (r) (10) with n|n
       ·clear*-an d iv n vn t y;lia
       ·rcases IR (i) (0) with C|C
        ·clear*-d l m n C x;lia
        ·rcases IR (w-r) (11) with E|E
         ·clear*-bi cn eu j o n C E;lia
         ·clear*-d iv m n E vn x;lia
      ·rcases IR (i) (0) with n|n
       ·clear*-en d l m n x;lia
       ·clear*-bi cn en d j o m n x;lia
    ·clear*-bi cn eu d p ii o z t y;lia
  ·rcases uh2 q oQ (2) with o|o
   ·clear*-an bi eu J A ii o so vn t;lia
   ·rcases uh2 u oQ (11) with f|f
    ·clear*-bi eu A ii o f vn x y;lia
    ·rcases uh2 gd oQ (2) with l|l
     ·clear*-bi eu A ii f l so x y;lia
     ·rcases uh2 u oQ (15) with m|m
      ·clear*-an bi eu B l m so vn t y;lia
      ·rcases uh2 q oQ (4) with n|n
       ·clear*-bi ii B l m n so vn y;lia
       ·clear*-bi eu ii B n so vn x y;lia
end ProximityPrize.SubmissionBinaryLower.ucl
end
section ProofsEvenMid72
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucl
variable {i b v k r e w a g c D:ℤ}
lemma hJI(h:bNg true i b v k r e w a g c D):
  4415204*v-9178672*i+(4589904)*b<=2397478*k+1215826*r-1715826*w-2613304*e+386696*(a-a%2)+517087*c+2886696*(if 0<g then e else 0)-465826*g+3726608*D:=by
  obtain⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
  have J:e<=r:=by clear*-rn er eu;omega
  have I:2∣r-e:=Int.dvd_of_emod_eq_zero er
  have ng:g<=c+16:=by clear*-hc;omega
  have cd:32∣c:=by clear*-gd hc;omega
  have L:a-1<=a-a%2:=by omega
  have q:0<=a-a%2:=by clear*-an;omega
  have hd:2∣a-a%2:=by omega
  have P:v=0\/v=1:=by clear*-ii iv vn;omega
  simp only[if_true] at fr
  obtain⟨z,u,n,_,_,zn,_,zd,ord,lo,parts⟩:=fr
  norm_num at parts zd ord
  have f:-1<=D:=by clear*-lo;omega
  rcases parts with ⟨A,N,wb,K,T⟩|⟨gp,zz,V,pp⟩
  ·have l:8*(u-z/8)=k-r+w:=by clear*-ord zd;omega
   have O:v=0\/v=1/\a=1/\2<=r/\w<=0:=
    P.imp_right fun s=>⟨s,av s,(K s).1,(K s).2.1⟩
   have wh:0<=w\/w<=-1/\-w<=k:=by
    obtain wa|hl:=le_or_gt 0 w
    ·exact .inl wa
    ·exact .inr ⟨by omega,wb hl⟩
   simp only[if_neg (show ¬0<g by omega)]
   rcases T with H|H
   ·rcases O with d|⟨s,Q,W,vl⟩
    ·rcases IR (k) (0) with p|p
     ·rcases IR (u-z/8) (-1) with j|j
      ·clear*-q bi cn eu A ii kn f d l j so;lia
      ·rcases IR (i) (0) with o|o
       ·clear*-H q bi cn A l p j o J so vn;lia
       ·rcases IR (u-z/8) (0) with x|x
        ·clear*-H q bi cn eu A l o x J so vn;lia
        ·clear*-bn iv l p x rn so vn;lia
     ·rcases uh2 I oQ (0) with j|j
      ·rcases IR (u-z/8) (0) with o|o
       ·clear*-H q bi cn eu A ii d l p j o;lia
       ·clear*-q bi cn eu A N ii f d l j o;lia
      ·rcases IR (u-z/8) (0) with o|o
       ·clear*-H q bi cn eu A ii l j o so vn;lia
       ·clear*-q bi cn eu A N ii f d l o so;lia
    ·clear*-H q bi cn eu A s ii so vl W;lia
   ·rcases IR (u-z/8) (-1) with y|y
    ·clear*-q bi cn eu A ii iv kn f l y so;lia
    ·rcases IR (w-r) (-1) with p|p
     ·rcases O with d|⟨s,Q,W,vl⟩
      ·clear*-H q bi cn eu A ii d l y p so;lia
      ·clear*-H q bi cn eu A s ii l y so W;lia
     ·rcases IR (k) (0) with j|j
      ·rcases IR (i) (0) with o|o
       ·clear*-H q bi cn A l y j o J so vn;lia
       ·clear*-H q bi cn eu A l y o J so vn;lia
      ·rcases O with d|⟨s,Q,W,vl⟩
       ·rcases uh2 I oQ (0) with x|x
        ·rcases IR (u-z/8) (0) with E|E
         ·clear*-H q bi cn eu A ii d l j x E;lia
         ·clear*-q bi cn eu A N ii f d l x E;lia
        ·clear*-H q bi cn eu A ii j x so vn;lia
       ·clear*-H q bi cn eu A s ii l y so W;lia
  have C:16<=g:=by clear*-gp gd;omega
  have wc:0<g:=by omega
  have l:8*u=k-r+w:=by clear*-ord zz;omega
  have ua:0<=u%2:=by omega
  have ub:u%2<=1:=by omega
  have ud:2∣u-u%2:=by omega
  have O:v=0\/v=1/\a=1/\e=1:=P.imp_right fun s=>⟨s,av s,V s⟩
  simp only[if_pos wc]
  rcases cs with N|⟨B,R,F,hg⟩
  ·have G (M:g<=r)(bg:5*g<=4*r\/2*g<=w+r):4415204*v-9178672*i+(4589904)*b<=2397478*k+1215826*r-1715826*w-2613304*e+386696*(a-a%2)+517087*c+2886696*e-465826*g+3726608*D:=by
    clear*-q bi cn en C M N ii f so vn;lia
   rcases pp with ⟨M,_,bg,_,_⟩|⟨U,nd,wg,hu,hn,S⟩|⟨wr,wl,ww,wi⟩
   ·exact G M bg
   ·have O:v=0\/v=1/\a=1/\e=1/\2<=r:=P.imp_right fun s=>⟨s,av s,V s,wg s⟩
    have d2:8<=r\/2<=D:=by clear*-S U ii iv vn kn an C nd;omega
    have nr:0<=D:=by clear*-hn nd;omega
    have ke:e<=k+i:=by clear*-U so J bn vn eu;omega
    have ta:2*g+a<=w+r+8*(D+1)\/2*g<=r+i+16*(D+1):=by clear*-S nd;omega
    have gt:2*g<=2*r+i+16*D+16:=by clear*-ta N nr rn an;omega
    obtain dr|dd:=d2
    ·rcases ta with wd|wf
     ·clear*-an q bi cn dr en C ii U so wd vn;lia
     ·clear*-q bi cn dr en ii U so wf vn;lia
    ·clear*-q bi cn dd en ii U ng rn so vn;lia
   ·exact G (by clear*-N wr an ii iv vn;omega) (.inr (by omega))
  rcases hg with m|⟨ge,gr⟩
  ·rcases IR (u) (2) with t|t
   ·rcases uh2 ud oQ (0) with y|y
    ·clear*-an q bi cn en C ii f l y so ub vn B;lia
    ·rcases uh2 I oQ (6) with p|p
     ·rcases IR (w-r) (6) with j|j
      ·rcases O with d|⟨s,Q,ve⟩
       ·clear*-q bi cn eu m ii lo d l y p j ua;lia
       ·clear*-bn eu C s iv l t p so Q B;lia
      ·rcases IR (r) (12) with o|o
       ·clear*-an bn C iv l t o so vn B;lia
       ·clear*-q bi cn m lo l t y p j o so vn;lia
     ·rcases uh2 hd oQ (0) with j|j
      ·clear*-L bi cn en m ii lo l t y p j so B;lia
      ·clear*-bi cn en m ii lo l t y p j so vn;lia
   ·rcases O with d|⟨s,Q,ve⟩
    ·rcases uh2 I oQ (5) with p|p
     ·rcases IR (w-r) (10) with j|j
      ·clear*-q bi cn eu m ii f d l t p j;lia
      ·rcases IR (r) (10) with o|o
       ·clear*-an C iv o vn B R;lia
       ·rcases IR (i) (0) with x|x
        ·clear*-m p j o x F;lia
        ·rcases IR (w-r) (11) with E|E
         ·clear*-L bi cn m f d l t p o x E B;lia
         ·clear*-m iv p o E vn F;lia
     ·rcases IR (w-r) (10) with j|j
      ·rcases uh2 hd oQ (0) with o|o
       ·clear*-L bi cn en m ii f d l t p o B;lia
       ·rcases IR (r) (12) with x|x
        ·clear*-bi cn en m ii f d l t j o x;lia
        ·rcases uh2 I oQ (6) with E|E
         ·clear*-L bi cn m ii f d l t j x E B;lia
         ·clear*-L bi cn en m ii f d l t j E B;lia
      ·rcases IR (i) (0) with o|o
       ·clear*-en m p j o F;lia
       ·rcases uh2 hd oQ (1) with x|x
        ·clear*-L bi cn en m f d l t p o x B;lia
        ·rcases IR (w-r) (11) with E|E
         ·clear*-L bi cn en m f d l t o x E B;lia
         ·clear*-en m iv p E vn F;lia
    ·clear*-q bi cn m s ii f l t Q ve B R;lia
  ·rcases uh2 cd oQ (0) with t|t
   ·clear*-ge ng t;lia
   ·rcases uh2 ud oQ (3) with y|y
    ·rcases uh2 gd oQ (2) with p|p
     ·clear*-an q bi en ii f t p so vn B R;lia
     ·clear*-an q bi en ii f l t y p so ub vn B;lia
    ·rcases uh2 gd oQ (3) with p|p
     ·rcases IR (w-r) (32) with j|j
      ·clear*-q bi en ii lo l t y p j so vn R;lia
      ·clear*-L bi en lo l t y p j so vn B F R;lia
     ·rcases uh2 cd oQ (1) with j|j
      ·clear*-ng p j;lia
      ·clear*-an q bi en ii f ng j so vn B R;lia
end ProximityPrize.SubmissionBinaryLower.ucl
end ProofsEvenMid72
section ProofsEvenHigh72
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucl
variable {i b v k r e w a g c D:ℤ}
lemma lM1(h:bNg true i b v k r e w a g c D):
  1526070290*v-3205167044*i+(1602654522)*b<=882150250*k+374611750*r-471285750*w-1063414000*e+48337000*(a-a%2)+90631875*c-229600750*g+1836806000*D:=by
  obtain⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
  have T:e<=r:=by clear*-rn er eu;omega
  have A:2∣r-e:=Int.dvd_of_emod_eq_zero er
  have I:g<=c+16:=by clear*-hc;omega
  have cd:32∣c:=by clear*-gd hc;omega
  have W:a-1<=a-a%2:=by omega
  have m:0<=a-a%2:=by clear*-an;omega
  have hd:2∣a-a%2:=by omega
  have wa:v=0\/v=1:=by clear*-ii iv vn;omega
  simp only[if_true] at fr
  obtain⟨z,u,n,_,_,zn,_,zd,ord,lo,parts⟩:=fr
  norm_num at parts zd ord
  have d:-1<=D:=by clear*-lo;omega
  rcases parts with ⟨H,Q,wh,U,wc⟩|⟨gp,zz,wf,pp⟩
  ·have o:8*(u-z/8)=k-r+w:=by clear*-ord zd;omega
   have V:v=0\/v=1/\a=1/\2<=r/\w<=0:=
    wa.imp_right fun q=>⟨q,av q,(U q).1,(U q).2.1⟩
   have wd:0<=w\/w<=-1/\-w<=k:=by
    obtain wg|hl:=le_or_gt 0 w
    ·exact .inl wg
    ·exact .inr ⟨by omega,wh hl⟩
   rcases wc with O|O
   ·rcases V with l|⟨q,N,F,vl⟩
    ·rcases IR (k) (0) with s|s
     ·rcases IR (u-z/8) (-1) with f|f
      ·clear*-m bi cn eu H ii kn d l o f so;lia
      ·rcases IR (i) (0) with j|j
       ·clear*-O m bi cn H o s f j T so vn;lia
       ·rcases IR (u-z/8) (0) with p|p
        ·rcases IR (w-r) (0) with y|y
         ·clear*-O m bi cn eu H l o f j y so;lia
         ·clear*-O m bi cn H iv o p y T so vn;lia
        ·clear*-bn iv o s p rn so vn;lia
     ·rcases uh2 A oQ (0) with f|f
      ·rcases IR (u-z/8) (0) with j|j
       ·clear*-O m bi cn eu H ii l o s f j;lia
       ·clear*-m bi cn eu H Q ii d l o f j;lia
      ·rcases IR (u-z/8) (0) with j|j
       ·clear*-O m bi cn eu H ii o f j so vn;lia
       ·clear*-m bi cn eu H Q ii d l o j so;lia
    ·rcases uh2 A oQ (0) with s|s
     ·clear*-eu s F;lia
     ·clear*-O m bi cn eu H q ii s so vl;lia
   ·rcases V with l|⟨q,N,F,vl⟩
    ·rcases IR (u-z/8) (-1) with s|s
     ·clear*-m bi cn eu H ii kn d l o s so;lia
     ·rcases IR (w-r) (-1) with f|f
      ·clear*-O m bi cn eu H ii l o s f so;lia
      ·rcases IR (k) (0) with j|j
       ·rcases IR (i) (0) with p|p
        ·clear*-O m bi cn H o s j p T so vn;lia
        ·rcases IR (w-r) (0) with y|y
         ·clear*-O m bi cn eu H l o s p y so;lia
         ·clear*-O m bi cn eu H p y T so vn;lia
       ·rcases uh2 A oQ (0) with p|p
        ·rcases IR (u-z/8) (0) with y|y
         ·clear*-O m bi cn eu H ii l o j p y;lia
         ·clear*-m bi cn eu H Q ii d l o p y;lia
        ·clear*-O m bi cn eu H ii l j p so;lia
    ·rcases wd with wn|⟨wl,ww⟩
     ·rcases uh2 A oQ (0) with f|f
      ·clear*-eu f F;lia
      ·clear*-O m bi cn eu H q ii f so wn;lia
     ·rcases uh2 A oQ (0) with f|f
      ·clear*-eu f F;lia
      ·rcases IR (u-z/8) (-1) with j|j
       ·clear*-m bi cn eu H q ii d o j so ww;lia
       ·clear*-m bi cn H q ii d o f j F wl;lia
  have x:16<=g:=by clear*-gp gd;omega
  have wj:0<g:=by omega
  have o:8*u=k-r+w:=by clear*-ord zz;omega
  have ua:0<=u%2:=by omega
  have ub:u%2<=1:=by omega
  have ud:2∣u-u%2:=by omega
  have V:v=0\/v=1/\a=1/\e=1:=wa.imp_right fun q=>⟨q,av q,wf q⟩
  rcases cs with Q|⟨E,wu,wp,hg⟩
  ·have P (B:g<=r)(bg:5*g<=4*r\/2*g<=w+r):1526070290*v-3205167044*i+(1602654522)*b<=882150250*k+374611750*r-471285750*w-1063414000*e+48337000*(a-a%2)+90631875*c-229600750*g+1836806000*D:=by
    rcases uh2 A oQ (7) with C|C
    ·clear*-eu x B C;lia
    ·rcases IR (k) (8) with G|G
     ·rcases bg with R|S
      ·clear*-m R bi cn eu x ii d G so vn;lia
      ·rcases IR (u) (0) with f|f
       ·clear*-m S bi cn eu x ii d o f so vn;lia
       ·rcases IR (i) (0) with j|j
        ·clear*-m bi B d I o C G f j so vn;lia
        ·rcases IR (u) (1) with p|p
         ·rcases IR (w-r) (0) with y|y
          ·clear*-m bi eu B iv d I o f j y so;lia
          ·clear*-m cn eu x B iv d o p y so vn;lia
         ·clear*-Q iv o G p vn;lia
     ·rcases V with l|⟨q,N,ve⟩
      ·rcases uh2 A oQ (8) with f|f
       ·rcases IR (u) (1) with j|j
        ·clear*-m bi eu B ii d I l o G f j;lia
        ·clear*-m bi eu B Q ii d I l o f j;lia
       ·rcases IR (u) (1) with j|j
        ·rcases bg with R|S
         ·clear*-m R bi eu ii d I o f j so vn;lia
         ·rcases uh2 gd oQ (1) with y|y
          ·clear*-m bi cn eu ii d o f j y so vn;lia
          ·clear*-m bi eu B Q ii d I y so vn;lia
        ·clear*-m bi eu B Q ii d I l o j so;lia
      ·rcases IR (u) (1) with f|f
       ·rcases bg with R|S
        ·clear*-m R bi cn eu x q Q ii d so;lia
        ·rcases IR (w-r) (-2) with p|p
         ·rcases IR (k) (9) with y|y
          ·rcases IR (u) (0) with K|K
           ·clear*-m bi eu B q ii d I o G K so;lia
           ·clear*-bn q iv o C y K so ve;lia
          ·rcases uh2 A oQ (8) with K|K
           ·clear*-m S bi eu q ii d I o f y K;lia
           ·clear*-m S bi eu q ii d I o f K so;lia
         ·clear*-bn q iv o C f p so ve;lia
       ·clear*-m bi eu B q Q ii d I o f so;lia
   rcases pp with ⟨B,_,bg,_,_⟩|⟨J,nd,wi,hu,hn,wb⟩|⟨wr,wl,ww,wk⟩
   ·exact P B bg
   ·have V:v=0\/v=1/\a=1/\e=1/\2<=r:=wa.imp_right fun q=>⟨q,av q,wf q,wi q⟩
    have d2:8<=r\/2<=D:=by clear*-wb J ii iv vn kn an x nd;omega
    have nr:0<=D:=by clear*-hn nd;omega
    have ke:e<=k+i:=by clear*-J so T bn vn eu;omega
    have ta:2*g+a<=w+r+8*(D+1)\/2*g<=r+i+16*(D+1):=by clear*-wb nd;omega
    have gt:2*g<=2*r+i+16*D+16:=by clear*-ta Q nr rn an;omega
    rcases V with l|⟨q,N,ve,F⟩
    ·obtain dr|dd:=d2
     ·rcases ta with L|M
      ·clear*-an m bi cn eu x ii J nr so L vn;lia
      ·rcases uh2 A oQ (3) with f|f
       ·clear*-dr eu f;lia
       ·rcases IR (D) (0) with j|j
        ·clear*-m bi cn eu x ii J j so M vn;lia
        ·rcases uh2 gd oQ (1) with p|p
         ·clear*-m bi cn eu ii J f j p so vn;lia
         ·clear*-m bi eu ii J I f p so M vn;lia
     ·rcases ta with L|M
      ·clear*-an m bi cn dd eu x ii J so L vn;lia
      ·rcases uh2 gd oQ (1) with f|f
       ·clear*-m bi cn dd ii ke J l f so;lia
       ·rcases uh2 cd oQ (0) with j|j
        ·clear*-I f j;lia
        ·clear*-m bi eu gt ii J j rn so vn;lia
    ·obtain dr|dd:=d2
     ·rcases ta with L|M
      ·clear*-m bi cn eu x q ii J nr so L N;lia
      ·rcases uh2 A oQ (3) with f|f
       ·clear*-dr eu f;lia
       ·rcases IR (D) (0) with j|j
        ·clear*-m bi cn eu x q ii J j so M;lia
        ·rcases uh2 gd oQ (1) with p|p
         ·clear*-m bi cn eu q ii J f j p so;lia
         ·clear*-m bi eu q ii J I f p so M;lia
     ·rcases ta with L|M
      ·clear*-m bi cn dd eu x q ii J so L N;lia
      ·rcases uh2 gd oQ (1) with f|f
       ·rcases uh2 A oQ (0) with j|j
        ·clear*-eu j F;lia
        ·clear*-m bi cn dd eu q ii J f j so;lia
       ·rcases uh2 cd oQ (0) with j|j
        ·clear*-I f j;lia
        ·clear*-m bi eu gt q ii J j so F;lia
   ·exact P (by clear*-Q wr an ii iv vn;omega) (.inr (by omega))
  rcases hg with t|⟨ge,gr⟩
  ·rcases IR (u) (2) with C|C
   ·rcases uh2 ud oQ (0) with G|G
    ·rcases uh2 A oQ (7) with s|s
     ·clear*-an bn eu x iv o G s so ub vn E;lia
     ·rcases IR (u) (0) with f|f
      ·clear*-an m bi cn eu x ii d o f so vn E;lia
      ·rcases uh2 hd oQ (0) with j|j
       ·rcases V with l|⟨q,N,ve⟩
        ·rcases IR (r) (16) with y|y
         ·clear*-m bi cn t ii d o G s y so ub vn;lia
         ·clear*-W bi cn eu t ii d l o f j y E;lia
        ·rcases IR (r) (17) with y|y
         ·clear*-bn x q iv o G y so ub N E;lia
         ·clear*-m bi cn eu t q ii d o f y N E;lia
       ·rcases IR (w-r) (-1) with p|p
        ·rcases V with l|⟨q,N,ve⟩
         ·clear*-W bi cn eu t ii d l o f p E;lia
         ·rcases IR (r) (17) with K|K
          ·clear*-bn x q iv o G K so ub N E;lia
          ·clear*-bi cn eu t q ii d j K so N E;lia
        ·rcases IR (i) (0) with y|y
         ·clear*-bi cn t d o G s j p y so ub vn;lia
         ·clear*-an W bi cn eu t d s y so vn E;lia
    ·rcases IR (w-r) (6) with s|s
     ·rcases V with l|⟨q,N,ve⟩
      ·rcases IR (r) (13) with j|j
       ·clear*-m bi cn eu t ii lo l o G s j ua;lia
       ·rcases uh2 A oQ (6) with p|p
        ·clear*-eu j p;lia
        ·clear*-W bi cn eu t ii lo o C G p so vn E;lia
      ·clear*-m bi cn eu x q ii lo o C G so N E;lia
     ·rcases IR (r) (12) with f|f
      ·clear*-an bn x iv o C f so vn E;lia
      ·clear*-m bi cn eu t lo o C G s f so vn;lia
   ·rcases V with l|⟨q,N,ve⟩
    ·rcases IR (w-r) (10) with s|s
     ·rcases IR (r) (11) with f|f
      ·clear*-m bi cn eu t ii d l o C s f;lia
      ·rcases uh2 A oQ (5) with j|j
       ·clear*-eu f j;lia
       ·rcases uh2 hd oQ (1) with p|p
        ·clear*-W bi cn t ii d l o C s j p E;lia
        ·rcases IR (r) (13) with y|y
         ·clear*-bi cn eu t ii d l o C s p y;lia
         ·rcases uh2 A oQ (6) with K|K
          ·clear*-eu y K;lia
          ·clear*-W bi cn eu t ii d l o C K E wp;lia
     ·rcases IR (r) (10) with f|f
      ·clear*-an x iv f vn E wu;lia
      ·rcases IR (i) (0) with j|j
       ·rcases uh2 A oQ (5) with p|p
        ·clear*-t s f j p wp;lia
        ·clear*-en t s j p wp;lia
       ·rcases IR (w-r) (11) with p|p
        ·clear*-W bi cn eu t d l o C j p E;lia
        ·clear*-W bi cn t iv d l o C f p E wp;lia
    ·clear*-m bi cn eu t q ii d o C N E wu;lia
  ·rcases uh2 cd oQ (0) with C|C
   ·clear*-ge I C;lia
   ·rcases uh2 ud oQ (3) with G|G
    ·rcases uh2 gd oQ (2) with s|s
     ·rcases IR (u) (5) with f|f
      ·rcases uh2 A oQ (10) with j|j
       ·clear*-an bn eu ge iv o f j so vn E;lia
       ·clear*-m bi eu ii d o C s f j so vn;lia
      ·clear*-m bi eu ii d o C s f so vn wu;lia
     ·clear*-an m bi eu ii d o C G s so ub vn E;lia
    ·rcases uh2 gd oQ (3) with s|s
     ·clear*-W bi eu ii lo o C G s so vn E wu;lia
     ·clear*-an m bi eu ii d I s so vn E wu;lia
