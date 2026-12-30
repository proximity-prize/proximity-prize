import ProximityPrize.SubmissionBinaryLower.FlatNative70
import ProximityPrize.SubmissionBinaryLower.P6Bill74x28
import ProximityPrize.SubmissionBinaryLower.Layer74
import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.PayD53
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
import ProximityPrize.SubmissionBinaryLower.EvenMid72
import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.HighLayer71
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
namespace ProximityPrize.SubmissionBinaryLower.ucl
variable {i b v k r e w a g c D:ℤ}
end ProximityPrize.SubmissionBinaryLower.ucl
end
namespace ProximityPrize.SubmissionBinaryLower.ucl
open Polynomial ubl ubY ucB ubQ
open ufC ube BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 5000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
theorem evenSite {kind:TerminalSiteKind} {n:TerminalPointNumbers} {b c P:ℤ}
  (pr:TerminalPointRows kind n)
  (s:ugh.Site kind.lowAllowance b kind.threeCredit n.determinantRoot
   (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection))
  (p0:P=8\/16<= P)
  (hg:P∣n.secondNumerator)
  (hc:c=n.secondNumerator-P*((n.secondNumerator/P)%2))
  (hp:P∣2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
   (n.secondNumerator-n.firstDirection))):
  ugh.EvenSite47 P kind.lowAllowance b kind.threeCredit n.determinantRoot
   (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
   n.leading n.secondNumerator c:=by
 obtain ⟨_,_,_,_,_,_,_,_,h3,_⟩:=uod pr
 have split:0<=c/\(n.secondNumerator=0\/n.secondNumerator=P \/
   (2*P<=n.secondNumerator/\2*n.secondNumerator<=3*c)):=by
  obtain h|h:=p0
  .have:=pr.second_numerator_nonneg
   subst P
   omega
  obtain ⟨cn,hg',hg''⟩:=unj P _ c h pr.second_numerator_nonneg hg hc
  exact ⟨cn,hg'.imp_right <| Or.imp_right fun h=> ⟨h,(hg'' h).1⟩⟩
 refine ⟨s,pr.leading_nonneg,fun h=> (h3 h).2.1,split.1,hp,hg,?_⟩
 rcases split.2 with g0|gp
 .exact Or.inl (ul6 pr g0).2.2.2.1
 have g8:8<=n.secondNumerator:=by omega
 by_cases hw:n.secondNumerator-n.firstDirection<=2*n.terminalDenominator+n.finalSource+kind.lowAllowance
 .exact Or.inl hw
 obtain ⟨_,_,_,_,main|corner⟩:=uwK pr g8 (by have:=s.ii;omega)
 .obtain ⟨we,_,wu,_,pay,_⟩:=main
  exact Or.inr ⟨we,wu,pay,gp⟩
 obtain ⟨one,_,ww,_⟩:=corner
 omega
def uwR (A0 A1 V D0 U F W AA C0 GG:ℤ) (x:ℕ->ℚ) (z cost:ℚ):Prop:=
 V*x 6-A0*(x 4+x 5)+A1*x 5<=D0*(x 10/2)+U*uDegree x-W*(qDegree x-x 14)-
  F*yDegree x+AA*(x 8-z)+C0*((qDegree x-524288)+yDegree x/4)+cost-GG*qDegree x
abbrev u9W (x:ℕ->ℚ) (z:ℚ):Prop:=
 uwR 202568 113359 84205 16375 54000 25000 44250 0 18125 0 x z 0 \/
 (∃j:ℚ, (7950<=yDegree x /\ 4096*j<=2097152+2131*yDegree x) /\
   uwR 10000000 (-1053452) 10851970 5807199 2961673 6306616 4192801 1080152 1289202 1114981 x z (7235792*j) /\
   uwR 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 x z (2886696*j) /\
   uwR 17 0 22 10 5 0 7 1 2 2 x z 0 /\
   uwR 3205167044 1602654522 1526070290 882150250 374611750 1063414000 471285750 48337000 90631875 229600750 x z 0) \/
 (17248 <= yDegree x /\ uwR 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 x z
    (2886696*((2097152+265*yDegree x)/576))) \/
 (33100 <= yDegree x /\ uwR 3205167044 1602654522 1526070290 882150250 374611750 1063414000 471285750 48337000 90631875 229600750 x z 0)
def uADC (data:A.TerminalData B r) (j:ℕ):Prop:=
 ∀ (x:L) (m:ℤ) {kind:TerminalSiteKind},TerminalPointRows kind (data.pointNumbers x m) ->
  let n:=data.pointNumbers x m
  ((2^j:ℕ):ℤ)∣2*(n.secondDenominator+n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection))
section
variable {i b v k r e w a g c D ds db H:ℤ}
structure Paid75 (i b v k r e w a g c D db ds H:ℤ) : Prop where
 base:uADD true i b v k r e w a g c D
 pay:0<=H
 dto:4*ds<=a-a%2
 d0:0<=ds
 bp:0<=db
 charge:db=0 \/ (g=0 /\ k=a+2*db /\ r=a+db /\ w= -db /\ e=0 /\ v=0 /\ ds=0)
 one:i=0 -> k=14 -> r=11 -> w=21 -> a=0 -> g=16 -> 40<=H
 two:i=0 -> k=14 -> r=12 -> w=22 -> a=2 -> g=16 -> 30<=H
theorem payFit76 {i b v k r e w a g c D:ℤ}
 (h:uADD true i b v k r e w a g c D):
  0<=17*i-22*v+10*k+5*r-7*w+(a-a%2)+2*c-2*g+16*D:=by
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 have re0:e<=r:=by clear * - rn er eu;omega
 have ng:g<=c+16:=by clear * - hc;omega
 have vc0:v=0\/v=1:=by clear * - ii iv vn;omega
 simp only[if_true] at fr
 obtain ⟨z,u,n,_,_,zn,_,zd,ord,loU,parts⟩:=fr
 norm_num at parts zd ord
 have loD:-1<=D:=by omega
 let A0:=a/2
 let U0:=u/2
 let N0:=n/2
 let G0:=g/16
 let G1:=G0/2
 let Z0:=z/16
 let R0:=(r-e)/2
 have g0:g=16*G0:=by dsimp only[G0];omega
 have g1:c=32*G1:=by dsimp only[G1,G0];omega
 have gd1:G0-2*G1<=1:=by dsimp only[G1];omega
 have z0:z=16*Z0:=by dsimp only[Z0];omega
 have r0:r-e=2*R0:=by dsimp only[R0];omega
 have ax0:0<=a-2*A0:=by dsimp only[A0];omega
 have ax1:a-2*A0<=1:=by dsimp only[A0];omega
 have an0:0<=A0:=by dsimp only[A0];omega
 have uo0:0<=u-2*U0:=by dsimp only[U0];omega
 have uo1:u-2*U0<=1:=by dsimp only[U0];omega
 have no1:n-2*N0<=1:=by dsimp only[N0];omega
 have rnn:0<=R0:=by dsimp only[R0];omega
 have uord:8*(u-2*Z0)=k-r+w:=by clear*-ord z0;lia
 have loU:2*U0-u<=D:=by dsimp only[U0];omega
 rw[show a-a%2=2*A0 by dsimp only[A0];omega]
 rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
 .have cz:c=0:=by rw[gz] at hc;simpa using hc
  rcases vc0 with vh|vh
  .rcases le_or_gt 0 w with wn|wn
   .rcases away with aw|aw
    .clear*-bn en so cn r0 an0 rnn gz hw vh aw;lia
    .clear*-bn en kn so cn r0 an0 rnn gz vh aw;lia
   .have wk:=neg wn
    have wn:w<= -1:=by omega
    rcases away with aw|aw
    .clear*-ii en cn r0 an0 rnn gz vh wn wk aw;lia
    .clear*-ii en cn r0 an0 rnn gz vh wn wk aw;lia
  .obtain ⟨vr,vl,vneg⟩:=three vh
   have va:=av vh
   rcases le_or_gt 0 w with wn|wn
   .rcases away with aw|aw
    .clear*-ii bn so cn an0 gz vh vr vl aw;lia
    .clear*-bn iv so cn an0 gz vh vr wn aw;lia
   .have wk:=vneg wn
    have wn:w<= -1:=by omega
    rcases away with aw|aw
    .clear*-ii cn an0 gz vh vr wn wk aw;lia
    .clear*-ii cn an0 gz vh vr wn wk aw;lia
 have gp1:16<=g:=by clear * - gp gd;omega
 have zz0:Z0=0:=by simp[Z0,zz]
 rcases vc0 with vh|vh
 .rcases cs with hw|⟨we,wu,wp,hg⟩
  .rcases pp with ⟨gr,_,_,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨we,wu,wp,_⟩
   .clear*-bn so g0 g1 gd1 an0 loD gp1 vh hw gr;lia
   .have nd:2*N0<=D:=by dsimp only[N0];omega
    have nr:0<=D:=by dsimp only[N0] at nd;omega
    have hdp:8<=r\/2<=D:=by
     dsimp only[N0] at nd
     clear * - alt nd kr ii iv vn kn an gp1
     omega
    rcases alt with ta|ta
    .rcases hdp with dp|dp
     .clear*-bn vn iv so an zn g0 g1 gd1 an0 no1 ord gp1 nd hu ta dp;lia
     .clear*-bn vn iv so an zn g0 g1 gd1 an0 no1 ord gp1 hw nd hu ta;lia
    .rcases hdp with dp|dp
     .clear*-bn vn iv so zn g0 g1 gd1 an0 no1 ord gp1 nd hu ta dp;lia
     .clear*-bn vn en so zn g0 g1 gd1 r0 an0 ord rnn hu dp;lia
   .rcases (le_or_gt r 15) with s0|s0
    .clear*-vn iv an gp1 hw we s0;lia
    .clear*-bn so g0 g1 gd1 an0 loD vh hw s0;lia
  .rcases hg with g16|⟨ge,gr⟩
   .have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have rmin:11<=r:=by clear * - we wu iv vn an g16;omega
    rcases (show u<=2\/3<=u by omega) with ul|ul
    .rcases (le_or_gt r 12) with s0|s0
     .clear*-bn vn iv so an zn ord gp1 we ul s0;lia
     .rcases (le_or_gt U0 0) with s1|s1
      .rcases (le_or_gt r 15) with s2|s2
       .clear*-bn vn iv so an zn uo1 ord gp1 we s1 s2;lia
       .clear*-bn vn so cn zn an0 uo1 ord loD g16 s1 s2;lia
      .rcases (le_or_gt (w-g) 3) with s2|s2
       .clear*-ii cn ax0 an0 uo0 ord loU zz vh we g16 s1 s2;lia
       .rcases (le_or_gt i 0) with s3|s3
        .rcases (le_or_gt A0 0) with s4|s4
         .clear*-bn vn so zn ax1 ord gp1 we ul s2 s3 s4;lia
         .clear*-bn vn so cn zn ax0 ord loU gp1 we ul s1 s3 s4;lia
        .rcases (le_or_gt (r-w) (-8)) with s4|s4
         .clear*-bn vn iv so zn ord ul s0 s4;lia
         .clear*-cn ax1 uo0 ord loU zz vh we g16 s1 s3 s4;lia
    .rcases (show u<=3\/4<=u by omega) with uu|uu
     .rcases (le_or_gt R0 5) with s0|s0
      .rcases (le_or_gt k 13) with s1|s1
       .rcases (le_or_gt i 0) with s2|s2
        .clear*-r0 ord zz wp g16 rmin ul s0 s1 s2;lia
        .rcases (le_or_gt (r-w) (-12)) with s3|s3
         .clear*-vn iv r0 wp g16 rmin s0 s3;lia
         .clear*-eu cn r0 an0 uo1 loU uord zz0 vh g16 ul s0 s2 s3;lia
       .clear*-ii eu cn r0 an0 uo1 loU uord zz0 vh g16 uu s0 s1;lia
      .rcases (le_or_gt A0 0) with s1|s1
       .clear*-ii en cn r0 ax1 uo1 ord loU zz vh we g16 ul s0 s1;lia
       .rcases (le_or_gt (w-g) 6) with s2|s2
        .clear*-ii en cn r0 uo1 ord loU zz vh g16 ul s0 s1 s2;lia
        .rcases (le_or_gt i 0) with s3|s3
         .rcases (le_or_gt (r-w) (-11)) with s4|s4
          .clear*-en wp g16 s2 s3 s4;lia
          .rcases (le_or_gt A0 1) with s5|s5
           .clear*-ax1 we s2 s4 s5;lia
           .rcases (le_or_gt r 13) with s6|s6
            .clear*-ii cn uo1 loU uord zz0 vh g16 ul s4 s5 s6;lia
            .rcases (le_or_gt A0 2) with s7|s7
             .clear*-ii cn ax1 uo1 loU uord zz0 vh we g16 ul s6 s7;lia
             .rcases (le_or_gt (k+w) 38) with s8|s8
              .clear*-ii cn uo1 ord loU zz vh g16 ul s4 s7 s8;lia
              .rcases (le_or_gt A0 3) with s9|s9
               .clear*-ii cn zn ax1 uo1 ord loU vh we g16 uu s8 s9;lia
               .rcases (le_or_gt R0 7) with s10|s10
                .clear*-eu r0 ax0 gp1 we wp s3 s9 s10;lia
                .rcases (le_or_gt A0 4) with s11|s11
                 .clear*-ii en cn r0 ax1 uo1 ord loU zz vh we g16 ul s10 s11;lia
                 .clear*-ii en cn uo1 ord loU zz vh wp g16 ul s4 s11;lia
         .rcases (le_or_gt (r-w) (-12)) with s4|s4
          .clear*-vn iv en r0 wp g16 s0 s4;lia
          .clear*-cn ax1 uo1 ord loU zz vh we g16 ul s3 s4;lia
     .have ul:=uu
      clear*-en cn an0 ord loD zz vh wp g16 rmin ul;lia
   .have cp:32<=c:=by clear * - ge gr g1;omega
    rcases (le_or_gt U0 3) with s0|s0
    .rcases (le_or_gt G0 2) with s1|s1
     .clear*-bn vn iv so g0 ax0 an0 loD we wu cp s1;lia
     .clear*-bn vn iv so an zn g0 an0 uo1 ord loD we gr s0 s1;lia
    .rcases (le_or_gt G1 1) with s1|s1
     .rcases (le_or_gt (u-2*Z0) 8) with s2|s2
      .clear*-bn vn so g1 an0 ord loU zz zz0 wu gr s0 s1 s2;lia
      .clear*-en g1 an0 ord loD zz zz0 vh wu wp gr s1 s2;lia
     .clear*-bn vn iv so an g0 g1 gd1 an0 loD we wu s1;lia
 .have va:=av vh
  have ve:=ve0 vh
  rcases cs with hw|⟨we,wu,wp,hg⟩
  .rcases pp with ⟨gr,_,_,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨we,wu,wp,_⟩
   .rcases (le_or_gt R0 7) with s0|s0
    .clear*-eu r0 gp1 gr s0;lia
    .clear*-bn so g0 g1 gd1 r0 an0 loD vh ve hw s0;lia
   .have vr:=vr0 vh
    have nd:2*N0<=D:=by dsimp only[N0];omega
    have nr:0<=D:=by dsimp only[N0] at nd;omega
    have hdp:8<=r\/2<=D:=by
     dsimp only[N0] at nd
     clear * - alt nd kr ii iv vn kn an gp1
     omega
    rcases alt with ta|ta
    .rcases hdp with dp|dp
     .clear*-bn iv so zn g0 g1 gd1 an0 no1 ord gp1 vh va nd hu ta dp;lia
     .clear*-bn iv so zn g0 g1 gd1 an0 no1 ord gp1 vh va nd hu vr ta;lia
    .rcases hdp with dp|dp
     .clear*-bn iv so zn g0 g1 gd1 an0 no1 ord gp1 vh nd hu ta dp;lia
     .clear*-bn so zn g0 g1 gd1 an0 ord vh hu vr dp;lia
   .rcases (le_or_gt (w-g) 0) with s0|s0
    .clear*-ii bn so g0 g1 gd1 an0 loD gp1 vh va we s0;lia
    .clear*-iv vh va hw we s0;lia
  .rcases hg with g16|⟨ge,gr⟩
   .have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have rmin:11<=r:=by clear * - we wu iv vn an g16;omega
    rcases (show u<=2\/3<=u by omega) with ul|ul
    .rcases (le_or_gt (r-e) 13) with s0|s0
     .clear*-bn iv eu so zn ord gp1 vh va we ul s0;lia
     .rcases (le_or_gt U0 0) with s1|s1
      .clear*-bn iv so cn zn an0 uo1 ord loD gp1 vh va we s1;lia
      .clear*-ii cn an0 uo0 ord loU zz vh va ve we g16 s0 s1;lia
    .rcases (show u<=3\/4<=u by omega) with uu|uu
     .clear*-ii cn an0 uo1 ord loU zz vh va we wu g16 ul;lia
     .have ul:=uu
      clear*-ii cn an0 ord loD zz vh va we wu g16 ul;lia
   .have cp:32<=c:=by clear * - ge gr g1;omega
    rcases (le_or_gt U0 3) with s0|s0
    .rcases (le_or_gt (w-g) 13) with s1|s1
     .clear*-ii bn so an0 loD vh va we wu cp s1;lia
     .clear*-bn iv so zn uo1 ord vh va we wu s0 s1;lia
    .rcases (le_or_gt G1 1) with s1|s1
     .clear*-ii g1 an0 uo0 ord loU zz vh va we wu gr s0 s1;lia
     .clear*-bn iv so g0 g1 gd1 an0 loD vh va we wu s1;lia
theorem paySpan76 {i b v k r e w a g c D db ds H:ℤ}
 (h:Paid75 i b v k r e w a g c D db ds H):
  0<=96*i+91*b+56*v+50*k+30*r-46*w+80*e+48*(a-a%2)+21*c-6*g+48*D-104*db-160*ds:=by
 obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=h
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 have re0:e<=r:=by clear * - rn er eu;omega
 have ng:g<=c+16:=by clear * - hc;omega
 have vc0:v=0\/v=1:=by clear * - ii iv vn;omega
 simp only[if_true] at fr
 obtain ⟨z,u,n,_,_,zn,_,zd,ord,loU,parts⟩:=fr
 norm_num at parts zd ord
 have loD:-1<=D:=by omega
 let A0:=a/2
 let U0:=u/2
 let N0:=n/2
 let G0:=g/16
 let G1:=G0/2
 let Z0:=z/16
 let R0:=(r-e)/2
 have g0:g=16*G0:=by dsimp only[G0];omega
 have g1:c=32*G1:=by dsimp only[G1,G0];omega
 have gd1:G0-2*G1<=1:=by dsimp only[G1];omega
 have z0:z=16*Z0:=by dsimp only[Z0];omega
 have r0:r-e=2*R0:=by dsimp only[R0];omega
 have ax0:0<=a-2*A0:=by dsimp only[A0];omega
 have ax1:a-2*A0<=1:=by dsimp only[A0];omega
 have an0:0<=A0:=by dsimp only[A0];omega
 have uo0:0<=u-2*U0:=by dsimp only[U0];omega
 have uo1:u-2*U0<=1:=by dsimp only[U0];omega
 have no1:n-2*N0<=1:=by dsimp only[N0];omega
 have rnn:0<=R0:=by dsimp only[R0];omega
 have uord:8*(u-2*Z0)=k-r+w:=by clear*-ord z0;lia
 have loU:2*U0-u<=D:=by dsimp only[U0];omega
 rw[show a-a%2=2*A0 by dsimp only[A0];omega] at dt ⊢
 rcases raw with bz|⟨rg,kk,rr,ww,ee,vv,ss⟩
 swap
 .have dn:0<=D:=by clear * - ord z0 kk rr ww loU;omega
  clear*-ii bi bn an an0 cn hp bp rg kk rr ww ee vv ss dn;lia
 rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
 .have cz:c=0:=by rw[gz] at hc;simpa using hc
  rcases vc0 with vh|vh
  .rcases le_or_gt 0 w with wn|wn
   .rcases away with aw|aw
    .clear*-bn vn en so cn r0 an0 rnn bz dt gz hw aw;lia
    .clear*-bn vn en so cn r0 an0 rnn bz dt gz hw aw;lia
   .have wk:=neg wn
    have wn:w<= -1:=by omega
    rcases away with aw|aw
    .clear*-ii bn vn en cn r0 an0 rnn bz dt gz wn wk aw;lia
    .clear*-ii bn vn en cn r0 an0 rnn bz dt gz wn wk aw;lia
  .obtain ⟨vr,vl,vneg⟩:=three vh
   have va:=av vh
   rcases le_or_gt 0 w with wn|wn
   .rcases away with aw|aw
    .clear*-ii bn en so cn an0 bz dt gz vh vr vl aw;lia
    .clear*-ii bn en so cn an0 bz dt gz vh vr vl aw;lia
   .have wk:=vneg wn
    have wn:w<= -1:=by omega
    rcases away with aw|aw
    .clear*-ii bn en cn an0 bz dt gz vh vr wn wk aw;lia
    .clear*-ii bn en cn an0 bz dt gz vh vr wn wk aw;lia
 have gp1:16<=g:=by clear * - gp gd;omega
 have zz0:Z0=0:=by simp[Z0,zz]
 rcases vc0 with vh|vh
 .rcases cs with hw|⟨we,wu,wp,hg⟩
  .rcases pp with ⟨gr,_,_,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨we,wu,wp,_⟩
   .clear*-bn vn en so g0 g1 gd1 an0 loD bz dt gp1 hw gr;lia
   .have nd:2*N0<=D:=by dsimp only[N0];omega
    have nr:0<=D:=by dsimp only[N0] at nd;omega
    have hdp:8<=r\/2<=D:=by
     dsimp only[N0] at nd
     clear * - alt nd kr ii iv vn kn an gp1
     omega
    rcases alt with ta|ta
    .rcases hdp with dp|dp
     .clear*-bn vn iv en so an zn g0 g1 gd1 an0 no1 ord bz dt gp1 nd hu ta dp;lia
     .clear*-bn vn iv en so an zn g0 g1 gd1 an0 no1 ord bz dt gp1 hw nd hu ta;lia
    .rcases hdp with dp|dp
     .clear*-bn vn iv en so zn g0 g1 gd1 an0 no1 ord bz dt gp1 nd hu ta dp;lia
     .clear*-bn vn en so zn g0 g1 gd1 r0 an0 ord rnn bz dt gp1 hu dp;lia
   .rcases (le_or_gt (r+e) 15) with s0|s0
    .clear*-vn iv en an gp1 hw we s0;lia
    .clear*-bn vn en so g0 g1 gd1 an0 loD bz dt gp1 hw s0;lia
  .rcases hg with g16|⟨ge,gr⟩
   .have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have rmin:11<=r:=by clear * - we wu iv vn an g16;omega
    rcases (show u<=2\/3<=u by omega) with ul|ul
    .rcases (le_or_gt (r+e) 12) with s0|s0
     .clear*-bn vn iv en so an zn ord gp1 we ul s0;lia
     .rcases (le_or_gt U0 0) with s1|s1
      .rcases (le_or_gt (r+e) 15) with s2|s2
       .clear*-bn vn iv en so an zn uo1 ord gp1 we s1 s2;lia
       .clear*-bn vn en so cn zn an0 uo1 ord loD bz dt g16 s1 s2;lia
      .rcases (le_or_gt R0 6) with s2|s2
       .rcases (le_or_gt (k+w) 28) with s3|s3
        .clear*-bn vn iv so an uo0 ord gp1 zz we s1 s3;lia
        .rcases (le_or_gt (r-w) (-7)) with s4|s4
         .rcases (le_or_gt i 0) with s5|s5
          .clear*-bn vn so zn ord ul s3 s4 s5;lia
          .rcases (le_or_gt (r-w) (-8)) with s6|s6
           .clear*-bn vn iv so zn ord ul s3 s6;lia
           .clear*-bn vn cn zn r0 an0 ord loU bz dt g16 ul s1 s2 s3 s5 s6;lia
         .clear*-ii bn vn an cn r0 an0 loU bz dt gp1 we ul s1 s2 s3 s4;lia
       .rcases (le_or_gt A0 0) with s3|s3
        .clear*-ii bn vn en cn r0 ax1 uo0 ord loU bz dt zz we g16 s1 s2 s3;lia
        .rcases (le_or_gt ds 0) with s4|s4
         .clear*-bn vn en so cn zn r0 ord loU bz g16 ul s1 s2 s3 s4;lia
         .rcases (le_or_gt (r-w) (-7)) with s5|s5
          .clear*-bn vn iv so zn ax0 ord dt gp1 we ul s4 s5;lia
          .rcases (le_or_gt R0 7) with s6|s6
           .clear*-bn vn so cn zn r0 ax0 ord loU bz dt gp1 we ul s1 s4 s5 s6;lia
           .rcases (le_or_gt ds 1) with s7|s7
            .rcases (le_or_gt A0 2) with s8|s8
             .clear*-ii bn vn en cn r0 ax1 uo0 ord loU bz zz we g16 s1 s6 s7 s8;lia
             .clear*-bn vn en so cn zn r0 ord loU bz g16 ul s1 s6 s7 s8;lia
            .clear*-bn vn iv en so cn zn ax0 ord loU bz dt gp1 we ul s1 s7;lia
    .rcases (show u<=3\/4<=u by omega) with uu|uu
     .rcases (le_or_gt R0 5) with s0|s0
      .rcases (le_or_gt (r-w) (-11)) with s1|s1
       .rcases (le_or_gt i 0) with s2|s2
        .clear*-r0 wp g16 rmin s0 s1 s2;lia
        .rcases (le_or_gt (r-w) (-12)) with s3|s3
         .clear*-vn iv r0 wp g16 rmin s0 s3;lia
         .clear*-bn vn cn r0 an0 uo1 loU uord bz dt zz0 g16 rmin ul s0 s2 s3;lia
       .clear*-ii bn vn cn r0 an0 uo1 loU uord bz dt zz0 g16 rmin ul s0 s1;lia
      .rcases (le_or_gt A0 0) with s1|s1
       .clear*-ii bn vn en cn r0 ax1 uo1 ord loU bz dt zz we g16 ul s0 s1;lia
       .rcases (le_or_gt ds 0) with s2|s2
        .rcases (le_or_gt (w-g) 6) with s3|s3
         .clear*-ii bn vn en cn r0 uo1 ord loU bz zz g16 ul s0 s1 s2 s3;lia
         .rcases (le_or_gt i 0) with s4|s4
          .rcases (le_or_gt (r-w) (-11)) with s5|s5
           .clear*-en wp g16 s3 s4 s5;lia
           .clear*-ii bn vn en cn ax1 uo1 ord loU bz zz we g16 ul s2 s3 s5;lia
          .rcases (le_or_gt (r-w) (-12)) with s5|s5
           .clear*-vn iv en r0 wp g16 s0 s5;lia
           .clear*-bn vn en cn r0 ax1 uo1 ord loU bz zz we g16 ul s0 s2 s4 s5;lia
        .rcases (le_or_gt (k+w) 36) with s3|s3
         .clear*-vn iv en ax0 ord dt gp1 zz we wp ul s2 s3;lia
         .rcases (le_or_gt R0 6) with s4|s4
          .rcases (le_or_gt a 4) with s5|s5
           .clear*-ii bn vn cn zn r0 uo1 ord loU bz dt we g16 uu s2 s3 s4 s5;lia
           .rcases (le_or_gt i 0) with s6|s6
            .clear*-eu r0 gp1 we wp s4 s5 s6;lia
            .rcases (le_or_gt (r-w) (-12)) with s7|s7
             .clear*-vn iv r0 we wp g16 s4 s5 s7;lia
             .clear*-bn vn cn r0 ax1 uo1 loU bz dt gp1 we s3 s4 s5 s6 s7;lia
          .rcases (le_or_gt A0 2) with s5|s5
           .clear*-ii bn vn en cn r0 ax1 uo1 ord loU bz dt zz we g16 ul s4 s5;lia
           .rcases (le_or_gt ds 1) with s6|s6
            .rcases (le_or_gt (w-g) 8) with s7|s7
             .clear*-ii bn vn en cn r0 uo1 ord loU bz zz g16 ul s4 s5 s6 s7;lia
             .rcases (le_or_gt i 0) with s8|s8
              .clear*-bn vn en cn ax1 uo1 ord loU bz zz we wp g16 ul s6 s7 s8;lia
              .rcases (le_or_gt (r-w) (-12)) with s9|s9
               .clear*-vn iv en r0 wp g16 s4 s9;lia
               .clear*-bn vn en cn ax1 uo1 ord loU bz zz we g16 ul s5 s6 s8 s9;lia
            .rcases (le_or_gt (k+w) 38) with s7|s7
             .clear*-vn iv en ax0 ord dt gp1 zz we wp ul s6 s7;lia
             .rcases (le_or_gt R0 7) with s8|s8
              .clear*-bn vn cn zn r0 uo1 ord loU bz dt wp g16 uu s6 s7 s8;lia
              .rcases (le_or_gt A0 4) with s9|s9
               .clear*-ii bn vn en cn r0 ax1 uo1 ord loU bz dt zz we g16 ul s8 s9;lia
               .rcases (le_or_gt ds 2) with s10|s10
                .clear*-bn vn en cn r0 uo1 ord loU bz zz wp g16 ul s8 s9 s10;lia
                .rcases (le_or_gt (r-w) (-11)) with s11|s11
                 .clear*-vn iv en ax0 dt we wp g16 s10 s11;lia
                 .rcases (le_or_gt R0 8) with s12|s12
                  .clear*-bn vn cn r0 ax0 uo1 ord loU bz dt gp1 zz we wp ul s10 s11 s12;lia
                  .rcases (le_or_gt A0 6) with s13|s13
                   .clear*-ii bn vn en cn r0 ax1 uo1 ord loU bz dt zz we g16 ul s12 s13;lia
                   .rcases (le_or_gt ds 3) with s14|s14
                    .clear*-bn vn en cn r0 uo1 ord loU bz zz wp g16 ul s12 s13 s14;lia
                    .rcases (le_or_gt i 0) with s15|s15
                     .rcases (le_or_gt (r-w) (-10)) with s16|s16
                      .clear*-en ax0 dt we wp g16 s14 s15 s16;lia
                      .clear*-ii bn vn en cn ax1 uo1 ord loU bz dt zz we g16 ul s16;lia
                     .clear*-bn vn en cn ax1 uo1 ord loU bz dt zz we g16 ul s11 s15;lia
     .have ul:=uu
      clear*-bn vn en cn an0 ord loD bz dt zz wp g16 rmin ul;lia
   .have cp:32<=c:=by clear * - ge gr g1;omega
    rcases (le_or_gt U0 3) with s0|s0
    .clear*-bn vn iv en so an zn an0 uo1 ord loD bz dt we wu cp s0;lia
    .rcases (le_or_gt G1 1) with s1|s1
     .rcases (le_or_gt (u-2*Z0) 8) with s2|s2
      .clear*-bn vn en so zn an0 ord loU bz dt zz0 wu gr cp s0 s2;lia
      .clear*-bn vn en g1 an0 ord loD bz dt zz zz0 wu wp gr s1 s2;lia
     .clear*-bn vn en so g0 g1 gd1 an0 loD bz dt wu wp s1;lia
 .have va:=av vh
  have ve:=ve0 vh
  rcases cs with hw|⟨we,wu,wp,hg⟩
  .rcases pp with ⟨gr,_,_,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨we,wu,wp,_⟩
   .clear*-bn so g0 g1 gd1 an0 loD bz dt gp1 vh ve hw gr;lia
   .have vr:=vr0 vh
    have nd:2*N0<=D:=by dsimp only[N0];omega
    have nr:0<=D:=by dsimp only[N0] at nd;omega
    have hdp:8<=r\/2<=D:=by
     dsimp only[N0] at nd
     clear * - alt nd kr ii iv vn kn an gp1
     omega
    rcases alt with ta|ta
    .rcases hdp with dp|dp
     .clear*-bn iv so zn g0 g1 gd1 an0 no1 ord bz dt gp1 vh va ve nd hu ta dp;lia
     .clear*-bn iv so zn g0 g1 gd1 an0 no1 ord bz dt gp1 vh va ve nd hu vr ta;lia
    .rcases hdp with dp|dp
     .clear*-bn iv so zn g0 g1 gd1 an0 no1 ord bz dt gp1 vh ve nd hu ta dp;lia
     .clear*-bn so zn g0 g1 gd1 an0 ord bz dt gp1 vh ve hu vr dp;lia
   .clear*-bn iv so g0 g1 gd1 an0 loD bz dt gp1 vh va ve hw we;lia
  .rcases hg with g16|⟨ge,gr⟩
   .have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have rmin:11<=r:=by clear * - we wu iv vn an g16;omega
    rcases (show u<=2\/3<=u by omega) with ul|ul
    .clear*-bn iv so cn zn an0 ord loD bz dt gp1 vh va ve we ul;lia
    .rcases (show u<=3\/4<=u by omega) with uu|uu
     .clear*-ii bn cn an0 uo1 ord loU bz dt zz vh va ve we wu g16 ul;lia
     .have ul:=uu
      clear*-ii bn cn an0 ord loD bz dt zz vh va ve we wu g16 ul;lia
   .have cp:32<=c:=by clear * - ge gr g1;omega
    clear*-ii bn so g0 g1 gd1 an0 loD bz dt vh va ve we wu cp;lia
theorem payWork76 {i b v k r e w a g c D db ds H:ℤ}
 (h:Paid75 i b v k r e w a g c D db ds H):
  0<=1000000*i-655756*v+443544*k+263233*r-335355*w+110551*e+91338*(a-a%2)+113583*c-99764*g+798112*D+7370*H-1485671*db:=by
 obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=h
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 have re0:e<=r:=by clear * - rn er eu;omega
 have ng:g<=c+16:=by clear * - hc;omega
 have vc0:v=0\/v=1:=by clear * - ii iv vn;omega
 simp only[if_true] at fr
 obtain ⟨z,u,n,_,_,zn,_,zd,ord,loU,parts⟩:=fr
 norm_num at parts zd ord
 have loD:-1<=D:=by omega
 let A0:=a/2
 let U0:=u/2
 let N0:=n/2
 let G0:=g/16
 let G1:=G0/2
 let Z0:=z/16
 let R0:=(r-e)/2
 have g0:g=16*G0:=by dsimp only[G0];omega
 have g1:c=32*G1:=by dsimp only[G1,G0];omega
 have gd1:G0-2*G1<=1:=by dsimp only[G1];omega
 have z0:z=16*Z0:=by dsimp only[Z0];omega
 have r0:r-e=2*R0:=by dsimp only[R0];omega
 have ax0:0<=a-2*A0:=by dsimp only[A0];omega
 have ax1:a-2*A0<=1:=by dsimp only[A0];omega
 have an0:0<=A0:=by dsimp only[A0];omega
 have uo0:0<=u-2*U0:=by dsimp only[U0];omega
 have uo1:u-2*U0<=1:=by dsimp only[U0];omega
 have no1:n-2*N0<=1:=by dsimp only[N0];omega
 have rnn:0<=R0:=by dsimp only[R0];omega
 have uord:8*(u-2*Z0)=k-r+w:=by clear*-ord z0;lia
 have loU:2*U0-u<=D:=by dsimp only[U0];omega
 rw[show a-a%2=2*A0 by dsimp only[A0];omega] at dt ⊢
 rcases raw with bz|⟨rg,kk,rr,ww,ee,vv,ss⟩
 swap
 .have dn:0<=D:=by clear * - ord z0 kk rr ww loU;omega
  clear*-ii bi bn an an0 cn hp bp rg kk rr ww ee vv ss dn;lia
 rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
 .have cz:c=0:=by rw[gz] at hc;simpa using hc
  rcases vc0 with vh|vh
  .rcases le_or_gt 0 w with wn|wn
   .rcases away with aw|aw
    .clear*-ii bn vn en so cn r0 an0 rnn bz hp gz hw aw;lia
    .clear*-ii bn vn en so cn r0 an0 rnn bz hp gz wn aw;lia
   .have wk:=neg wn
    have wn:w<= -1:=by omega
    rcases away with aw|aw
    .clear*-ii en cn r0 an0 rnn bz hp gz vh wn wk aw;lia
    .clear*-ii en cn r0 an0 rnn bz hp gz vh wn wk aw;lia
  .obtain ⟨vr,vl,vneg⟩:=three vh
   have va:=av vh
   rcases le_or_gt 0 w with wn|wn
   .rcases away with aw|aw
    .clear*-ii bn en so cn an0 bz hp gz vh vr vl aw;lia
    .clear*-ii bn en so cn an0 bz hp gz vh vr wn aw;lia
   .have wk:=vneg wn
    have wn:w<= -1:=by omega
    rcases away with aw|aw
    .clear*-ii en cn an0 bz hp gz vh vr wn wk aw;lia
    .clear*-ii en cn an0 bz hp gz vh vr wn wk aw;lia
 have gp1:16<=g:=by clear * - gp gd;omega
 have zz0:Z0=0:=by simp[Z0,zz]
 rcases vc0 with vh|vh
 .rcases cs with hw|⟨we,wu,wp,hg⟩
  .rcases pp with ⟨gr,_,_,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨we,wu,wp,_⟩
   .clear*-ii bn vn en so g0 g1 gd1 an0 loD bz hp gp1 hw gr;lia
   .have nd:2*N0<=D:=by dsimp only[N0];omega
    have nr:0<=D:=by dsimp only[N0] at nd;omega
    have hdp:8<=r\/2<=D:=by
     dsimp only[N0] at nd
     clear * - alt nd kr ii iv vn kn an gp1
     omega
    rcases alt with ta|ta
    .rcases hdp with dp|dp
     .clear*-ii bn vn en so an zn g0 g1 gd1 an0 no1 ord bz hp gp1 nd hu ta dp;lia
     .clear*-ii bn vn en so an zn g0 g1 gd1 an0 no1 ord bz hp gp1 hw nd hu ta;lia
    .rcases hdp with dp|dp
     .clear*-ii bn vn en so zn g0 g1 gd1 an0 no1 ord bz hp gp1 nd hu ta dp;lia
     .clear*-ii bn vn en so zn g0 g1 gd1 r0 an0 ord rnn bz hp gp1 hu dp;lia
   .clear*-ii bn vn en so g0 g1 gd1 ax0 an0 loD bz hp gp1 hw we;lia
  .rcases hg with g16|⟨ge,gr⟩
   .have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have rmin:11<=r:=by clear * - we wu iv vn an g16;omega
    rcases (show u<=2\/3<=u by omega) with ul|ul
    .rcases (le_or_gt r 12) with s0|s0
     .clear*-bn vn iv so an zn ord gp1 we ul s0;lia
     .rcases (le_or_gt U0 0) with s1|s1
      .clear*-ii bn vn en so cn zn ax0 an0 uo1 ord loD bz hp gp1 we s1;lia
      .rcases (le_or_gt (w-g) 3) with s2|s2
       .rcases (le_or_gt R0 6) with s3|s3
        .clear*-ii cn r0 an0 uo0 loU uord bz hp zz0 vh g16 s0 s1 s2 s3;lia
        .clear*-ii en cn r0 an0 uo0 ord loU bz hp zz vh g16 s1 s2 s3;lia
       .rcases (le_or_gt R0 6) with s3|s3
        .rcases (le_or_gt i 0) with s4|s4
         .clear*-bn vn eu so zn r0 ord gp1 ul s2 s3 s4;lia
         .rcases (le_or_gt (r-w) (-8)) with s5|s5
          .clear*-bn vn iv so zn ord ul s0 s5;lia
          .clear*-cn r0 an0 uo0 loU uord bz hp zz0 vh g16 s0 s1 s3 s4 s5;lia
        .rcases (le_or_gt A0 0) with s4|s4
         .clear*-en r0 ax1 we g16 s2 s3 s4;lia
         .clear*-ii bn vn en so cn zn r0 ord loU bz hp g16 ul s1 s3 s4;lia
    .rcases (show u<=3\/4<=u by omega) with uu|uu
     .rcases (show r=11 \/ r=12 \/ 13<=r by omega) with hr|hr|hr
      .rcases (show a=0 \/ 1<=a by omega) with ha|ha
       .rcases (show i=0 \/ 1 <= i by omega) with hi|hi
        .have wk:w=21 := by clear * - we g16 ha hr;omega
         have kk:k=14 := by clear * - ord zz ul uu wk hr;omega
         have credit:=one hi kk hr wk ha g16
         rcases (le_or_gt R0 5) with s0|s0
         .clear*-ii cn r0 an0 uo1 loU uord bz zz0 vh we g16 rmin ul ha credit s0;lia
         .clear*-en r0 hr s0;lia
        .clear*-en cn an0 uo1 loU uord bz hp zz0 vh we g16 rmin ul ha hi;lia
       .rcases (le_or_gt R0 5) with s0|s0
        .rcases (le_or_gt i 0) with s1|s1
         .clear*-r0 gp1 we wp hr ha s0 s1;lia
         .rcases (le_or_gt (r-w) (-12)) with s2|s2
          .clear*-vn iv r0 wp g16 rmin s0 s2;lia
          .clear*-cn r0 an0 uo1 loU uord bz hp zz0 vh g16 rmin ul s0 s1 s2;lia
        .clear*-en r0 hr s0;lia
      .rcases (show a <= 1 \/ a = 2 \/ 3 <= a by omega) with ha|ha|ha
       .clear*-ii en cn an0 uo1 ord loU bz hp zz vh we g16 ul hr ha;lia
       .rcases (show i=0 \/ 1 <= i by omega) with hi|hi
        .have wk:w=22 := by clear * - we g16 ha hr;omega
         have kk:k=14 := by clear * - ord zz ul uu wk hr;omega
         have credit:=two hi kk hr wk ha g16
         rcases (le_or_gt A0 0) with s0|s0
         .clear*-ax1 ha s0;lia
         .clear*-ii en cn uo1 loU uord bz zz0 vh we g16 ul hr ha credit s0;lia
        .clear*-en cn ax1 uo1 loU uord bz hp zz0 vh we g16 ul hr ha hi;lia
       .rcases (le_or_gt i 0) with s0|s0
        .clear*-en gp1 we wp hr ha s0;lia
        .rcases (le_or_gt (r-w) (-12)) with s1|s1
         .clear*-vn iv en wp g16 hr s1;lia
         .clear*-en cn ax1 uo1 loU uord bz hp zz0 vh g16 ul hr ha s0 s1;lia
      .rcases (le_or_gt A0 1) with s0|s0
       .clear*-ii en cn ax1 uo1 ord loU bz hp zz vh we g16 ul hr s0;lia
       .rcases (le_or_gt R0 6) with s1|s1
        .rcases (le_or_gt k 13) with s2|s2
         .clear*-cn r0 ax1 uo1 ord loU bz hp zz vh we wp g16 ul hr s1 s2;lia
         .clear*-ii cn r0 uo1 loU uord bz hp zz0 vh g16 uu hr s0 s1 s2;lia
        .rcases (le_or_gt A0 2) with s2|s2
         .clear*-ii en cn r0 ax1 uo1 ord loU bz hp zz vh we g16 ul s1 s2;lia
         .rcases (le_or_gt w 24) with s3|s3
          .clear*-ii en cn r0 uo1 ord loU bz hp zz vh g16 ul s1 s2 s3;lia
          .rcases (le_or_gt R0 7) with s4|s4
           .rcases (le_or_gt i 0) with s5|s5
            .clear*-eu r0 wp g16 s3 s4 s5;lia
            .rcases (le_or_gt (r-w) (-12)) with s6|s6
             .clear*-vn iv en r0 wp g16 s1 s6;lia
             .clear*-en cn r0 ax1 uo1 ord loU bz hp zz vh we g16 ul s1 s5 s6;lia
           .clear*-ii en cn r0 ax1 uo1 ord loU bz hp zz vh we wp g16 ul s4;lia
     .have ul:=uu
      clear*-ii en cn an0 ord loD bz hp zz vh wp g16 rmin ul;lia
   .have cp:32<=c:=by clear * - ge gr g1;omega
    rcases (le_or_gt U0 3) with s0|s0
    .rcases (le_or_gt G0 2) with s1|s1
     .clear*-ii bn vn en so g0 ax0 an0 loD bz hp we wu cp s1;lia
     .clear*-ii bn vn en so an zn g0 an0 uo1 ord loD bz hp we gr s0 s1;lia
    .rcases (le_or_gt G1 1) with s1|s1
     .rcases (le_or_gt (u-2*Z0) 8) with s2|s2
      .clear*-ii bn vn en so zn ax0 an0 ord loU bz hp zz0 we wu cp s0 s2;lia
      .clear*-ii en g1 an0 ord loD bz hp zz zz0 vh wu wp gr s1 s2;lia
     .clear*-ii bn vn en so an g0 g1 gd1 an0 loD bz hp we wu s1;lia
 .have va:=av vh
  have ve:=ve0 vh
  rcases cs with hw|⟨we,wu,wp,hg⟩
  .rcases pp with ⟨gr,_,_,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨we,wu,wp,_⟩
   .clear*-ii bn so g0 g1 gd1 an0 loD bz hp gp1 vh ve hw gr;lia
   .have vr:=vr0 vh
    have nd:2*N0<=D:=by dsimp only[N0];omega
    have nr:0<=D:=by dsimp only[N0] at nd;omega
    have hdp:8<=r\/2<=D:=by
     dsimp only[N0] at nd
     clear * - alt nd kr ii iv vn kn an gp1
     omega
    rcases alt with ta|ta
    .rcases hdp with dp|dp
     .clear*-ii bn so zn g0 g1 gd1 an0 no1 ord bz hp gp1 vh va ve nd hu ta dp;lia
     .clear*-ii bn so zn g0 g1 gd1 an0 no1 ord bz hp gp1 vh va ve nd hu vr ta;lia
    .rcases hdp with dp|dp
     .clear*-ii bn so zn g0 g1 gd1 an0 no1 ord bz hp gp1 vh ve nd hu ta dp;lia
     .clear*-ii bn so zn g0 g1 gd1 an0 ord bz hp gp1 vh ve hu vr dp;lia
   .clear*-ii bn so g0 g1 gd1 an0 loD bz hp gp1 vh va ve hw we;lia
  .rcases hg with g16|⟨ge,gr⟩
   .have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have rmin:11<=r:=by clear * - we wu iv vn an g16;omega
    rcases (show u<=2\/3<=u by omega) with ul|ul
    .rcases (le_or_gt U0 0) with s0|s0
     .clear*-ii bn so cn zn an0 uo1 ord loD bz hp gp1 vh va ve we s0;lia
     .clear*-ii bn so cn zn an0 ord loU bz hp gp1 vh va ve we ul s0;lia
    .rcases (show u<=3\/4<=u by omega) with uu|uu
     .clear*-ii cn an0 uo1 ord loU bz hp zz vh va ve we wu g16 ul;lia
     .have ul:=uu
      clear*-ii cn an0 ord loD bz hp zz vh va ve we wu g16 ul;lia
   .have cp:32<=c:=by clear * - ge gr g1;omega
    clear*-ii bn so g0 g1 gd1 an0 loD bz hp vh va ve we wu cp;lia
theorem pay0 (m:Paid75 i b v k r e w a g c D db ds H):
  11534*v-10000*i<=5818*k+2959*r-4182*w+797*e+1010*(a-a%2)+1273*c-1123*g+8990*D-16800*db-1200*ds:=by
  obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=m
  obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
  have re0:e<=r:=by clear * - rn er eu;omega
  have ng:g<=c+16:=by clear * - hc;omega
  have cd:32∣c:=by clear * - gd hc;omega
  have ax:a-1<=a-a%2:=by omega
  have ay:0<=a-a%2:=by omega
  have vc0:v=0\/v=1:=by clear * - ii iv vn;omega
  simp only[if_true] at fr
  obtain ⟨z,u,n,_,_,zn,_,zd,ord,lo,parts⟩:=fr
  norm_num at parts zd ord
  have loD:-1<=D:=by clear * - lo;omega
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
  .rcases raw with bz|⟨_,kk,rr,ww,ee,vv,ss⟩
   .have od:8*(u-z/8)=k-r+w:=by clear * - ord zd;omega
    clear * - ii bn bi vn iv en eu er re0 rn kn so hp dt d0 bz gz hw neg three away od loD cn
    rcases away with ah|ah <;> rcases le_or_gt k 0 with ak|ak <;> omega
   .clear * - ii hp ay an cn bp kk rr ww ee vv ss gz away
    omega
  have gp1:16<=g:=by clear * - gp gd;omega
  have bz:db=0:=by clear * - raw gp;omega
  have od:8*u=k-r+w:=by clear * - ord zz;omega
  rw[bz,mul_zero,sub_zero]
  have so:4*v-3*i<=2*k-w:=by clear * - so bn;omega
  have ve:v<=e:=by clear * - vn vc0 en ve0;omega
  have ab:a-a%2<=a:=by omega
  have ee:e<=r:=re0
  have ua:0<=u%2:=by omega
  have ub:u%2<=1:=by omega
  have ud:2∣u-u%2:=by omega
  have hd:2∣a-a%2:=by omega
  have erd:2∣r-e:=Int.dvd_of_emod_eq_zero er
  rcases cs with hw|⟨we,wu,wp,hg⟩
  .have normal (gr0:g<=r):11534*v-10000*i<=5818*k+2959*r-4182*w+797*e+1010*(a-a%2)+1273*c-1123*g+8990*D-1200*ds:=by
    clear*-ii vn en hp dt ay so ng gp1 loD hw gr0;lia
   rcases pp with ⟨gr0,_,_,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨wr,wl,ww,va0⟩
   .exact normal gr0
   .have d2:8<=r\/2<=D:=by clear * - alt kr ii iv vn kn an gp1 nd;omega
    have ta:2*g+a<=w+r+8*(D+1)\/2*g<=r+i+16*(D+1):=by clear * - alt nd;omega
    rcases d2 with dr|dd
    .rcases ta with ta1|ta2
     .clear*-vn iv en an hp dt ay so ng gp1 kr dr ta1;lia
     .clear*-ii vn iv en hp dt ay so ng gp1 kr dr ta2;lia
    .clear*-ii vn en rn hp dt ay so ng gp1 kr dd;lia
   .exact normal (by clear * - wr hw an iv vn;omega)
  rcases hg with g16|⟨ge,cc⟩
  .rcases vc0 with nv|hv
   .rcases ugX (r) (10) with z0|z0
    .clear*-vn iv an gp1 we wu z0;lia
    .rcases ugX (u) (2) with z1|z1
     .rcases ugX (r) (12) with z2|z2
      .clear*-vn iv an so gp1 we od z1 z2;lia
      .rcases uh2 ud (by decide) (0) with z3|z3
       .rcases uh2 erd (by decide) (7) with z4|z4
        .clear*-vn iv eu an so gp1 we od ub z3 z4;lia
        .clear*-vn en dt ay so ng gp1 od lo ub z3 z4;lia
       .rcases uh2 erd (by decide) (6) with z4|z4
        .rcases ugX (w-r) (6) with z5|z5
         .clear*-ii eu cn dt ay lo ua od g16 nv z3 z4 z5;lia
         .rcases ugX (i) (0) with z6|z6
          .clear*-vn so od z1 z2 z5 z6;lia
          .rcases ugX (k) (8) with z7|z7
           .clear*-vn iv so z2 z5 z7;lia
           .clear*-eu cn dt ay od lo g16 nv z1 z3 z4 z6 z7;lia
        .rcases uh2 hd (by decide) (0) with z5|z5
         .clear*-ii en cn dt ax lo ua we od g16 nv z3 z4 z5;lia
         .rcases ugX (ds) (0) with z6|z6
          .clear*-vn en cn so od lo g16 z1 z3 z4 z5 z6;lia
          .clear*-vn iv en cn dt ab so gp1 we od lo z1 z3 z6;lia
     .rcases uh2 erd (by decide) (5) with z2|z2
      .rcases ugX (a) (0) with z3|z3
       .clear*-ii cn dt ay lo ub we od g16 nv z0 z1 z2 z3;lia
       .rcases ugX (i) (0) with z4|z4
        .clear*-eu gp1 we wp z2 z3 z4;lia
        .rcases uh2 hd (by decide) (0) with z5|z5
         .clear*-cn dt ax lo ub we od g16 nv z0 z1 z2 z4 z5;lia
         .clear*-vn iv eu ab gp1 we wp z2 z5;lia
      .rcases uh2 hd (by decide) (0) with z3|z3
       .clear*-ii en dt ax ng lo ub we od g16 nv z1 z2 z3;lia
       .rcases ugX (a) (2) with z4|z4
        .rcases ugX (ds) (0) with z5|z5
         .clear*-ii en ng lo ub we od g16 nv z1 z2 z3 z4 z5;lia
         .clear*-dt ab z4 z5;lia
        .rcases ugX (ds) (0) with z5|z5
         .rcases ugX (i) (0) with z6|z6
          .rcases ugX (w-r) (10) with z7|z7
           .rcases uh2 erd (by decide) (6) with z8|z8
            .rcases ugX (w) (22) with z9|z9
             .clear*-ii ng gp1 we lo ub od nv z1 z3 z4 z5 z8 z9;lia
             .clear*-ii ax ng lo ub we od g16 nv z1 z5 z7 z8 z9;lia
            .clear*-ii en ax ng lo ub we od g16 nv z1 z5 z7 z8;lia
           .clear*-en we wp g16 z4 z6 z7;lia
          .rcases ugX (w-r) (11) with z7|z7
           .clear*-en ax ng lo ub we od g16 nv z1 z4 z5 z6 z7;lia
           .clear*-vn iv en wp g16 z2 z7;lia
         .rcases ugX (r) (12) with z6|z6
          .clear*-vn iv en dt ab gp1 we wp z5 z6;lia
          .rcases uh2 erd (by decide) (6) with z7|z7
           .rcases ugX (a) (4) with z8|z8
            .clear*-ii cn dt lo ub we od g16 nv z1 z5 z6 z7 z8;lia
            .rcases ugX (i) (0) with z9|z9
             .clear*-eu gp1 we wp z7 z8 z9;lia
             .rcases ugX (w-r) (11) with z10|z10
              .clear*-eu cn dt lo ub od g16 nv z1 z5 z7 z9 z10;lia
              .clear*-vn iv wp g16 z6 z7 z10;lia
           .rcases uh2 hd (by decide) (2) with z8|z8
            .clear*-ii en dt ax ng lo ub we od g16 nv z1 z7 z8;lia
            .rcases ugX (ds) (1) with z9|z9
             .rcases ugX (w) (24) with z10|z10
              .clear*-ii en ab ng gp1 we lo ub od nv z1 z8 z9 z10;lia
              .rcases ugX (i) (0) with z11|z11
               .rcases uh2 erd (by decide) (7) with z12|z12
                .clear*-eu wp g16 z10 z11 z12;lia
                .clear*-ii en ax ng wp lo ub we od g16 nv z1 z9 z12;lia
               .rcases ugX (w-r) (11) with z12|z12
                .clear*-en ax ng lo ub we od g16 nv z1 z7 z9 z11 z12;lia
                .clear*-vn iv en wp g16 z7 z12;lia
             .rcases ugX (r) (14) with z10|z10
              .clear*-vn iv en dt ab gp1 we wp z9 z10;lia
              .rcases uh2 erd (by decide) (7) with z11|z11
               .clear*-cn dt wp lo ub od g16 nv z1 z9 z10 z11;lia
               .rcases uh2 hd (by decide) (4) with z12|z12
                .clear*-ii en dt ax ng lo ub we od g16 nv z1 z11 z12;lia
                .clear*-en dt ng wp lo ub od g16 nv z1 z11 z12;lia
   .have va:=av hv
    have va2:=va
    rcases ugX (u) (2) with z0|z0
    .rcases uh2 ud (by decide) (0) with z1|z1
     .clear*-iv dt ay so ng gp1 we od lo ub ve hv va2 z1;lia
     .clear*-iv cn dt ay so gp1 we od lo ve hv va2 z0 z1;lia
    .clear*-ii dt ay ng wu lo ub ve we od g16 hv va z0;lia
  .rcases uh2 cd (by decide) (0) with z0|z0
   .clear*-ge cc z0;lia
   .rcases uh2 ud (by decide) (3) with z1|z1
    .rcases uh2 gd (by decide) (2) with z2|z2
     .clear*-vn iv en an dt ay so we wu lo ub z0 z2;lia
     .clear*-vn iv en an dt ay so we od lo ub z0 z1 z2;lia
    .rcases uh2 cd (by decide) (1) with z2|z2
     .rcases ugX (u) (8) with z3|z3
      .clear*-vn en dt ay so wu lo od cc z1 z2 z3;lia
      .clear*-ii eu dt ax wu wp lo ub ve we od cc z2 z3;lia
     .clear*-vn iv en an dt ay so ng we wu lo ub z2;lia
theorem pay1 (m:Paid75 i b v k r e w a g c D db ds H):
  9810*v-10000*i<=5214*k+2799*r-3765*w+511*e+738*(a-a%2)+1158*c-1093*g+8751*D+34*H-16991*db:=by
  obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=m
  obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
  have re0:e<=r:=by clear * - rn er eu;omega
  have ng:g<=c+16:=by clear * - hc;omega
  have cd:32∣c:=by clear * - gd hc;omega
  have ax:a-1<=a-a%2:=by omega
  have ay:0<=a-a%2:=by omega
  have vc0:v=0\/v=1:=by clear * - ii iv vn;omega
  simp only[if_true] at fr
  obtain ⟨z,u,n,_,_,zn,_,zd,ord,lo,parts⟩:=fr
  norm_num at parts zd ord
  have loD:-1<=D:=by clear * - lo;omega
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
  .rcases raw with bz|⟨_,kk,rr,ww,ee,vv,ss⟩
   .have od:8*(u-z/8)=k-r+w:=by clear * - ord zd;omega
    clear * - ii bn bi vn iv en eu er re0 rn kn so hp dt d0 bz gz hw neg three away od loD cn
    rcases away with ah|ah <;> rcases le_or_gt k 0 with ak|ak <;> omega
   .clear * - ii hp ay an cn bp kk rr ww ee vv ss gz away
    omega
  have gp1:16<=g:=by clear * - gp gd;omega
  have bz:db=0:=by clear * - raw gp;omega
  have od:8*u=k-r+w:=by clear * - ord zz;omega
  rw[bz,mul_zero,sub_zero]
  have so:4*v-3*i<=2*k-w:=by clear * - so bn;omega
  have ve:v<=e:=by clear * - vn vc0 en ve0;omega
  have ab:a-a%2<=a:=by omega
  have ee:e<=r:=re0
  have ua:0<=u%2:=by omega
  have ub:u%2<=1:=by omega
  have ud:2∣u-u%2:=by omega
  have hd:2∣a-a%2:=by omega
  have erd:2∣r-e:=Int.dvd_of_emod_eq_zero er
  rcases cs with hw|⟨we,wu,wp,hg⟩
  .have normal (gr0:g<=r):9810*v-10000*i<=5214*k+2799*r-3765*w+511*e+738*(a-a%2)+1158*c-1093*g+8751*D+34*H:=by
    clear*-ii vn en hp dt ay so ng gp1 loD hw gr0;lia
   rcases pp with ⟨gr0,_,_,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨wr,wl,ww,va0⟩
   .exact normal gr0
   .have d2:8<=r\/2<=D:=by clear * - alt kr ii iv vn kn an gp1 nd;omega
    have ta:2*g+a<=w+r+8*(D+1)\/2*g<=r+i+16*(D+1):=by clear * - alt nd;omega
    rcases d2 with dr|dd
    .rcases ta with ta1|ta2
     .clear*-vn iv en an hp dt ay so ng gp1 kr dr ta1;lia
     .clear*-ii vn iv en hp dt ay so ng gp1 kr dr ta2;lia
    .clear*-ii vn en rn hp dt ay so ng gp1 kr dd;lia
   .exact normal (by clear * - wr hw an iv vn;omega)
  rcases hg with g16|⟨ge,cc⟩
  .rcases vc0 with nv|hv
   .rcases ugX (r) (10) with z0|z0
    .clear*-vn iv an gp1 we wu z0;lia
    .rcases ugX (u) (2) with z1|z1
     .rcases ugX (r) (12) with z2|z2
      .clear*-vn iv an so gp1 we od z1 z2;lia
      .rcases uh2 ud (by decide) (0) with z3|z3
       .rcases uh2 erd (by decide) (7) with z4|z4
        .clear*-vn iv eu an so gp1 we od ub z3 z4;lia
        .clear*-ii vn en hp ay so ng gp1 od lo ub z3 z4;lia
       .rcases ugX (a) (0) with z4|z4
        .rcases uh2 erd (by decide) (6) with z5|z5
         .clear*-ii cn hp ay lo ua we od g16 nv z2 z3 z4 z5;lia
         .clear*-ii en cn hp ay lo ua we od g16 nv z3 z4 z5;lia
        .rcases uh2 erd (by decide) (6) with z5|z5
         .rcases ugX (i) (0) with z6|z6
          .clear*-vn eu so gp1 we od z1 z4 z5 z6;lia
          .rcases ugX (w-r) (7) with z7|z7
           .clear*-eu cn hp ay lo ua od g16 nv z3 z5 z6 z7;lia
           .clear*-vn iv so od z1 z2 z7;lia
         .rcases uh2 hd (by decide) (0) with z6|z6
          .clear*-ii en cn hp ax lo ua we od g16 nv z3 z5 z6;lia
          .clear*-ii vn en cn hp so od lo g16 z1 z3 z5 z6;lia
     .rcases uh2 erd (by decide) (5) with z2|z2
      .rcases ugX (a) (0) with z3|z3
       .rcases ugX (u) (3) with z4|z4
        .rcases ugX (i) (0) with z5|z5
         .have credit:30<=H:=by clear * - one two od we g16 an ii iv vn en eu er so z0 z1 z2 z3 z4 z5;omega
          clear*-ii cn ay lo ub we od g16 nv z0 z1 z2 z3 credit;lia
         .clear*-cn hp ay lo ub we od g16 nv z0 z1 z2 z3 z5;lia
        .clear*-ii cn hp ay lo ub we od g16 nv z0 z2 z3 z4;lia
       .rcases ugX (i) (0) with z4|z4
        .clear*-eu gp1 we wp z2 z3 z4;lia
        .rcases uh2 hd (by decide) (0) with z5|z5
         .clear*-cn hp ax lo ub we od g16 nv z0 z1 z2 z4 z5;lia
         .clear*-vn iv eu ab gp1 we wp z2 z5;lia
      .rcases uh2 hd (by decide) (0) with z3|z3
       .clear*-ii en hp ax ng lo ub we od g16 nv z1 z2 z3;lia
       .rcases ugX (w) (22) with z4|z4
        .rcases ugX (u) (3) with z5|z5
         .rcases ugX (w-r) (9) with z6|z6
          .clear*-ii en hp ng gp1 lo ub od nv z1 z3 z4 z6;lia
          .rcases ugX (i) (0) with z7|z7
           .have credit:30<=H:=by clear * - one two od we g16 an ii iv vn en eu er so z0 z1 z2 z3 z4 z5 z6 z7;omega
            clear*-ii en ng gp1 lo ub od nv z1 z2 z3 z4 credit;lia
           .clear*-en hp ng gp1 lo ub od nv z1 z2 z3 z4 z7;lia
         .clear*-ii en hp ab ng gp1 we lo ub od nv z3 z4 z5;lia
        .rcases ugX (i) (0) with z5|z5
         .rcases ugX (w-r) (10) with z6|z6
          .rcases uh2 hd (by decide) (1) with z7|z7
           .clear*-ax we g16 z4 z6 z7;lia
           .rcases uh2 erd (by decide) (6) with z8|z8
            .clear*-ii eu hp ng gp1 lo ub od nv z1 z6 z7 z8;lia
            .rcases uh2 hd (by decide) (2) with z9|z9
             .clear*-ii en hp ax ng lo ub we od g16 nv z1 z8 z9;lia
             .rcases uh2 erd (by decide) (7) with z10|z10
              .rcases ugX (w) (24) with z11|z11
               .clear*-ii en hp ng gp1 lo ub od nv z1 z8 z9 z11;lia
               .clear*-eu wp g16 z5 z10 z11;lia
              .clear*-ii en hp ax ng wp lo ub we od g16 nv z1 z10;lia
          .clear*-en wp g16 z4 z5 z6;lia
         .rcases ugX (w-r) (11) with z6|z6
          .clear*-en hp ax ng lo ub we od g16 nv z1 z2 z5 z6;lia
          .clear*-vn iv en wp g16 z2 z6;lia
   .have va:=av hv
    have va2:=va
    rcases ugX (u) (2) with z0|z0
    .rcases uh2 ud (by decide) (0) with z1|z1
     .clear*-iv hp ay so ng gp1 we od lo ub ve hv va2 z1;lia
     .clear*-iv cn hp ay so gp1 we od lo ve hv va2 z0 z1;lia
    .clear*-ii hp ay ng wu lo ub ve we od g16 hv va z0;lia
  .rcases uh2 cd (by decide) (0) with z0|z0
   .clear*-ge cc z0;lia
   .rcases uh2 ud (by decide) (3) with z1|z1
    .rcases uh2 gd (by decide) (2) with z2|z2
     .clear*-ii vn en an hp ay so we wu lo ub z0 z2;lia
     .clear*-vn iv en an hp ay so we od lo ub z0 z1 z2;lia
    .rcases uh2 cd (by decide) (1) with z2|z2
     .rcases ugX (u) (8) with z3|z3
      .clear*-ii vn en an hp ay so we wu od lo z0 z1 z3;lia
      .clear*-ii en hp ax wu wp lo ub ve we od cc z2 z3;lia
     .clear*-ii vn en an hp ay so ng we wu lo ub z2;lia
end
structure ReserveRows75 (x:ℕ->ℚ) (z db δ back:ℚ):Prop where
 top:yDegree x<=7950
 tier:uwR 10000 0 11534 5818 2959 (-797) 4182 1010 1273 1123 x z (-16800*db-1200*δ)
 care:uwR 10000 0 9810 5214 2799 (-511) 3765 738 1158 1093 x z (34*back-16991*db)
 fitCover:uwR 17 0 22 10 5 0 7 1 2 2 x z 0
 spanCover:uwR 96 (-91) (-56) 50 30 (-80) 46 48 21 6 x z (-104*db-160*δ)
 workCover:uwR 1000000 0 655756 443544 263233 (-110551) 335355 91338 113583 99764 x z (7370*back-1485671*db)
 extra:
  (yDegree x<=4500 /\
   uwR 148715 43068 118363 59555 37036 (-44888) 43855 3969 14078 15305 x z (1534*back-200000*db-53941*δ) /\
   uwR 157059470456 0 275329741528 73681085305 63983785459 (-15589253852) 83378385151 17491926772 29091899538 0 x z (0*back-0*db-184432632320*δ) /\
   uwR 1544955347800117440890194786775 0 2492233244922202014384310422450 812315270204039148395823074050 433801352257061858796332137175 (-73716579080112758929121600400) 585206919435852774636128511925 112561073129451837384458987575 179049284333833200438216974900 169834711948819105572076774850 x z (4914438605340850595274773360*back-1034269887440470346149046565012*db-1319833201541213766121276811625*δ)) \/
  ∃j:ℚ,4500<=yDegree x /\ 4096*j<=2097152+2131*yDegree x /\
   uwR 10000000 (-1053452) 10851970 5807199 2961673 6306616 4192801 1080152 1289202 1114981 x z (7235792*j) /\
   uwR 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 x z (2886696*j) /\
   uwR 41777892656867970424 0 73167884274484477912 19590458698527552345 16993483438714686611 17392159557774143844 22187433958340418079 4967662019763612788 7790925779438597202 0 x z (0*back-0*db-50808062696946721280*δ+22133533077675637952*j) /\
   uwR 513200406377687587941652037 0 835041973176773561224145610 272227257742983454238377050 145293728845403326373695755 315974163470322678320327769 196067140404435377519568273 37626839078064824578945899 59953511532943650400379748 56893478208306450648877338 x z (1632017773139839867467952*back-0*db-382284398877998811484207424*δ+344508955031346716172678895*j)
structure Moving77 (i b v k r e w a g ds:ℤ) : Prop where
 src:0 < g -> i=1 -> e=1
 pos:0 < ds ->  v=0 /\ 4*ds+ds%2<=a /\ 2*ds+ds%2<=k+i /\
    4*v-3*i+b<=2*k-w-3*ds-ds%2 /\ (0 < g -> e=i) /\
    (r+i < w -> r < 2*g-i -> w<=2*r-5*ds-2*(ds%2)+i)
private theorem moving77 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    {b c Dd db dt ds:ℤ} (pr:TerminalPointRows kind n)
    (h:uADD true kind.lowAllowance b kind.threeCredit n.determinantRoot
       (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
       n.leading n.secondNumerator c Dd)
    (bz:kind=.zero -> b=0) (move:ukf db dt ds kind n):
    Moving77 kind.lowAllowance b kind.threeCredit n.determinantRoot
       (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
       n.leading n.secondNumerator ds:=by
 obtain ⟨hr,_,_,_,_,_,ii,_,_,src⟩:=uod pr
 refine ⟨src,?_⟩
 intro dspos
 rcases move with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,_,_,_,raw⟩
 .omega
 .omega
 have so:=raw.so pr b h.1.toSite.bi bz
 refine ⟨raw.three,raw.a,raw.det,by omega,?_,?_⟩
 .intro hg
  have low:=raw.low
  rcases ii with hi|hi
  .exact (pr.exteriorY1 (low.trans hi) hg).trans hi.symm
  .exact (src hg hi).trans hi.symm
 intro hw hs
 have we: n.secondNumerator-n.firstDirection=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource):=by
  rcases h.1.cases with hl|hh
  .omega
  .exact hh.1
 have ord:n.wronskianOrder<=2*n.terminalDenominator+n.finalSource:=by
  have cl:=pr.cross_low
  have x:=pr.first_denominator_nonneg
  have y:=pr.second_denominator_nonneg
  have wf:=pr.wronskian
  have ff:=pr.first_factor
  have is:=pr.first_source_simple
  have aa:=raw.a
  have bb:=raw.b
  clear * - hr ii hs cl x y wf ff is aa bb dspos
  omega
 have sl:=raw.slope
 have wrm:=raw.wrm
 have bb:=raw.b
 have b0:=raw.b0
 have es:=pr.second_source_simple
 have rn:=h.1.toSite.rn
 clear * - rn sl wrm bb b0 es ord dspos hw we hs ii
 omega
private theorem charge75 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
    {b c Dd db dt ds H:ℤ} (pr:TerminalPointRows kind n)
    (h:uADD true kind.lowAllowance b kind.threeCredit n.determinantRoot
       (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
       n.leading n.secondNumerator c Dd)
    (db0:0<=db) (ds0:0<=ds) (hp:0<=H)
    (move:ukf db dt ds kind n) (ticket:up7 kind n db dt H):
    Paid75 kind.lowAllowance b kind.threeCredit n.determinantRoot
       (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
       n.leading n.secondNumerator c Dd db ds H:=by
 have an:=pr.leading_nonneg
 rcases move with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,_,_,_,raw⟩
 .refine ⟨h,hp,by omega,ds0,db0,.inl rfl,?_,?_⟩
  .intro hi hk hr hw ha hg
   have he:=pr.second_source_simple
   have ht:= (ticket.free pr).litH (by omega) (by omega) (by omega) rfl
   have hv:=h.1.toSite.iv
   have ee:n.finalSource=1:=by omega
   have vv:kind.threeCredit=0:=by have:=h.1.toSite.vn;have av:=h.1.av;omega
   unfold uct.SH uct.HighLimit at ht
   rw[hk,hr,hw,ha,ee,hi,vv] at ht
   norm_num at ht
   omega
  .intro hi hk hr hw ha hg
   have he:=pr.second_source_simple
   have ht:= (ticket.free pr).litH (by omega) (by omega) (by omega) rfl
   have hv:=h.1.toSite.iv
   have ee:n.finalSource=0:=by omega
   have vv:kind.threeCredit=0:=by have:=h.1.toSite.vn;have av:=h.1.av;omega
   unfold uct.SH uct.HighLimit at ht
   rw[hk,hr,hw,ha,ee,hi,vv] at ht
   norm_num at ht
   omega
 .obtain ⟨k,r,w,e⟩:=raw.paid pr
  have gz:=raw.noG
  exact ⟨h,hp,by omega,ds0,db0,.inr ⟨gz,by omega,by omega,by omega,e,raw.three,rfl⟩,
   by intros;omega,by intros;omega⟩
 .have af:=raw.a
  have ap:=raw.pos
  exact ⟨h,hp,by omega,ds0,db0,.inl rfl,by intros;omega,by intros;omega⟩
theorem sum75 (data:A.TerminalData B r) (input:NativeInputs A r)
  (level:((2^4:ℕ):ℤ)=8\/16<=((2^4:ℕ):ℤ))
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^4)) (dPow:B.den=e^(2^4))
  (hpower:uADC data 4)
  (f:EL) (fn:f≠0) (hf:rho data=f^8) (df8:rationalDerivative f≠0)
  (cut pole T₀:K[X]) (cn:cut≠0) (pn:pole≠0) (tn:T₀≠0) (moved:um0 data cut pole T₀)
  (A0 A1 V D0 U F W AA C0 GG DD CC BB SS:ℤ) (hD:0<=DD) (hp:0<=CC)
  (hA:0<=A0) (hC:0<=C0)
  (M:ℤ) (cost:ℚ)
  (mb:∀sites:Finset L,(M:ℚ)*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) sites <= cost)
  (pay:∀ {i b v k t y w a G c Ld db ds H:ℤ},
    Paid75 i b v k t y w a G c Ld db ds H -> Moving77 i b v k t y w a G ds ->
     (0<G -> t+i<w -> ds=0 -> 2*t-w+y-a<0 -> 3*y+v-2*i<=1 -> 5*(8*k-4*w+a+y)+35*y-25-21*i<=H) ->
     V*v-A0*i+A1*b<=D0*k+U*t-W*w-F*y+AA*(a-a%2)+C0*c-GG*G+DD*Ld+CC*H-BB*db-SS*ds+M*(if 0<G then y else 0)):
  uwR A0 A1 V D0 U F W AA C0 GG (terminalCoordinates A B r)
   ((uby.denominator (D.gj 2)).natDegree:ℚ)
   (CC*(ujD D cut pole:ℚ)-BB*cut.natDegree-SS*T₀.natDegree+cost):=by
 let db:=ext (planeMap cut)
 let ds:=ext (planeMap T₀)
 let H:=((2^4:ℕ):ℤ)
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=planeMap (D.gj 2)
 let logf:=rationalDerivative f/f
 let sites:Finset L:= (terminalSupport db ∪ terminalSupport ds) ∪ terminalSupport logf ∪ (
  ((((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
   (terminalSupport y ∪ (uil D ∪ ui8 D))) ∪ terminalSupport (ext lead)) ∪
   ((D.gj 2).map jK).roots.toFinset)
 have sg:terminalSupport g ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sr:terminalSupport rv ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sk:terminalSupport k ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sd:terminalSupport d ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sy:terminalSupport y ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sv:uil D ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sb:ui8 D ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sa:terminalSupport (ext lead) ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 let odd (x:L):=ord x (ext lead)%2
 have osum:(∑ x∈sites,odd x)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc sites (by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,lead]
  rw[ucj];omega
 have asum:(∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ):=by
  rw[ucW (ext lead) sites sa,uec jK lead (plane_ne D.ucc)]
  exact spatialDegree_algebraMap _
 have hpoint (x:L) (_:x∈sites):
   V*udQ D x-A0*ucY D x+A1*uem D x <=
    D0*ord x k+U*(2*ord x d+ord x y)-W*(ord x g-ord x rv)-F*ord x y +
    AA*(ord x (ext lead)-odd x)+C0*uf0 4 J x-GG*ord x g+DD*ord x logf+CC*(uhB D cut pole x:ℤ)-BB*ord x db-SS*ord x ds+M*(if 0<ord x g then ord x y else 0):=by
  obtain ⟨kind,atSite⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_,ai,av⟩:=atSite.site_values
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have hg:=uk9 4 J Jn x
  have hz:=uk9 4 e en x
  dsimp only at hg hz
  rw[<- gPow] at hg
  rw[<- dPow] at hz
  have hGdiv:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
  have hzdiv:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
  have hc:uf0 4 J x=n.secondNumerator-H*((n.secondNumerator/H)%2):=by
   change uf0 4 J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hd':((2^4:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
   dsimp only[H]
   rw[hg.2.2.1,mul_sub,Int.mul_ediv_cancel' hd']
  have km:H∣2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection)):=by
   have h:=hpower x m pr
   dsimp only at h
   rw[show 2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection)) =
    2*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))-2*n.secondDenominator by ring]
   exact dvd_sub h (dvd_mul_of_dvd_right hzdiv 2)
  rw[ai,av]
  have es:=evenSite pr (u6G data input atSite pr) level hGdiv hc km
  have direct:=data.uso input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
   input.norm input.width input.cap input.primitive x atSite cut pole pr
  have ticket:=data.utH input.p2 input.q2 input.r2 cut pole x atSite pr input.bn input.qn direct
  have db0:0<=ord x db:=by unfold db;rw[ucj];positivity
  have ds0:0<=ord x ds:=by unfold ds;rw[ucj];positivity
  have st:uADD true kind.lowAllowance (uem D x) kind.threeCredit n.determinantRoot
       (2*n.terminalDenominator+n.finalSource) n.finalSource (n.secondNumerator-n.firstDirection)
       n.leading n.secondNumerator (uf0 4 J x) (ord x logf):=by
   refine ⟨es,pr.second_numerator_nonneg,hc,?_⟩
   rw[<-ai,<-av]
   simp only [if_true]
   exact ⟨_,_,_,T60.flex_frame false data input 4 3 (by decide) (by decide) (by simp)
    J e Jn en gPow dPow f df8 hf x⟩
  have move:=moved x m kind atSite pr
  have bz:kind=.zero -> uem D x=0:=by intro ke;subst kind;exact up1 atSite
  refine pay (charge75 pr st db0 ds0 (Int.natCast_nonneg _) move ticket) (moving77 pr st bz move) ?_
  intro hG hw hd u v'
  have eq: n.secondNumerator-n.firstDirection=2*n.secondNumerator+n.leading-(2*n.terminalDenominator+n.finalSource):=by
   rcases st.1.cases with l|h
   .exact (not_lt_of_ge l hw).elim
   .exact h.1
  have hr:2*n.terminalDenominator+n.finalSource<n.secondNumerator-n.firstDirection:=by
   have hi:=st.1.toSite.ii
   exact lt_of_le_of_lt (le_add_of_nonneg_right hi) hw
  rcases move with ⟨a0,b0,_⟩|⟨_,_,raw⟩|⟨_,_,_,_,raw⟩
  .rw[a0,b0] at ticket
   exact ((ticket.free pr).litH hG hr eq rfl).2.1 u v'
  .exact (ne_of_gt hG raw.noG).elim
  .exact (ne_of_gt raw.pos hd).elim
 have logs:DD*(∑ x∈sites,ord x logf)<=0:=by
  have su:terminalSupport logf⊆sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
  rw[ucW logf sites su]
  exact mul_nonpos_of_nonneg_of_nonpos hD ((utG fn df8).trans (by decide))
 have sds:terminalSupport ds ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have dgds:spatialDegree ds=T₀.natDegree:=by rw[uec jK _ (plane_ne tn)];exact spatialDegree_algebraMap _
 have sdb:terminalSupport db ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have dgdb:spatialDegree db=cut.natDegree:=by rw[uec jK _ (plane_ne cn)];exact spatialDegree_algebraMap _
 have bd:(∑x∈sites,(uhB D cut pole x:ℤ))<=(ujD D cut pole:ℤ):=by exact_mod_cast usT D cut pole sites
 have sum:=Finset.sum_le_sum hpoint
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
  ucW g sites sg,ucW rv sites sr,ucW k sites sk,
  ucW d sites sd,ucW y sites sy,uo9 D input.cap sites sv,
  urE D sites sb,osum,asum,ucW db sites sdb,ucW ds sites sds,dgds,dgdb] at sum
 have low:=mul_le_mul_of_nonneg_left (umP D sites) hA
 have charge:=mul_le_mul_of_nonneg_left (u09 A B 4 J e Jn en df gPow dPow sites) hC
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 change spatialDegree g=_ at hg
 change 2*spatialDegree k=_ at hk
 change spatialDegree y=_ at hy
 change spatialDegree rv=_ at hr
 change 2*spatialDegree d=_ at hd
 rw[hg,hy,hr] at sum
 let hits:ℤ:=∑x∈sites, if 0<ord x g then ord x y else 0
 have paid:(M:ℚ)*hits<=cost:=mb sites
 have row:
   4*(V*(D.n3:ℤ)-A0*((D.n0+D.n1:ℕ):ℤ)+A1*(D.n1:ℤ)) <=
   2*D0*spatialDegree (udG p q r)+
   4*U*(spatialDegree A.P+spatialDegree B.next+(alphaY (C A.eta) B.num B.den).natDegree)-
   4*W*(524288+(B.den.natDegree:ℤ)-spatialDegree R)-
   4*F*(alphaY (C A.eta) B.num B.den).natDegree+
   4*AA*(((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ))+
   C0*(4*(B.den.natDegree:ℤ)+(alphaY (C A.eta) B.num B.den).natDegree)-4*GG*(524288+(B.den.natDegree:ℤ))+4*(CC*(ujD D cut pole:ℤ)-BB*cut.natDegree-SS*T₀.natDegree)+4*M*hits:=by
  unfold hits
  have A:=mul_le_mul_of_nonneg_left bd hp;have B:=congrArg (D0*·) hk;have C:=congrArg (U*·) hd;clear*-sum low charge logs A B C;lia
 have qRow:=Int.cast_le (R:=ℚ).mpr row
 push_cast at qRow
 rw[uqq (A:=A) (B:=B) (r:=r),
  umx (A:=A) (B:=B) (r:=r),
  u5t (A:=A) (B:=B) (r:=r)] at qRow
 unfold uwR qDegree
 simp only[terminalCoordinates] at qRow ⊢
 push_cast
 linarith only[qRow,paid]
theorem uCBD (data:A.TerminalData B r) (input:NativeInputs A r)
  (level:((2^4:ℕ):ℤ)=8\/16<=((2^4:ℕ):ℤ))
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^4)) (dPow:B.den=e^(2^4))
  (hpower:uADC data 4)
  (f:EL) (fn:f≠0) (hf:rho data=f^8) (active:Bool) (flag:active=true ↔ rationalDerivative f≠0)
  (A0 A1 V D0 U F W AA C0 GG DD:ℤ) (hD:0<=DD) (off:active=false -> DD=0)
  (hA:0<=A0) (hC:0<=C0)
  (M:ℤ) (cost:ℚ)
  (mb:∀sites:Finset L,(M:ℚ)*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) sites <= cost)
  (pay: ∀ {i b v k t y w a G c Ld:ℤ},
    uADD active i b v k t y w a G c Ld ->
     V*v-A0*i+A1*b<=D0*k+U*t-W*w-F*y+AA*(a-a%2)+C0*c+M*(if 0<G then y else 0)-GG*G+DD*Ld):
  uwR A0 A1 V D0 U F W AA C0 GG (terminalCoordinates A B r)
   ((uby.denominator (D.gj 2)).natDegree:ℚ) cost:=by
 let H:=((2^4:ℕ):ℤ)
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=planeMap (D.gj 2)
 let logf:=rationalDerivative f/f
 let sites:Finset L:= terminalSupport logf ∪ (
  ((((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
   (terminalSupport y ∪ (uil D ∪ ui8 D))) ∪ terminalSupport (ext lead)) ∪
   ((D.gj 2).map jK).roots.toFinset)
 have sg:terminalSupport g ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sr:terminalSupport rv ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sk:terminalSupport k ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sd:terminalSupport d ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sy:terminalSupport y ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sv:uil D ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sb:ui8 D ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 have sa:terminalSupport (ext lead) ⊆ sites:=by intro x hx;simp only[sites,Finset.mem_union,hx,true_or,or_true]
 let odd (x:L):=ord x (ext lead)%2
 have osum:(∑ x∈sites,odd x)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc sites (Finset.subset_union_right.trans Finset.subset_union_right)
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,lead]
  rw[ucj];omega
 have asum:(∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ):=by
  rw[ucW (ext lead) sites sa,uec jK lead (plane_ne D.ucc)]
  exact spatialDegree_algebraMap _
 have hpoint (x:L) (_:x∈sites):
   V*udQ D x-A0*ucY D x+A1*uem D x <=
    D0*ord x k+U*(2*ord x d+ord x y)-W*(ord x g-ord x rv)-F*ord x y +
    AA*(ord x (ext lead)-odd x)+C0*uf0 4 J x+M*(if 0<ord x g then ord x y else 0)-GG*ord x g+DD*ord x logf:=by
  obtain ⟨kind,atSite⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_,ai,av⟩:=atSite.site_values
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have hg:=uk9 4 J Jn x
  have hz:=uk9 4 e en x
  dsimp only at hg hz
  rw[<- gPow] at hg
  rw[<- dPow] at hz
  have hGdiv:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
  have hzdiv:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
  have hc:uf0 4 J x=n.secondNumerator-H*((n.secondNumerator/H)%2):=by
   change uf0 4 J x =
    ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
   have hd':((2^4:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=hGdiv
   dsimp only[H]
   rw[hg.2.2.1,mul_sub,Int.mul_ediv_cancel' hd']
  have km:H∣2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection)):=by
   have h:=hpower x m pr
   dsimp only at h
   rw[show 2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection)) =
    2*(n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))-2*n.secondDenominator by ring]
   exact dvd_sub h (dvd_mul_of_dvd_right hzdiv 2)
  rw[ai,av]
  have es:=evenSite pr (u6G data input atSite pr) level hGdiv hc km
  refine pay ⟨es,pr.second_numerator_nonneg,hc,?_⟩
  split
  .rename_i act
   rw[<-ai,<-av]
   exact ⟨_,_,_,T60.flex_frame false data input 4 3 (by decide) (by decide) (by simp)
    J e Jn en gPow dPow f (flag.mp act) hf x⟩
  .rename_i inactive
   have df0:rationalDerivative f=0:=by by_contra ne;exact inactive (flag.mpr ne)
   have fe:= (utr f fn).2.2.2.2.2.1 df0 x
   have hr:=rho_order data x m pr
   dsimp only at hr
   rw[hf,ord_pow x fn] at hr
   push_cast at hr
   change 16 ∣ n.secondDenominator at hzdiv
   change 8*ord x f=n.secondDenominator+n.determinantRoot-
    (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection) at hr
   change 16 ∣ n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)
   clear * - hzdiv hr fe
   omega
 have logs:DD*(∑ x∈sites,ord x logf)<=0:=by
  by_cases act:active=true
  .rw[ucW logf sites Finset.subset_union_left]
   exact mul_nonpos_of_nonneg_of_nonpos hD ((utG fn (flag.mp act)).trans (by decide))
  rw[off (Bool.eq_false_iff.mpr act)]
  simp
 have sum:=Finset.sum_le_sum hpoint
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
  ucW g sites sg,ucW rv sites sr,ucW k sites sk,
  ucW d sites sd,ucW y sites sy,uo9 D input.cap sites sv,
  urE D sites sb,osum,asum] at sum
 have low:=mul_le_mul_of_nonneg_left (umP D sites) hA
 have charge:=mul_le_mul_of_nonneg_left (u09 A B 4 J e Jn en df gPow dPow sites) hC
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 change spatialDegree g=_ at hg
 change 2*spatialDegree k=_ at hk
 change spatialDegree y=_ at hy
 change spatialDegree rv=_ at hr
 change 2*spatialDegree d=_ at hd
 rw[hg,hy,hr] at sum
 let hits:ℤ:=∑x∈sites, if 0<ord x g then ord x y else 0
 have paid:(M:ℚ)*hits<=cost:=mb sites
 have row:
   4*(V*(D.n3:ℤ)-A0*((D.n0+D.n1:ℕ):ℤ)+A1*(D.n1:ℤ)) <=
   2*D0*spatialDegree (udG p q r)+
   4*U*(spatialDegree A.P+spatialDegree B.next+(alphaY (C A.eta) B.num B.den).natDegree)-
   4*W*(524288+(B.den.natDegree:ℤ)-spatialDegree R)-
   4*F*(alphaY (C A.eta) B.num B.den).natDegree+
   4*AA*(((D.gj 2).natDegree:ℤ)-((uby.denominator (D.gj 2)).natDegree:ℤ))+
   C0*(4*(B.den.natDegree:ℤ)+(alphaY (C A.eta) B.num B.den).natDegree)+4*M*hits-4*GG*(524288+(B.den.natDegree:ℤ)):=by
  unfold hits
  have A:=congrArg (D0*·) hk;have B:=congrArg (U*·) hd;clear*-sum low charge logs A B;lia
 have qRow:=Int.cast_le (R:=ℚ).mpr row
 push_cast at qRow
 rw[uqq (A:=A) (B:=B) (r:=r),
  umx (A:=A) (B:=B) (r:=r),
  u5t (A:=A) (B:=B) (r:=r)] at qRow
 unfold uwR qDegree
 simp only[terminalCoordinates] at qRow ⊢
 push_cast
 linarith only[qRow,paid]
end
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table ube
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
theorem paySmall76 {i b v k r e w a g c D:ℤ}
 (h:uADD true i b v k r e w a g c D):
  10851970*v-10000000*i-1053452*b<=5807199*k+2961673*r-4192801*w-6306616*e+
   1080152*(a-a%2)+1289202*c+7235792*(if 0<g then e else 0)-1114981*g+8919848*D:=by
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 have re0:e<=r:=by clear * - rn er eu;omega
 have ng:g<=c+16:=by clear * - hc;omega
 have vc0:v=0\/v=1:=by clear * - ii iv vn;omega
 simp only[if_true] at fr
 obtain ⟨z,u,n,_,_,zn,_,zd,ord,loU,parts⟩:=fr
 norm_num at parts zd ord
 have loD:-1<=D:=by omega
 let A0:=a/2
 let U0:=u/2
 let N0:=n/2
 let G0:=g/16
 let G1:=G0/2
 let Z0:=z/16
 let R0:=(r-e)/2
 have g0:g=16*G0:=by dsimp only[G0];omega
 have g1:c=32*G1:=by dsimp only[G1,G0];omega
 have gd1:G0-2*G1<=1:=by dsimp only[G1];omega
 have z0:z=16*Z0:=by dsimp only[Z0];omega
 have r0:r-e=2*R0:=by dsimp only[R0];omega
 have ax0:0<=a-2*A0:=by dsimp only[A0];omega
 have ax1:a-2*A0<=1:=by dsimp only[A0];omega
 have an0:0<=A0:=by dsimp only[A0];omega
 have uo0:0<=u-2*U0:=by dsimp only[U0];omega
 have uo1:u-2*U0<=1:=by dsimp only[U0];omega
 have no1:n-2*N0<=1:=by dsimp only[N0];omega
 have rnn:0<=R0:=by dsimp only[R0];omega
 have uord:8*(u-2*Z0)=k-r+w:=by clear*-ord z0;lia
 have loU:2*U0-u<=D:=by dsimp only[U0];omega
 rw[show a-a%2=2*A0 by dsimp only[A0];omega]
 rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
 .simp only[if_neg (show ¬0<g by omega)]
  have cz:c=0:=by rw[gz] at hc;simpa using hc
  rcases vc0 with vh|vh
  .rcases le_or_gt 0 w with wn|wn
   .rcases away with aw|aw
    .rcases (le_or_gt (u-2*Z0) 0) with s0|s0
     .rcases (le_or_gt U0 (-1)) with s1|s1
      .clear*-bn eu kn so cn zn an0 uo1 ord gz vh aw s1;lia
      .rcases (le_or_gt k 0) with s2|s2
       .rcases (le_or_gt i 0) with s3|s3
        .rcases (le_or_gt (u-2*Z0) (-1)) with s4|s4
         .clear*-bn eu kn so cn z0 an0 ord gz vh aw s4;lia
         .clear*-bn vn so cn r0 an0 rnn uord gz aw s2 s3 s4;lia
        .rcases (le_or_gt (r-w) (-1)) with s4|s4
         .clear*-bn vn iv so cn z0 r0 an0 ord rnn gz aw s0 s4;lia
         .rcases (le_or_gt (u-2*Z0) (-1)) with s5|s5
          .clear*-bn eu kn so cn z0 an0 ord gz vh aw s5;lia
          .clear*-bn eu so cn an0 uord gz vh aw s3 s4 s5;lia
       .clear*-ii bn eu so cn z0 an0 ord gz vh aw s0 s2;lia
     .clear*-bn eu so cn z0 an0 ord loD gz hw vh s0;lia
    .rcases (le_or_gt (u-2*Z0) (-1)) with s0|s0
     .clear*-bn eu kn so cn z0 an0 ord loD gz vh s0;lia
     .rcases (le_or_gt U0 (-1)) with s1|s1
      .clear*-zn z0 uo1 s0 s1;lia
      .rcases (le_or_gt (r-w) 0) with s2|s2
       .rcases (le_or_gt i 0) with s3|s3
        .rcases (le_or_gt (u-2*Z0) 0) with s4|s4
         .clear*-bn vn so cn z0 r0 an0 ord rnn gz aw s2 s3 s4;lia
         .clear*-bn eu so cn z0 an0 ord gz hw vh aw s4;lia
        .rcases (le_or_gt k (-1)) with s4|s4
         .clear*-bn vn iv so cn z0 r0 an0 ord rnn gz aw s0 s4;lia
         .rcases (le_or_gt (u-2*Z0) 0) with s5|s5
          .clear*-bn eu so cn z0 an0 ord gz vh aw s3 s4 s5;lia
          .clear*-bn eu so cn z0 an0 ord gz hw vh aw s5;lia
       .clear*-ii bn eu so cn z0 an0 ord gz vh aw s0 s2;lia
   .have wk:=neg wn
    have wn:w<= -1:=by omega
    rcases away with aw|aw
    .clear*-ii bn eu cn r0 an0 rnn gz vh wn wk aw;lia
    .clear*-ii bn eu cn r0 an0 rnn gz vh wn wk aw;lia
  .obtain ⟨vr,vl,vneg⟩:=three vh
   have va:=av vh
   rcases le_or_gt 0 w with wn|wn
   .rcases away with aw|aw
    .clear*-ii bn eu so cn an0 gz vh vr vl aw;lia
    .clear*-bn iv eu so cn an0 gz vh vr wn aw;lia
   .have wk:=vneg wn
    have wn:w<= -1:=by omega
    rcases away with aw|aw
    .clear*-ii bn eu cn an0 gz vh vr wn wk aw;lia
    .clear*-ii bn eu cn an0 gz vh vr wn wk aw;lia
 have gp1:16<=g:=by clear * - gp gd;omega
 have zz0:Z0=0:=by simp[Z0,zz]
 simp only[if_pos (show 0<g by omega)]
 rcases vc0 with vh|vh
 .rcases cs with hw|⟨we,wu,wp,hg⟩
  .rcases pp with ⟨gr,_,_,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨we,wu,wp,_⟩
   .clear*-bn vn en so g0 g1 gd1 an0 loD gp1 hw gr;lia
   .have nd:2*N0<=D:=by dsimp only[N0];omega
    have nr:0<=D:=by dsimp only[N0] at nd;omega
    have hdp:8<=r\/2<=D:=by
     dsimp only[N0] at nd
     clear * - alt nd kr ii iv vn kn an gp1
     omega
    rcases alt with ta|ta
    .rcases hdp with dp|dp
     .clear*-bn vn iv en so an zn g0 g1 gd1 an0 no1 ord gp1 nd hu ta dp;lia
     .clear*-bn vn iv en so an zn g0 g1 gd1 an0 no1 ord gp1 hw nd hu ta;lia
    .rcases hdp with dp|dp
     .clear*-bn vn iv en so zn g0 g1 gd1 an0 no1 ord gp1 nd hu ta dp;lia
     .clear*-bn vn en so zn g0 g1 gd1 r0 an0 ord rnn gp1 hu dp;lia
   .rcases (le_or_gt r 15) with s0|s0
    .clear*-vn iv an gp1 hw we s0;lia
    .clear*-bn vn en so g0 g1 gd1 an0 loD gp1 hw s0;lia
  .rcases hg with g16|⟨ge,gr⟩
   .have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have rmin:11<=r:=by clear * - we wu iv vn an g16;omega
    rcases (show u<=2\/3<=u by omega) with ul|ul
    .rcases (le_or_gt r 12) with s0|s0
     .clear*-bn vn iv so an zn ord gp1 we ul s0;lia
     .rcases (le_or_gt U0 0) with s1|s1
      .rcases (le_or_gt r 15) with s2|s2
       .clear*-bn vn iv so an zn uo1 ord gp1 we s1 s2;lia
       .clear*-bn vn en so cn zn an0 uo1 ord loD g16 s1 s2;lia
      .rcases (le_or_gt R0 6) with s2|s2
       .rcases (le_or_gt k 9) with s3|s3
        .rcases (le_or_gt i 0) with s4|s4
         .clear*-bn vn eu so an r0 gp1 we s2 s3 s4;lia
         .rcases (le_or_gt (r-w) (-8)) with s5|s5
          .clear*-bn vn iv so zn ord ul s0 s5;lia
          .clear*-bn eu cn r0 an0 uo0 ord loU zz vh g16 s1 s2 s4 s5;lia
        .clear*-ii bn eu cn r0 an0 loU uord zz0 vh g16 ul s1 s2 s3;lia
       .rcases (le_or_gt A0 0) with s3|s3
        .clear*-ii bn en cn r0 ax1 uo0 ord loU zz vh we g16 s1 s2 s3;lia
        .clear*-bn vn en so cn zn r0 ord loU g16 ul s1 s2 s3;lia
    .rcases (show u<=3\/4<=u by omega) with uu|uu
     .rcases (le_or_gt R0 5) with s0|s0
      .rcases (le_or_gt a 0) with s1|s1
       .clear*-ii bn cn r0 an0 uo1 loU uord zz0 vh we g16 rmin ul s0 s1;lia
       .rcases (le_or_gt i 0) with s2|s2
        .clear*-eu r0 gp1 we wp s0 s1 s2;lia
        .rcases (le_or_gt (r-w) (-12)) with s3|s3
         .clear*-vn iv r0 wp g16 rmin s0 s3;lia
         .clear*-bn eu cn r0 an0 uo1 loU uord zz0 vh g16 ul s0 s2 s3;lia
      .rcases (le_or_gt A0 0) with s1|s1
       .clear*-ii bn en cn r0 ax1 uo1 ord loU zz vh we g16 ul s0 s1;lia
       .rcases (le_or_gt (w-g) 6) with s2|s2
        .clear*-ii bn en cn r0 uo1 ord loU zz vh g16 ul s0 s1 s2;lia
        .rcases (le_or_gt i 0) with s3|s3
         .rcases (le_or_gt (r-w) (-11)) with s4|s4
          .clear*-en wp g16 s2 s3 s4;lia
          .rcases (le_or_gt A0 1) with s5|s5
           .clear*-ax1 we s2 s4 s5;lia
           .clear*-ii bn en cn ax1 uo1 ord loU zz vh we g16 ul s4 s5;lia
         .rcases (le_or_gt (r-w) (-12)) with s4|s4
          .clear*-vn iv en r0 wp g16 s0 s4;lia
          .clear*-bn en cn r0 ax1 uo1 ord loU zz vh we g16 ul s0 s3 s4;lia
     .have ul:=uu
      clear*-bn en cn an0 ord loD zz vh wp g16 rmin ul;lia
   .have cp:32<=c:=by clear * - ge gr g1;omega
    rcases (le_or_gt U0 3) with s0|s0
    .rcases (le_or_gt G0 2) with s1|s1
     .clear*-bn vn iv en so g0 ax0 an0 loD we wu cp s1;lia
     .clear*-bn vn iv en so an zn g0 an0 uo1 ord loD we gr s0 s1;lia
    .rcases (le_or_gt G1 1) with s1|s1
     .rcases (le_or_gt (u-2*Z0) 8) with s2|s2
      .clear*-bn vn en so g1 an0 ord loU zz zz0 wu gr s0 s1 s2;lia
      .clear*-bn en g1 an0 ord loD zz zz0 vh wu wp gr s1 s2;lia
     .clear*-bn vn iv en so an g0 g1 gd1 an0 loD we wu s1;lia
 .have va:=av vh
  have ve:=ve0 vh
  rcases cs with hw|⟨we,wu,wp,hg⟩
  .rcases pp with ⟨gr,_,_,_,_⟩|⟨kr,nd,vr0,hu,hn,alt⟩|⟨we,wu,wp,_⟩
   .clear*-bn so g0 g1 gd1 an0 loD gp1 vh ve hw gr;lia
   .have vr:=vr0 vh
    have nd:2*N0<=D:=by dsimp only[N0];omega
    have nr:0<=D:=by dsimp only[N0] at nd;omega
    have hdp:8<=r\/2<=D:=by
     dsimp only[N0] at nd
     clear * - alt nd kr ii iv vn kn an gp1
     omega
    rcases alt with ta|ta
    .rcases hdp with dp|dp
     .clear*-bn iv so zn g0 g1 gd1 an0 no1 ord gp1 vh va ve nd hu ta dp;lia
     .clear*-bn iv so zn g0 g1 gd1 an0 no1 ord gp1 vh va ve nd hu vr ta;lia
    .rcases hdp with dp|dp
     .clear*-bn iv so zn g0 g1 gd1 an0 no1 ord gp1 vh ve nd hu ta dp;lia
     .clear*-bn so zn g0 g1 gd1 an0 ord gp1 vh ve hu vr dp;lia
   .clear*-bn iv so g0 g1 gd1 an0 loD gp1 vh va ve hw we;lia
  .rcases hg with g16|⟨ge,gr⟩
   .have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have rmin:11<=r:=by clear * - we wu iv vn an g16;omega
    rcases (show u<=2\/3<=u by omega) with ul|ul
    .rcases (le_or_gt U0 0) with s0|s0
     .clear*-bn iv so cn zn an0 uo1 ord loD gp1 vh va ve we s0;lia
     .clear*-bn iv so cn zn an0 ord loU gp1 vh va ve we ul s0;lia
    .rcases (show u<=3\/4<=u by omega) with uu|uu
     .clear*-ii bn cn an0 uo1 ord loU zz vh va ve we wu g16 ul;lia
     .have ul:=uu
      clear*-ii bn cn an0 ord loD zz vh va ve we wu g16 ul;lia
   .have cp:32<=c:=by clear * - ge gr g1;omega
    rcases (le_or_gt U0 3) with s0|s0
    .clear*-bn iv so zn an0 uo1 ord loD vh va ve we wu cp s0;lia
    .clear*-ii bn so g0 g1 gd1 an0 ord loU loD zz vh va ve we wu s0;lia
theorem uCBA {x:ℕ->ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z<=x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)<=318958000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)<=322680000+1145*x 6)
  (cf:StableGuard63 x z) (e8:uqt x z) (nx:0<=x 20)
  (cases:(upy x/\uo1 x/\url x/\u9W x z)):
  terminalPrices x z:=by
 have Aa:=cf.crossFour68
 have Ab:=cf.short41b
 have c4:=cf.crossFour68
 unfold uqt at e8
 have e8a:=e8.1
 have e8b:=e8.2.1
 have disj:=uAAX row
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0
 unfold terminalSmall.uhV at n1
 unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8
 unfold terminalSmall.uhl at p9
 unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11
 unfold terminalSmall.uhX at p12
 unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14
 unfold terminalSmall.uhi at p15
 unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 unfold sRow qDegree at s
 have r:524288+4*x 6-x 14-x 10-3*(x 4+x 5)<=0:=by linarith only[s,p14,n1]
 have hzt:z<=x 1:=hz.trans p9
 unfold terminalPrices directObjective leadingObjective uhL
 obtain ⟨riii,le,mass,row⟩:=cases
 .unfold upy qDegree uDegree yDegree at riii
  unfold url qDegree uDegree yDegree at mass
  unfold uo1 qDegree uDegree yDegree at le
  by_contra fail
  push Not at fail
  obtain ⟨objD,objL,objE⟩:=fail
  rcases disj with cc | ⟨c,p,bb⟩
  .unfold u9W uwR qDegree uDegree yDegree at row
   rcases row with hrow|⟨j,cap,lo,loAuW,loFit,loCBE⟩|⟨hy,hrow⟩|⟨hy,hrow⟩
   .linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,odd,short39,riii,cc,hrow]
   .obtain ⟨hy,hcap⟩:=cap
    norm_num at lo loAuW loFit loCBE
    linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,s,r,hz,hzt,short39,tight42,riii,le,mass,objD,objL,objE,e8a,e8b,nx,cf.short41b,cf.wr72,cf.highPeak72,cf.short63,cf.shortK9,cf.cross3,cf.cross13,cf.cross15,cf.cross18,cf.crossFour68,cf.nqFour76,cf.cross22,cf.crossFour73,cf.crossEven73,cf.crossEven73x77,cf.crossRear9,cf.crossPlus73,cc,hy,hcap,lo,loAuW,loFit,loCBE]
   .linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,s,r,hz,hzt,short39,tight42,riii,le,mass,objD,objL,objE,e8a,e8b,nx,cf.short41b,cf.wr72,cf.highPeak72,cf.short63,cf.shortK9,cf.cross3,cf.cross13,cf.cross15,cf.cross18,cf.crossFour68,cf.nqFour76,cf.cross22,cf.crossFour73,cf.crossEven73,cf.crossEven73x77,cf.crossRear9,cf.crossPlus73,cc,hy,hrow]
   .linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,s,r,hz,hzt,short39,tight42,riii,le,mass,objD,objL,objE,e8a,e8b,nx,cf.short41b,cf.wr72,cf.highPeak72,cf.short63,cf.shortK9,cf.cross3,cf.cross13,cf.cross15,cf.cross18,cf.crossFour68,cf.nqFour76,cf.cross22,cf.crossFour73,cf.crossEven73,cf.crossEven73x77,cf.crossRear9,cf.crossPlus73,cc,hy,hrow]
  .unfold terminalSmall.umR at c
   unfold terminalSmall.utU at p
   unfold u9W uwR qDegree uDegree yDegree at row
   rcases row with hrow|⟨j,cap,lo,loAuW,loFit,loCBE⟩|⟨hy,hrow⟩|⟨hy,hrow⟩
   .linarith only[n1,n3,p9,p10,p12,p13,p15,p16,p17,riii,c,p,bb,cf.short41b,hrow]
   .obtain ⟨hy,hcap⟩:=cap
    norm_num at lo loAuW loFit loCBE
    linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,s,r,hz,hzt,short39,tight42,riii,le,mass,objD,objL,objE,e8a,e8b,nx,cf.short41b,cf.wr72,cf.highPeak72,cf.short63,cf.shortK9,cf.cross3,cf.cross13,cf.cross15,cf.cross18,cf.crossFour68,cf.nqFour76,cf.cross22,cf.crossFour73,cf.crossEven73,cf.crossEven73x77,cf.crossRear9,cf.crossPlus73,c,p,bb,hy,hcap,lo,loAuW,loFit,loCBE]
   .linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,s,r,hz,hzt,short39,tight42,riii,le,mass,objD,objL,objE,e8a,e8b,nx,cf.short41b,cf.wr72,cf.highPeak72,cf.short63,cf.shortK9,cf.cross3,cf.cross13,cf.cross15,cf.cross18,cf.crossFour68,cf.nqFour76,cf.cross22,cf.crossFour73,cf.crossEven73,cf.crossEven73x77,cf.crossRear9,cf.crossPlus73,c,p,bb,hy,hrow]
   .linarith only[n0,n1,n3,p9,p10,p11,p12,p13,p14,p15,p16,p17,c4,cf.short41b,c,p,bb,hy,hrow]
end ProximityPrize.SubmissionBinaryLower.ucl
