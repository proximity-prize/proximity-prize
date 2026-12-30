import ProximityPrize.SubmissionBinaryLower.Layer74
import ProximityPrize.SubmissionBinaryLower.Root67
import ProximityPrize.SubmissionBinaryLower.PayD53
import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
import ProximityPrize.SubmissionBinaryLower.EvenMid72
import ProximityPrize.SubmissionBinaryLower.TZH4New66
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OG" a:arg b:arg c:arg d:arg e:arg f:arg => (by clear * - a b c d e f;omega)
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
attribute [local irreducible] LY
set_option maxHeartbeats 5000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend (algebraMap K L)
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
section
theorem IeY {kind:ZR} {n:lI} {b c P:ℤ}
  (pr:AIk kind n)
  (s:ugh.YC kind.lowAllowance b kind.threeCredit n.tE
   (2*n.Xq+n.RE) n.RE (n.Np-n.W4))
  (p0:P=8\/16<=P)
  (hg:P∣n.Np)
  (hc:c=n.Np-P*((n.Np/P)%2))
  (hp:P∣2*(n.tE-(2*n.Xq+n.RE)+
   (n.Np-n.W4))):
  ugh.LG2 P kind.lowAllowance b kind.threeCredit n.tE
   (2*n.Xq+n.RE) n.RE (n.Np-n.W4)
   n.leading n.Np c:=by
 obtain ⟨_,_,_,_,_,_,_,_,h3,_⟩:=uod pr
 have split:0<=c/\(n.Np=0\/n.Np=P \/
   (2*P<=n.Np/\2*n.Np<=3*c)):=by
  obtain h|h:=p0
  .have:=pr.Awx
   subst P
   omega
  obtain ⟨cn,hg',hg''⟩:=unj P _ c h pr.Awx hg hc
  exact ⟨cn,hg'.imp_right<| Or.imp_right fun h=>⟨h,(hg'' h).1⟩⟩
 refine ⟨s,pr.BL8,fun h=>(h3 h).2.1,split.1,hp,hg,?_⟩
 rcases split.2 with g0|gp
 .exact Or.inl (ul6 pr g0).2.2.2.1
 have g8:8<=n.Np:=by omega
 by_cases hw:n.Np-n.W4<=2*n.Xq+n.RE+kind.lowAllowance
 .exact Or.inl hw
 obtain ⟨_,_,_,_,main|A0z⟩:=uwK pr g8 (by have:=s.ii;omega)
 .obtain ⟨we,_,wu,_,KX,_⟩:=main
  exact Or.inr ⟨we,wu,KX,gp⟩
 obtain ⟨one,_,ww,_⟩:=A0z
 omega
def uwR (A0 A1 V D0 U F W AA C0 GG:ℤ) (x:ℕ->ℚ) (z cost:ℚ):Prop:=
 V*x 6-A0*(x 4+x 5)+A1*x 5<=D0*(x 10/2)+U*QY x-W*(Nc x-x 14)-
  F*LV x+AA*(x 8-z)+C0*((Nc x-524288)+LV x/4)+cost-GG*Nc x
abbrev u9W (x:ℕ->ℚ) (z:ℚ):Prop:=
 uwR 202568 113359 84205 16375 54000 25000 44250 0 18125 0 x z 0 \/
 (∃j:ℚ,(9170<=LV x/\ 4096*j<=2097152+2131*LV x)/\
   uwR 10000000 (-1053452) 10851970 5807199 2961673 6306616 4192801 1080152 1289202 1114981 x z (7235792*j)) \/
 (17248<=LV x/\ uwR 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 x z
    (2886696*((2097152+265*LV x)/576))) \/
 (33033<=LV x/\ uwR 3205167044 1602654522 1526070290 882150250 374611750 1063414000 471285750 48337000 90631875 229600750 x z 0)
def E1y (data:A.AFC B r) (j:ℕ):Prop:=
 ∀ (x:L) (m:ℤ) {kind:ZR},AIk kind (data.pointNumbers x m) ->
  let n:=data.pointNumbers x m
  ((2^j:ℕ):ℤ)∣2*(n.kU+n.tE-
   (2*n.Xq+n.RE)+(n.Np-n.W4))
section
variable {i b v k r e w a g c D ds db H:ℤ}
structure EHn (i b v k r e w a g c D db ds H:ℤ):Prop where
 base:EOf true i b v k r e w a g c D
 KX:0<=H
 dto:4*ds<=a-a%2
 d0:0<=ds
 bp:0<=db
 charge:db=0 \/(g=0/\ k=a+2*db/\ r=a+db/\ w= -db/\ e=0/\ v=0/\ ds=0)
 one:i=0 ->k=14 ->r=11 ->w=21 ->a=0 ->g=16 ->40<=H
 two:i=0 ->k=14 ->r=12 ->w=22 ->a=2 ->g=16 ->30<=H
theorem OoQ {i b v k r e w a g c D:ℤ}
 (h:EOf true i b v k r e w a g c D):
  0<=17*i-22*v+10*k+5*r-7*w+(a-a%2)+2*c-2*g+16*D:=by
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 have re0:e<=r:=OD rn er eu
 have ng:g<=c+16:=OB hc
 have vc0:v=0\/v=1:=OD ii iv vn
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
 have K2:n-2*N0<=1:=by dsimp only[N0];omega
 have K3:0<=R0:=by dsimp only[R0];omega
 have A6w:8*(u-2*Z0)=k-r+w:=by clear*-ord z0;lia
 have loU:2*U0-u<=D:=by dsimp only[U0];omega
 rw[show a-a%2=2*A0 by dsimp only[A0];omega]
 rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
 .have cz:c=0:=by rw[gz] at hc;simpa using hc
  rcases vc0 with vh|vh
  .rcases le_or_gt 0 w with wn|wn
   .rcases away with aw|aw
    .clear*-bn en so cn r0 an0 K3 gz hw vh aw;lia
    .clear*-bn en kn so cn r0 an0 K3 gz vh aw;lia
   .have wk:=neg wn
    have wn:w<= -1:=by omega
    rcases away with aw|aw
    .clear*-ii en cn r0 an0 K3 gz vh wn wk aw;lia
    .clear*-ii en cn r0 an0 K3 gz vh wn wk aw;lia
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
 have gp1:16<=g:=OC gp gd
 have UB:Z0=0:=by simp[Z0,zz]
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
     .clear*-bn vn iv so an zn g0 g1 gd1 an0 K2 ord gp1 nd hu ta dp;lia
     .clear*-bn vn iv so an zn g0 g1 gd1 an0 K2 ord gp1 hw nd hu ta;lia
    .rcases hdp with dp|dp
     .clear*-bn vn iv so zn g0 g1 gd1 an0 K2 ord gp1 nd hu ta dp;lia
     .clear*-bn vn en so zn g0 g1 gd1 r0 an0 ord K3 hu dp;lia
   .rcases (le_or_gt r 15) with s0|s0
    .clear*-vn iv an gp1 hw we s0;lia
    .clear*-bn so g0 g1 gd1 an0 loD vh hw s0;lia
  .rcases hg with g16|⟨ge,gr⟩
   .have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have CFK:11<=r:=OG we wu iv vn an g16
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
        .clear*-r0 ord zz wp g16 CFK ul s0 s1 s2;lia
        .rcases (le_or_gt (r-w) (-12)) with s3|s3
         .clear*-vn iv r0 wp g16 CFK s0 s3;lia
         .clear*-eu cn r0 an0 uo1 loU A6w UB vh g16 ul s0 s2 s3;lia
       .clear*-ii eu cn r0 an0 uo1 loU A6w UB vh g16 uu s0 s1;lia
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
            .clear*-ii cn uo1 loU A6w UB vh g16 ul s4 s5 s6;lia
            .rcases (le_or_gt A0 2) with s7|s7
             .clear*-ii cn ax1 uo1 loU A6w UB vh we g16 ul s6 s7;lia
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
      clear*-en cn an0 ord loD zz vh wp g16 CFK ul;lia
   .have cp:32<=c:=OD ge gr g1
    rcases (le_or_gt U0 3) with s0|s0
    .rcases (le_or_gt G0 2) with s1|s1
     .clear*-bn vn iv so g0 ax0 an0 loD we wu cp s1;lia
     .clear*-bn vn iv so an zn g0 an0 uo1 ord loD we gr s0 s1;lia
    .rcases (le_or_gt G1 1) with s1|s1
     .rcases (le_or_gt (u-2*Z0) 8) with s2|s2
      .clear*-bn vn so g1 an0 ord loU zz UB wu gr s0 s1 s2;lia
      .clear*-en g1 an0 ord loD zz UB vh wu wp gr s1 s2;lia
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
     .clear*-bn iv so zn g0 g1 gd1 an0 K2 ord gp1 vh va nd hu ta dp;lia
     .clear*-bn iv so zn g0 g1 gd1 an0 K2 ord gp1 vh va nd hu vr ta;lia
    .rcases hdp with dp|dp
     .clear*-bn iv so zn g0 g1 gd1 an0 K2 ord gp1 vh nd hu ta dp;lia
     .clear*-bn so zn g0 g1 gd1 an0 ord vh hu vr dp;lia
   .rcases (le_or_gt (w-g) 0) with s0|s0
    .clear*-ii bn so g0 g1 gd1 an0 loD gp1 vh va we s0;lia
    .clear*-iv vh va hw we s0;lia
  .rcases hg with g16|⟨ge,gr⟩
   .have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have CFK:11<=r:=OG we wu iv vn an g16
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
   .have cp:32<=c:=OD ge gr g1
    rcases (le_or_gt U0 3) with s0|s0
    .rcases (le_or_gt (w-g) 13) with s1|s1
     .clear*-ii bn so an0 loD vh va we wu cp s1;lia
     .clear*-bn iv so zn uo1 ord vh va we wu s0 s1;lia
    .rcases (le_or_gt G1 1) with s1|s1
     .clear*-ii g1 an0 uo0 ord loU zz vh va we wu gr s0 s1;lia
     .clear*-bn iv so g0 g1 gd1 an0 loD vh va we wu s1;lia
theorem Ojl {i b v k r e w a g c D db ds H:ℤ}
 (h:EHn i b v k r e w a g c D db ds H):
  0<=96*i+91*b+56*v+50*k+30*r-46*w+80*e+48*(a-a%2)+21*c-6*g+48*D-104*db-160*ds:=by
 obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=h
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 have re0:e<=r:=OD rn er eu
 have ng:g<=c+16:=OB hc
 have vc0:v=0\/v=1:=OD ii iv vn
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
 have K2:n-2*N0<=1:=by dsimp only[N0];omega
 have K3:0<=R0:=by dsimp only[R0];omega
 have A6w:8*(u-2*Z0)=k-r+w:=by clear*-ord z0;lia
 have loU:2*U0-u<=D:=by dsimp only[U0];omega
 rw[show a-a%2=2*A0 by dsimp only[A0];omega] at dt ⊢
 rcases raw with bz|⟨rg,kk,rr,ww,ee,vv,ss⟩
 swap
 .have dn:0<=D:=OG ord z0 kk rr ww loU
  clear*-ii bi bn an an0 cn hp bp rg kk rr ww ee vv ss dn;lia
 rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
 .have cz:c=0:=by rw[gz] at hc;simpa using hc
  rcases vc0 with vh|vh
  .rcases le_or_gt 0 w with wn|wn
   .rcases away with aw|aw
    .clear*-bn vn en so cn r0 an0 K3 bz dt gz hw aw;lia
    .clear*-bn vn en so cn r0 an0 K3 bz dt gz hw aw;lia
   .have wk:=neg wn
    have wn:w<= -1:=by omega
    rcases away with aw|aw
    .clear*-ii bn vn en cn r0 an0 K3 bz dt gz wn wk aw;lia
    .clear*-ii bn vn en cn r0 an0 K3 bz dt gz wn wk aw;lia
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
 have gp1:16<=g:=OC gp gd
 have UB:Z0=0:=by simp[Z0,zz]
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
     .clear*-bn vn iv en so an zn g0 g1 gd1 an0 K2 ord bz dt gp1 nd hu ta dp;lia
     .clear*-bn vn iv en so an zn g0 g1 gd1 an0 K2 ord bz dt gp1 hw nd hu ta;lia
    .rcases hdp with dp|dp
     .clear*-bn vn iv en so zn g0 g1 gd1 an0 K2 ord bz dt gp1 nd hu ta dp;lia
     .clear*-bn vn en so zn g0 g1 gd1 r0 an0 ord K3 bz dt gp1 hu dp;lia
   .rcases (le_or_gt (r+e) 15) with s0|s0
    .clear*-vn iv en an gp1 hw we s0;lia
    .clear*-bn vn en so g0 g1 gd1 an0 loD bz dt gp1 hw s0;lia
  .rcases hg with g16|⟨ge,gr⟩
   .have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have CFK:11<=r:=OG we wu iv vn an g16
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
        .clear*-r0 wp g16 CFK s0 s1 s2;lia
        .rcases (le_or_gt (r-w) (-12)) with s3|s3
         .clear*-vn iv r0 wp g16 CFK s0 s3;lia
         .clear*-bn vn cn r0 an0 uo1 loU A6w bz dt UB g16 CFK ul s0 s2 s3;lia
       .clear*-ii bn vn cn r0 an0 uo1 loU A6w bz dt UB g16 CFK ul s0 s1;lia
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
      clear*-bn vn en cn an0 ord loD bz dt zz wp g16 CFK ul;lia
   .have cp:32<=c:=OD ge gr g1
    rcases (le_or_gt U0 3) with s0|s0
    .clear*-bn vn iv en so an zn an0 uo1 ord loD bz dt we wu cp s0;lia
    .rcases (le_or_gt G1 1) with s1|s1
     .rcases (le_or_gt (u-2*Z0) 8) with s2|s2
      .clear*-bn vn en so zn an0 ord loU bz dt UB wu gr cp s0 s2;lia
      .clear*-bn vn en g1 an0 ord loD bz dt zz UB wu wp gr s1 s2;lia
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
     .clear*-bn iv so zn g0 g1 gd1 an0 K2 ord bz dt gp1 vh va ve nd hu ta dp;lia
     .clear*-bn iv so zn g0 g1 gd1 an0 K2 ord bz dt gp1 vh va ve nd hu vr ta;lia
    .rcases hdp with dp|dp
     .clear*-bn iv so zn g0 g1 gd1 an0 K2 ord bz dt gp1 vh ve nd hu ta dp;lia
     .clear*-bn so zn g0 g1 gd1 an0 ord bz dt gp1 vh ve hu vr dp;lia
   .clear*-bn iv so g0 g1 gd1 an0 loD bz dt gp1 vh va ve hw we;lia
  .rcases hg with g16|⟨ge,gr⟩
   .have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have CFK:11<=r:=OG we wu iv vn an g16
    rcases (show u<=2\/3<=u by omega) with ul|ul
    .clear*-bn iv so cn zn an0 ord loD bz dt gp1 vh va ve we ul;lia
    .rcases (show u<=3\/4<=u by omega) with uu|uu
     .clear*-ii bn cn an0 uo1 ord loU bz dt zz vh va ve we wu g16 ul;lia
     .have ul:=uu
      clear*-ii bn cn an0 ord loD bz dt zz vh va ve we wu g16 ul;lia
   .have cp:32<=c:=OD ge gr g1
    clear*-ii bn so g0 g1 gd1 an0 loD bz dt vh va ve we wu cp;lia
theorem Ojm {i b v k r e w a g c D db ds H:ℤ}
 (h:EHn i b v k r e w a g c D db ds H):
  0<=1000000*i-655756*v+443544*k+263233*r-335355*w+110551*e+91338*(a-a%2)+113583*c-99764*g+798112*D+7370*H-1485671*db:=by
 obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=h
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 have re0:e<=r:=OD rn er eu
 have ng:g<=c+16:=OB hc
 have vc0:v=0\/v=1:=OD ii iv vn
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
 have K2:n-2*N0<=1:=by dsimp only[N0];omega
 have K3:0<=R0:=by dsimp only[R0];omega
 have A6w:8*(u-2*Z0)=k-r+w:=by clear*-ord z0;lia
 have loU:2*U0-u<=D:=by dsimp only[U0];omega
 rw[show a-a%2=2*A0 by dsimp only[A0];omega] at dt ⊢
 rcases raw with bz|⟨rg,kk,rr,ww,ee,vv,ss⟩
 swap
 .have dn:0<=D:=OG ord z0 kk rr ww loU
  clear*-ii bi bn an an0 cn hp bp rg kk rr ww ee vv ss dn;lia
 rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
 .have cz:c=0:=by rw[gz] at hc;simpa using hc
  rcases vc0 with vh|vh
  .rcases le_or_gt 0 w with wn|wn
   .rcases away with aw|aw
    .clear*-ii bn vn en so cn r0 an0 K3 bz hp gz hw aw;lia
    .clear*-ii bn vn en so cn r0 an0 K3 bz hp gz wn aw;lia
   .have wk:=neg wn
    have wn:w<= -1:=by omega
    rcases away with aw|aw
    .clear*-ii en cn r0 an0 K3 bz hp gz vh wn wk aw;lia
    .clear*-ii en cn r0 an0 K3 bz hp gz vh wn wk aw;lia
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
 have gp1:16<=g:=OC gp gd
 have UB:Z0=0:=by simp[Z0,zz]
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
     .clear*-ii bn vn en so an zn g0 g1 gd1 an0 K2 ord bz hp gp1 nd hu ta dp;lia
     .clear*-ii bn vn en so an zn g0 g1 gd1 an0 K2 ord bz hp gp1 hw nd hu ta;lia
    .rcases hdp with dp|dp
     .clear*-ii bn vn en so zn g0 g1 gd1 an0 K2 ord bz hp gp1 nd hu ta dp;lia
     .clear*-ii bn vn en so zn g0 g1 gd1 r0 an0 ord K3 bz hp gp1 hu dp;lia
   .clear*-ii bn vn en so g0 g1 gd1 ax0 an0 loD bz hp gp1 hw we;lia
  .rcases hg with g16|⟨ge,gr⟩
   .have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have CFK:11<=r:=OG we wu iv vn an g16
    rcases (show u<=2\/3<=u by omega) with ul|ul
    .rcases (le_or_gt r 12) with s0|s0
     .clear*-bn vn iv so an zn ord gp1 we ul s0;lia
     .rcases (le_or_gt U0 0) with s1|s1
      .clear*-ii bn vn en so cn zn ax0 an0 uo1 ord loD bz hp gp1 we s1;lia
      .rcases (le_or_gt (w-g) 3) with s2|s2
       .rcases (le_or_gt R0 6) with s3|s3
        .clear*-ii cn r0 an0 uo0 loU A6w bz hp UB vh g16 s0 s1 s2 s3;lia
        .clear*-ii en cn r0 an0 uo0 ord loU bz hp zz vh g16 s1 s2 s3;lia
       .rcases (le_or_gt R0 6) with s3|s3
        .rcases (le_or_gt i 0) with s4|s4
         .clear*-bn vn eu so zn r0 ord gp1 ul s2 s3 s4;lia
         .rcases (le_or_gt (r-w) (-8)) with s5|s5
          .clear*-bn vn iv so zn ord ul s0 s5;lia
          .clear*-cn r0 an0 uo0 loU A6w bz hp UB vh g16 s0 s1 s3 s4 s5;lia
        .rcases (le_or_gt A0 0) with s4|s4
         .clear*-en r0 ax1 we g16 s2 s3 s4;lia
         .clear*-ii bn vn en so cn zn r0 ord loU bz hp g16 ul s1 s3 s4;lia
    .rcases (show u<=3\/4<=u by omega) with uu|uu
     .rcases (show r=11 \/r=12 \/13<=r by omega) with hr|hr|hr
      .rcases (show a=0 \/1<=a by omega) with ha|ha
       .rcases (show i=0 \/1<=i by omega) with hi|hi
        .have wk:w=21 := by clear * - we g16 ha hr;omega
         have kk:k=14:=OG ord zz ul uu wk hr
         have AFp:=one hi kk hr wk ha g16
         rcases (le_or_gt R0 5) with s0|s0
         .clear*-ii cn r0 an0 uo1 loU A6w bz UB vh we g16 CFK ul ha AFp s0;lia
         .clear*-en r0 hr s0;lia
        .clear*-en cn an0 uo1 loU A6w bz hp UB vh we g16 CFK ul ha hi;lia
       .rcases (le_or_gt R0 5) with s0|s0
        .rcases (le_or_gt i 0) with s1|s1
         .clear*-r0 gp1 we wp hr ha s0 s1;lia
         .rcases (le_or_gt (r-w) (-12)) with s2|s2
          .clear*-vn iv r0 wp g16 CFK s0 s2;lia
          .clear*-cn r0 an0 uo1 loU A6w bz hp UB vh g16 CFK ul s0 s1 s2;lia
        .clear*-en r0 hr s0;lia
      .rcases (show a<=1 \/a=2 \/3<=a by omega) with ha|ha|ha
       .clear*-ii en cn an0 uo1 ord loU bz hp zz vh we g16 ul hr ha;lia
       .rcases (show i=0 \/1<=i by omega) with hi|hi
        .have wk:w=22 := by clear * - we g16 ha hr;omega
         have kk:k=14:=OG ord zz ul uu wk hr
         have AFp:=two hi kk hr wk ha g16
         rcases (le_or_gt A0 0) with s0|s0
         .clear*-ax1 ha s0;lia
         .clear*-ii en cn uo1 loU A6w bz UB vh we g16 ul hr ha AFp s0;lia
        .clear*-en cn ax1 uo1 loU A6w bz hp UB vh we g16 ul hr ha hi;lia
       .rcases (le_or_gt i 0) with s0|s0
        .clear*-en gp1 we wp hr ha s0;lia
        .rcases (le_or_gt (r-w) (-12)) with s1|s1
         .clear*-vn iv en wp g16 hr s1;lia
         .clear*-en cn ax1 uo1 loU A6w bz hp UB vh g16 ul hr ha s0 s1;lia
      .rcases (le_or_gt A0 1) with s0|s0
       .clear*-ii en cn ax1 uo1 ord loU bz hp zz vh we g16 ul hr s0;lia
       .rcases (le_or_gt R0 6) with s1|s1
        .rcases (le_or_gt k 13) with s2|s2
         .clear*-cn r0 ax1 uo1 ord loU bz hp zz vh we wp g16 ul hr s1 s2;lia
         .clear*-ii cn r0 uo1 loU A6w bz hp UB vh g16 uu hr s0 s1 s2;lia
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
      clear*-ii en cn an0 ord loD bz hp zz vh wp g16 CFK ul;lia
   .have cp:32<=c:=OD ge gr g1
    rcases (le_or_gt U0 3) with s0|s0
    .rcases (le_or_gt G0 2) with s1|s1
     .clear*-ii bn vn en so g0 ax0 an0 loD bz hp we wu cp s1;lia
     .clear*-ii bn vn en so an zn g0 an0 uo1 ord loD bz hp we gr s0 s1;lia
    .rcases (le_or_gt G1 1) with s1|s1
     .rcases (le_or_gt (u-2*Z0) 8) with s2|s2
      .clear*-ii bn vn en so zn ax0 an0 ord loU bz hp UB we wu cp s0 s2;lia
      .clear*-ii en g1 an0 ord loD bz hp zz UB vh wu wp gr s1 s2;lia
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
     .clear*-ii bn so zn g0 g1 gd1 an0 K2 ord bz hp gp1 vh va ve nd hu ta dp;lia
     .clear*-ii bn so zn g0 g1 gd1 an0 K2 ord bz hp gp1 vh va ve nd hu vr ta;lia
    .rcases hdp with dp|dp
     .clear*-ii bn so zn g0 g1 gd1 an0 K2 ord bz hp gp1 vh ve nd hu ta dp;lia
     .clear*-ii bn so zn g0 g1 gd1 an0 ord bz hp gp1 vh ve hu vr dp;lia
   .clear*-ii bn so g0 g1 gd1 an0 loD bz hp gp1 vh va ve hw we;lia
  .rcases hg with g16|⟨ge,gr⟩
   .have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have CFK:11<=r:=OG we wu iv vn an g16
    rcases (show u<=2\/3<=u by omega) with ul|ul
    .rcases (le_or_gt U0 0) with s0|s0
     .clear*-ii bn so cn zn an0 uo1 ord loD bz hp gp1 vh va ve we s0;lia
     .clear*-ii bn so cn zn an0 ord loU bz hp gp1 vh va ve we ul s0;lia
    .rcases (show u<=3\/4<=u by omega) with uu|uu
     .clear*-ii cn an0 uo1 ord loU bz hp zz vh va ve we wu g16 ul;lia
     .have ul:=uu
      clear*-ii cn an0 ord loD bz hp zz vh va ve we wu g16 ul;lia
   .have cp:32<=c:=OD ge gr g1
    clear*-ii bn so g0 g1 gd1 an0 loD bz hp vh va ve we wu cp;lia
theorem Ctq (m:EHn i b v k r e w a g c D db ds H):
  11534*v-10000*i<=5818*k+2959*r-4182*w+797*e+1010*(a-a%2)+1273*c-1123*g+8990*D-16800*db-1200*ds:=by
  obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=m
  obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
  have re0:e<=r:=OD rn er eu
  have ng:g<=c+16:=OB hc
  have cd:32∣c:=OC gd hc
  have ax:a-1<=a-a%2:=by omega
  have ay:0<=a-a%2:=by omega
  have vc0:v=0\/v=1:=OD ii iv vn
  simp only[if_true] at fr
  obtain ⟨z,u,n,_,_,zn,_,zd,ord,lo,parts⟩:=fr
  norm_num at parts zd ord
  have loD:-1<=D:=OB lo
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
  .rcases raw with bz|⟨_,kk,rr,ww,ee,vv,ss⟩
   .have od:8*(u-z/8)=k-r+w:=OC ord zd
    clear * - ii bn bi vn iv en eu er re0 rn kn so hp dt d0 bz gz hw neg three away od loD cn
    rcases away with ah|ah<;>rcases le_or_gt k 0 with ak|ak<;>omega
   .clear * - ii hp ay an cn bp kk rr ww ee vv ss gz away
    omega
  have gp1:16<=g:=OC gp gd
  have bz:db=0:=OC raw gp
  have od:8*u=k-r+w:=OC ord zz
  rw[bz,mul_zero,sub_zero]
  have so:4*v-3*i<=2*k-w:=OC so bn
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
    have ta:2*g+a<=w+r+8*(D+1)\/2*g<=r+i+16*(D+1):=OC alt nd
    rcases d2 with dr|dd
    .rcases ta with ta1|ta2
     .clear*-vn iv en an hp dt ay so ng gp1 kr dr ta1;lia
     .clear*-ii vn iv en hp dt ay so ng gp1 kr dr ta2;lia
    .clear*-ii vn en rn hp dt ay so ng gp1 kr dd;lia
   .exact normal (by clear * - wr hw an iv vn;omega)
  rcases hg with g16|⟨ge,cc⟩
  .rcases vc0 with nv|hv
   .rcases UM (r) (10) with z0|z0
    .clear*-vn iv an gp1 we wu z0;lia
    .rcases UM (u) (2) with z1|z1
     .rcases UM (r) (12) with z2|z2
      .clear*-vn iv an so gp1 we od z1 z2;lia
      .rcases uh2 ud (by decide) (0) with z3|z3
       .rcases uh2 erd (by decide) (7) with z4|z4
        .clear*-vn iv eu an so gp1 we od ub z3 z4;lia
        .clear*-vn en dt ay so ng gp1 od lo ub z3 z4;lia
       .rcases uh2 erd (by decide) (6) with z4|z4
        .rcases UM (w-r) (6) with z5|z5
         .clear*-ii eu cn dt ay lo ua od g16 nv z3 z4 z5;lia
         .rcases UM (i) (0) with z6|z6
          .clear*-vn so od z1 z2 z5 z6;lia
          .rcases UM (k) (8) with z7|z7
           .clear*-vn iv so z2 z5 z7;lia
           .clear*-eu cn dt ay od lo g16 nv z1 z3 z4 z6 z7;lia
        .rcases uh2 hd (by decide) (0) with z5|z5
         .clear*-ii en cn dt ax lo ua we od g16 nv z3 z4 z5;lia
         .rcases UM (ds) (0) with z6|z6
          .clear*-vn en cn so od lo g16 z1 z3 z4 z5 z6;lia
          .clear*-vn iv en cn dt ab so gp1 we od lo z1 z3 z6;lia
     .rcases uh2 erd (by decide) (5) with z2|z2
      .rcases UM (a) (0) with z3|z3
       .clear*-ii cn dt ay lo ub we od g16 nv z0 z1 z2 z3;lia
       .rcases UM (i) (0) with z4|z4
        .clear*-eu gp1 we wp z2 z3 z4;lia
        .rcases uh2 hd (by decide) (0) with z5|z5
         .clear*-cn dt ax lo ub we od g16 nv z0 z1 z2 z4 z5;lia
         .clear*-vn iv eu ab gp1 we wp z2 z5;lia
      .rcases uh2 hd (by decide) (0) with z3|z3
       .clear*-ii en dt ax ng lo ub we od g16 nv z1 z2 z3;lia
       .rcases UM (a) (2) with z4|z4
        .rcases UM (ds) (0) with z5|z5
         .clear*-ii en ng lo ub we od g16 nv z1 z2 z3 z4 z5;lia
         .clear*-dt ab z4 z5;lia
        .rcases UM (ds) (0) with z5|z5
         .rcases UM (i) (0) with z6|z6
          .rcases UM (w-r) (10) with z7|z7
           .rcases uh2 erd (by decide) (6) with z8|z8
            .rcases UM (w) (22) with z9|z9
             .clear*-ii ng gp1 we lo ub od nv z1 z3 z4 z5 z8 z9;lia
             .clear*-ii ax ng lo ub we od g16 nv z1 z5 z7 z8 z9;lia
            .clear*-ii en ax ng lo ub we od g16 nv z1 z5 z7 z8;lia
           .clear*-en we wp g16 z4 z6 z7;lia
          .rcases UM (w-r) (11) with z7|z7
           .clear*-en ax ng lo ub we od g16 nv z1 z4 z5 z6 z7;lia
           .clear*-vn iv en wp g16 z2 z7;lia
         .rcases UM (r) (12) with z6|z6
          .clear*-vn iv en dt ab gp1 we wp z5 z6;lia
          .rcases uh2 erd (by decide) (6) with z7|z7
           .rcases UM (a) (4) with z8|z8
            .clear*-ii cn dt lo ub we od g16 nv z1 z5 z6 z7 z8;lia
            .rcases UM (i) (0) with z9|z9
             .clear*-eu gp1 we wp z7 z8 z9;lia
             .rcases UM (w-r) (11) with z10|z10
              .clear*-eu cn dt lo ub od g16 nv z1 z5 z7 z9 z10;lia
              .clear*-vn iv wp g16 z6 z7 z10;lia
           .rcases uh2 hd (by decide) (2) with z8|z8
            .clear*-ii en dt ax ng lo ub we od g16 nv z1 z7 z8;lia
            .rcases UM (ds) (1) with z9|z9
             .rcases UM (w) (24) with z10|z10
              .clear*-ii en ab ng gp1 we lo ub od nv z1 z8 z9 z10;lia
              .rcases UM (i) (0) with z11|z11
               .rcases uh2 erd (by decide) (7) with z12|z12
                .clear*-eu wp g16 z10 z11 z12;lia
                .clear*-ii en ax ng wp lo ub we od g16 nv z1 z9 z12;lia
               .rcases UM (w-r) (11) with z12|z12
                .clear*-en ax ng lo ub we od g16 nv z1 z7 z9 z11 z12;lia
                .clear*-vn iv en wp g16 z7 z12;lia
             .rcases UM (r) (14) with z10|z10
              .clear*-vn iv en dt ab gp1 we wp z9 z10;lia
              .rcases uh2 erd (by decide) (7) with z11|z11
               .clear*-cn dt wp lo ub od g16 nv z1 z9 z10 z11;lia
               .rcases uh2 hd (by decide) (4) with z12|z12
                .clear*-ii en dt ax ng lo ub we od g16 nv z1 z11 z12;lia
                .clear*-en dt ng wp lo ub od g16 nv z1 z11 z12;lia
   .have va:=av hv
    have va2:=va
    rcases UM (u) (2) with z0|z0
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
     .rcases UM (u) (8) with z3|z3
      .clear*-vn en dt ay so wu lo od cc z1 z2 z3;lia
      .clear*-ii eu dt ax wu wp lo ub ve we od cc z2 z3;lia
     .clear*-vn iv en an dt ay so ng we wu lo ub z2;lia
theorem As3 (m:EHn i b v k r e w a g c D db ds H):
  9810*v-10000*i<=5214*k+2799*r-3765*w+511*e+738*(a-a%2)+1158*c-1093*g+8751*D+34*H-16991*db:=by
  obtain ⟨h,hp,dt,d0,bp,raw,one,two⟩:=m
  obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
  have re0:e<=r:=OD rn er eu
  have ng:g<=c+16:=OB hc
  have cd:32∣c:=OC gd hc
  have ax:a-1<=a-a%2:=by omega
  have ay:0<=a-a%2:=by omega
  have vc0:v=0\/v=1:=OD ii iv vn
  simp only[if_true] at fr
  obtain ⟨z,u,n,_,_,zn,_,zd,ord,lo,parts⟩:=fr
  norm_num at parts zd ord
  have loD:-1<=D:=OB lo
  rcases parts with ⟨gz,hw,neg,three,away⟩|⟨gp,zz,ve0,pp⟩
  .rcases raw with bz|⟨_,kk,rr,ww,ee,vv,ss⟩
   .have od:8*(u-z/8)=k-r+w:=OC ord zd
    clear * - ii bn bi vn iv en eu er re0 rn kn so hp dt d0 bz gz hw neg three away od loD cn
    rcases away with ah|ah<;>rcases le_or_gt k 0 with ak|ak<;>omega
   .clear * - ii hp ay an cn bp kk rr ww ee vv ss gz away
    omega
  have gp1:16<=g:=OC gp gd
  have bz:db=0:=OC raw gp
  have od:8*u=k-r+w:=OC ord zz
  rw[bz,mul_zero,sub_zero]
  have so:4*v-3*i<=2*k-w:=OC so bn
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
    have ta:2*g+a<=w+r+8*(D+1)\/2*g<=r+i+16*(D+1):=OC alt nd
    rcases d2 with dr|dd
    .rcases ta with ta1|ta2
     .clear*-vn iv en an hp dt ay so ng gp1 kr dr ta1;lia
     .clear*-ii vn iv en hp dt ay so ng gp1 kr dr ta2;lia
    .clear*-ii vn en rn hp dt ay so ng gp1 kr dd;lia
   .exact normal (by clear * - wr hw an iv vn;omega)
  rcases hg with g16|⟨ge,cc⟩
  .rcases vc0 with nv|hv
   .rcases UM (r) (10) with z0|z0
    .clear*-vn iv an gp1 we wu z0;lia
    .rcases UM (u) (2) with z1|z1
     .rcases UM (r) (12) with z2|z2
      .clear*-vn iv an so gp1 we od z1 z2;lia
      .rcases uh2 ud (by decide) (0) with z3|z3
       .rcases uh2 erd (by decide) (7) with z4|z4
        .clear*-vn iv eu an so gp1 we od ub z3 z4;lia
        .clear*-ii vn en hp ay so ng gp1 od lo ub z3 z4;lia
       .rcases UM (a) (0) with z4|z4
        .rcases uh2 erd (by decide) (6) with z5|z5
         .clear*-ii cn hp ay lo ua we od g16 nv z2 z3 z4 z5;lia
         .clear*-ii en cn hp ay lo ua we od g16 nv z3 z4 z5;lia
        .rcases uh2 erd (by decide) (6) with z5|z5
         .rcases UM (i) (0) with z6|z6
          .clear*-vn eu so gp1 we od z1 z4 z5 z6;lia
          .rcases UM (w-r) (7) with z7|z7
           .clear*-eu cn hp ay lo ua od g16 nv z3 z5 z6 z7;lia
           .clear*-vn iv so od z1 z2 z7;lia
         .rcases uh2 hd (by decide) (0) with z6|z6
          .clear*-ii en cn hp ax lo ua we od g16 nv z3 z5 z6;lia
          .clear*-ii vn en cn hp so od lo g16 z1 z3 z5 z6;lia
     .rcases uh2 erd (by decide) (5) with z2|z2
      .rcases UM (a) (0) with z3|z3
       .rcases UM (u) (3) with z4|z4
        .rcases UM (i) (0) with z5|z5
         .have AFp:30<=H:=by clear * - one two od we g16 an ii iv vn en eu er so z0 z1 z2 z3 z4 z5;omega
          clear*-ii cn ay lo ub we od g16 nv z0 z1 z2 z3 AFp;lia
         .clear*-cn hp ay lo ub we od g16 nv z0 z1 z2 z3 z5;lia
        .clear*-ii cn hp ay lo ub we od g16 nv z0 z2 z3 z4;lia
       .rcases UM (i) (0) with z4|z4
        .clear*-eu gp1 we wp z2 z3 z4;lia
        .rcases uh2 hd (by decide) (0) with z5|z5
         .clear*-cn hp ax lo ub we od g16 nv z0 z1 z2 z4 z5;lia
         .clear*-vn iv eu ab gp1 we wp z2 z5;lia
      .rcases uh2 hd (by decide) (0) with z3|z3
       .clear*-ii en hp ax ng lo ub we od g16 nv z1 z2 z3;lia
       .rcases UM (w) (22) with z4|z4
        .rcases UM (u) (3) with z5|z5
         .rcases UM (w-r) (9) with z6|z6
          .clear*-ii en hp ng gp1 lo ub od nv z1 z3 z4 z6;lia
          .rcases UM (i) (0) with z7|z7
           .have AFp:30<=H:=by clear * - one two od we g16 an ii iv vn en eu er so z0 z1 z2 z3 z4 z5 z6 z7;omega
            clear*-ii en ng gp1 lo ub od nv z1 z2 z3 z4 AFp;lia
           .clear*-en hp ng gp1 lo ub od nv z1 z2 z3 z4 z7;lia
         .clear*-ii en hp ab ng gp1 we lo ub od nv z3 z4 z5;lia
        .rcases UM (i) (0) with z5|z5
         .rcases UM (w-r) (10) with z6|z6
          .rcases uh2 hd (by decide) (1) with z7|z7
           .clear*-ax we g16 z4 z6 z7;lia
           .rcases uh2 erd (by decide) (6) with z8|z8
            .clear*-ii eu hp ng gp1 lo ub od nv z1 z6 z7 z8;lia
            .rcases uh2 hd (by decide) (2) with z9|z9
             .clear*-ii en hp ax ng lo ub we od g16 nv z1 z8 z9;lia
             .rcases uh2 erd (by decide) (7) with z10|z10
              .rcases UM (w) (24) with z11|z11
               .clear*-ii en hp ng gp1 lo ub od nv z1 z8 z9 z11;lia
               .clear*-eu wp g16 z5 z10 z11;lia
              .clear*-ii en hp ax ng wp lo ub we od g16 nv z1 z10;lia
          .clear*-en wp g16 z4 z5 z6;lia
         .rcases UM (w-r) (11) with z6|z6
          .clear*-en hp ax ng lo ub we od g16 nv z1 z2 z5 z6;lia
          .clear*-vn iv en wp g16 z2 z6;lia
   .have va:=av hv
    have va2:=va
    rcases UM (u) (2) with z0|z0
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
     .rcases UM (u) (8) with z3|z3
      .clear*-ii vn en an hp ay so we wu od lo z0 z1 z3;lia
      .clear*-ii en hp ax wu wp lo ub ve we od cc z2 z3;lia
     .clear*-ii vn en an hp ay so ng we wu lo ub z2;lia
end
structure IaQ (x:ℕ->ℚ) (z db δ back:ℚ):Prop where
 top:LV x<=9170
 PI:uwR 10000 0 11534 5818 2959 (-797) 4182 1010 1273 1123 x z (-16800*db-1200*δ)
 FzP:uwR 10000 0 9810 5214 2799 (-511) 3765 738 1158 1093 x z (34*back-16991*db)
 TGK:uwR 17 0 22 10 5 0 7 1 2 2 x z 0
 TGC:uwR 96 (-91) (-56) 50 30 (-80) 46 48 21 6 x z (-104*db-160*δ)
 TGE:uwR 1000000 0 655756 443544 263233 (-110551) 335355 91338 113583 99764 x z (7370*back-1485671*db)
 flare78:uwR 12594303 2403926 10553164 5505962 3138453 (-2070700) 4016432 665358 1263453 1249999 x z (76199*back-18166796*db-7716679*δ)
 extra:
  (LV x<=4500/\
   uwR 157059470456 0 275329741528 73681085305 63983785459 (-15589253852) 83378385151 17491926772 29091899538 0 x z (0*back-0*db-184432632320*δ)/\
   uwR 1544955347800117440890194786775 0 2492233244922202014384310422450 812315270204039148395823074050 433801352257061858796332137175 (-73716579080112758929121600400) 585206919435852774636128511925 112561073129451837384458987575 179049284333833200438216974900 169834711948819105572076774850 x z (4914438605340850595274773360*back-1034269887440470346149046565012*db-1319833201541213766121276811625*δ)) \/
  ∃j:ℚ,4500<=LV x/\ 4096*j<=2097152+2131*LV x/\
   uwR 10000000 (-1053452) 10851970 5807199 2961673 6306616 4192801 1080152 1289202 1114981 x z (7235792*j)/\
   uwR 9178672 4589904 4415204 2397478 1215826 2613304 1715826 386696 517087 465826 x z (2886696*j)/\
   uwR 41777892656867970424 0 73167884274484477912 19590458698527552345 16993483438714686611 17392159557774143844 22187433958340418079 4967662019763612788 7790925779438597202 0 x z (0*back-0*db-50808062696946721280*δ+22133533077675637952*j)/\
   uwR 513200406377687587941652037 0 835041973176773561224145610 272227257742983454238377050 145293728845403326373695755 315974163470322678320327769 196067140404435377519568273 37626839078064824578945899 59953511532943650400379748 56893478208306450648877338 x z (1632017773139839867467952*back-0*db-382284398877998811484207424*δ+344508955031346716172678895*j)
structure Fll (i b v k r e w a g ds:ℤ):Prop where
 src:0<g ->i=1 ->e=1
 pos:0<ds ->v=0/\ 4*ds+ds%2<=a/\ 2*ds+ds%2<=k+i/\
    4*v-3*i+b<=2*k-w-3*ds-ds%2/\ (0<g ->e=i)/\
    (r+i<w ->r<2*g-i ->w<=2*r-5*ds-2*(ds%2)+i)
private theorem K8 {kind:ZR} {n:lI}
    {b c Dd db dt ds:ℤ} (pr:AIk kind n)
    (h:EOf true kind.lowAllowance b kind.threeCredit n.tE
       (2*n.Xq+n.RE) n.RE (n.Np-n.W4)
       n.leading n.Np c Dd)
    (bz:kind=.zero ->b=0) (move:ukf db dt ds kind n):
    Fll kind.lowAllowance b kind.threeCredit n.tE
       (2*n.Xq+n.RE) n.RE (n.Np-n.W4)
       n.leading n.Np ds:=by
 obtain ⟨hr,_,_,_,_,_,ii,_,_,src⟩:=uod pr
 refine ⟨src,?_⟩
 intro dspos
 rcases move with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,_,_,_,raw⟩
 .omega
 .omega
 have so:=raw.so pr b h.1.toYC.bi bz
 refine ⟨raw.three,raw.a,raw.det,by omega,?_,?_⟩
 .intro hg
  have low:=raw.low
  rcases ii with hi|hi
  .exact (pr.EV3 (low.trans hi) hg).trans hi.symm
  .exact (src hg hi).trans hi.symm
 intro hw hs
 have we:n.Np-n.W4=2*n.Np+n.leading-(2*n.Xq+n.RE):=by
  rcases h.1.cases with hl|hh
  .omega
  .exact hh.1
 have ord:n.AI5<=2*n.Xq+n.RE:=by
  have cl:=pr.DZf
  have x:=pr.AmB
  have y:=pr.BFv
  have wf:=pr.tX
  have ff:=pr.A0I
  have is:=pr.A1c
  have aa:=raw.a
  have bb:=raw.b
  clear * - hr ii hs cl x y wf ff is aa bb dspos
  omega
 have sl:=raw.slope
 have wrm:=raw.wrm
 have bb:=raw.b
 have b0:=raw.b0
 have es:=pr.A7M
 have rn:=h.1.toYC.rn
 clear * - rn sl wrm bb b0 es ord dspos hw we hs ii
 omega
private theorem K7 {kind:ZR} {n:lI}
    {b c Dd db dt ds H:ℤ} (pr:AIk kind n)
    (h:EOf true kind.lowAllowance b kind.threeCredit n.tE
       (2*n.Xq+n.RE) n.RE (n.Np-n.W4)
       n.leading n.Np c Dd)
    (db0:0<=db) (ds0:0<=ds) (hp:0<=H)
    (move:ukf db dt ds kind n) (AOE:up7 kind n db dt H):
    EHn kind.lowAllowance b kind.threeCredit n.tE
       (2*n.Xq+n.RE) n.RE (n.Np-n.W4)
       n.leading n.Np c Dd db ds H:=by
 have an:=pr.BL8
 rcases move with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,_,_,_,raw⟩
 .refine ⟨h,hp,by omega,ds0,db0,.inl rfl,?_,?_⟩
  .intro hi hk hr hw ha hg
   have he:=pr.A7M
   have ht:=(AOE.free pr).E1l (by omega) (by omega) (by omega) rfl
   have hv:=h.1.toYC.iv
   have ee:n.RE=1:=by omega
   have vv:kind.threeCredit=0:=by have:=h.1.toYC.vn;have av:=h.1.av;omega
   unfold uct.SH uct.EWC at ht
   rw[hk,hr,hw,ha,ee,hi,vv] at ht
   norm_num at ht
   omega
  .intro hi hk hr hw ha hg
   have he:=pr.A7M
   have ht:=(AOE.free pr).E1l (by omega) (by omega) (by omega) rfl
   have hv:=h.1.toYC.iv
   have ee:n.RE=0:=by omega
   have vv:kind.threeCredit=0:=by have:=h.1.toYC.vn;have av:=h.1.av;omega
   unfold uct.SH uct.EWC at ht
   rw[hk,hr,hw,ha,ee,hi,vv] at ht
   norm_num at ht
   omega
 .obtain ⟨k,r,w,e⟩:=raw.RA pr
  have gz:=raw.noG
  exact ⟨h,hp,by omega,ds0,db0,.inr ⟨gz,by omega,by omega,by omega,e,raw.three,rfl⟩,
   by intros;omega,by intros;omega⟩
 .have af:=raw.a
  have ap:=raw.pos
  exact ⟨h,hp,by omega,ds0,db0,.inl rfl,by intros;omega,by intros;omega⟩
def Hot78 (i v k r e w a ds H:ℤ):Prop:=
 1<=ds \/w<=r+i \/a<=2*r-w+e \/2<=3*e+v-2*i \/40*k-20*w+5*a+40*e-25-21*i<=H
private theorem lit78 {kind:ZR} {n:lI}
    {b c Dd db dt ds H:ℤ} (pr:AIk kind n)
    (h:EOf true kind.lowAllowance b kind.threeCredit n.tE
       (2*n.Xq+n.RE) n.RE (n.Np-n.W4)
       n.leading n.Np c Dd)
    (db0:0<=db) (ds0:0<=ds) (hp:0<=H)
    (move:ukf db dt ds kind n) (AOE:up7 kind n db dt H):
    Hot78 kind.lowAllowance kind.threeCredit n.tE
       (2*n.Xq+n.RE) n.RE (n.Np-n.W4) n.leading ds H:=by
 unfold Hot78
 have ii:=h.1.toYC.ii
 rcases h.1.cases with low|⟨eq,_,_,gz⟩
 .exact .inr (.inl low)
 by_cases low:n.Np-n.W4<=2*n.Xq+n.RE+kind.lowAllowance
 .exact .inr (.inl low)
 have gp:0<n.Np:=by omega
 rcases move with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,raw⟩|⟨rfl,_,_,_,raw⟩
 .have c:=((AOE.free pr).E1l gp (by omega) eq rfl).2.1
  omega
 .have nz:=raw.noG
  omega
 .have pos:=raw.pos
  omega
theorem Pek (data:A.AFC B r) (input:AaX A r)
  (level:((2^4:ℕ):ℤ)=8\/16<=((2^4:ℕ):ℤ))
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (lB:A.WT B=J^(2^4)) (Zm:B.den=e^(2^4))
  (DE3:E1y data 4)
  (f:EL) (fn:f≠0) (hf:rho data=f^8) (K6:Ou f≠0)
  (MG Qw tP:K[X]) (cn:MG≠0) (pn:Qw≠0) (tn:tP≠0) (AT3:um0 data MG Qw tP)
  (A0 A1 V D0 U F W AA C0 GG DD CC BB SS:ℤ) (hD:0<=DD) (hp:0<=CC)
  (hA:0<=A0) (hC:0<=C0)
  (M:ℤ) (cost:ℚ)
  (mb:∀ON:Finset L,(M:ℚ)*ucG.AM7 (A.WT B) (ACN (C A.eta) B.num B.den) ON<=cost)
  (KX:∀ {i b v k t y w a G c Ld db ds H:ℤ},
    EHn i b v k t y w a G c Ld db ds H ->Fll i b v k t y w a G ds ->Hot78 i v k t y w a ds H ->
     V*v-A0*i+A1*b<=D0*k+U*t-W*w-F*y+AA*(a-a%2)+C0*c-GG*G+DD*Ld+CC*H-BB*db-SS*ds+M*(if 0<G then y else 0)):
  uwR A0 A1 V D0 U F W AA C0 GG (SV A B r)
   ((uby.Px (D.gj 2)).natDegree:ℚ)
   (CC*(ujD D MG Qw:ℚ)-BB*MG.natDegree-SS*tP.natDegree+cost):=by
 let db:=ext (KT MG)
 let ds:=ext (KT tP)
 let H:=((2^4:ℕ):ℤ)
 let g:=ext (KT (A.WT B))
 let rv:=ext R
 let k:=ext A.AY2
 let d:=ext (A.AZE B)
 let y:=ext (A.AHp B)
 let ADK:=KT (D.gj 2)
 let K4:=Ou f/f
 let ON:Finset L:=(AAa db ∪ AAa ds) ∪ AAa K4 ∪ (
  ((((AAa g ∪ AAa rv) ∪ (AAa k ∪ AAa d)) ∪
   (AAa y ∪ (uil D ∪ ui8 D))) ∪ AAa (ext ADK)) ∪
   ((D.gj 2).map jK).roots.toFinset)
 have sg:AAa g ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have sr:AAa rv ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have sk:AAa k ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have sd:AAa d ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have sy:AAa y ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have sv:uil D ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have sb:ui8 D ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have sa:AAa (ext ADK) ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 let odd (x:L):=ord x (ext ADK)%2
 have Ar7:(∑ x∈ON,odd x)=((uby.Px (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc ON (by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,ADK]
  rw[ucj];omega
 have Ay7:(∑ x∈ON,ord x (ext ADK))=((D.gj 2).natDegree:ℤ):=by
  rw[yA (ext ADK) ON sa,uec jK ADK (AXR D.ucc)]
  exact AAJ _
 have BXJ (x:L) (_:x∈ON):
   V*udQ D x-A0*oM D x+A1*uem D x<=
    D0*ord x k+U*(2*ord x d+ord x y)-W*(ord x g-ord x rv)-F*ord x y+
    AA*(ord x (ext ADK)-odd x)+C0*uf0 4 J x-GG*ord x g+DD*ord x K4+CC*(uhB D MG Qw x:ℤ)-BB*ord x db-SS*ord x ds+M*(if 0<ord x g then ord x y else 0):=by
  obtain ⟨kind,AGx⟩:=ujT D input.Kw x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.Kw input.ADn x AGx
  obtain ⟨_,ai,av⟩:=AGx.site_values
  let n:=data.pointNumbers x m
  change AIk kind n at pr
  have hg:=uk9 4 J Jn x
  have hz:=uk9 4 e en x
  dsimp only at hg hz
  rw[<-lB] at hg
  rw[<-Zm] at hz
  have AQT:H∣n.Np:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
  have Ab2:H∣n.kU:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
  have hc:uf0 4 J x=n.Np-H*((n.Np/H)%2):=by
   change uf0 4 J x=
    ord x (ext (KT (A.WT B)))-H*(ord x (ext (KT (A.WT B)))/H % 2)
   have hd':((2^4:ℕ):ℤ)∣ord x (ext (KT (A.WT B))):=AQT
   dsimp only[H]
   rw[hg.2.2.1,mul_sub,Int.mul_ediv_cancel' hd']
  have km:H∣2*(n.tE-(2*n.Xq+n.RE)+
    (n.Np-n.W4)):=by
   have h:=DE3 x m pr
   dsimp only at h
   rw[show 2*(n.tE-(2*n.Xq+n.RE)+
    (n.Np-n.W4))=
    2*(n.kU+n.tE-(2*n.Xq+n.RE)+
    (n.Np-n.W4))-2*n.kU by ring]
   exact dvd_sub h (dvd_mul_of_dvd_right Ab2 2)
  rw[ai,av]
  have es:=IeY pr (u6G data input AGx pr) level AQT hc km
  have direct:=data.uso input.p0 input.bn input.qn input.p2 input.q2 input.r2 input.Tn
   input.norm input.width input.Kw input.ADn x AGx MG Qw pr
  have AOE:=data.utH input.p2 input.q2 input.r2 MG Qw x AGx pr input.bn input.qn direct
  have db0:0<=ord x db:=by unfold db;rw[ucj];positivity
  have ds0:0<=ord x ds:=by unfold ds;rw[ucj];positivity
  have st:EOf true kind.lowAllowance (uem D x) kind.threeCredit n.tE
       (2*n.Xq+n.RE) n.RE (n.Np-n.W4)
       n.leading n.Np (uf0 4 J x) (ord x K4):=by
   refine ⟨es,pr.Awx,hc,?_⟩
   rw[<-ai,<-av]
   simp only [if_true]
   exact ⟨_,_,_,T60.DPG false data input 4 3 (by decide) (by decide) (by simp)
    J e Jn en lB Zm f K6 hf x⟩
  have move:=AT3 x m kind AGx pr
  have bz:kind=.zero ->uem D x=0:=by intro ke;subst kind;exact up1 AGx
  exact KX (K7 pr st db0 ds0 (Int.natCast_nonneg _) move AOE) (K8 pr st bz move) (lit78 pr st db0 ds0 (Int.natCast_nonneg _) move AOE)
 have FV0:DD*(∑ x∈ON,ord x K4)<=0:=by
  have su:AAa K4⊆ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
  rw[yA K4 ON su]
  exact mul_nonpos_of_nonneg_of_nonpos hD ((utG fn K6).trans (by decide))
 have sds:AAa ds ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have I7W:Mb ds=tP.natDegree:=by rw[uec jK _ (AXR tn)];exact AAJ _
 have sdb:AAa db ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have I7V:Mb db=MG.natDegree:=by rw[uec jK _ (AXR cn)];exact AAJ _
 have bd:(∑x∈ON,(uhB D MG Qw x:ℤ))<=(ujD D MG Qw:ℤ):=by exact_mod_cast usT D MG Qw ON
 have sum:=Finset.sum_le_sum BXJ
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
  yA g ON sg,yA rv ON sr,yA k ON sk,
  yA d ON sd,yA y ON sy,uo9 D input.Kw ON sv,
  urE D ON sb,Ar7,Ay7,yA db ON sdb,yA ds ON sds,I7W,I7V] at sum
 have low:=mul_le_mul_of_nonneg_left (umP D ON) hA
 have charge:=mul_le_mul_of_nonneg_left (u09 A B 4 J e Jn en df lB Zm ON) hC
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 change Mb g=_ at hg
 change 2*Mb k=_ at hk
 change Mb y=_ at hy
 change Mb rv=_ at hr
 change 2*Mb d=_ at hd
 rw[hg,hy,hr] at sum
 let AwU:ℤ:=∑x∈ON,if 0<ord x g then ord x y else 0
 have RA:(M:ℚ)*AwU<=cost:=mb ON
 have row:
   4*(V*(D.n3:ℤ)-A0*((D.n0+D.n1:ℕ):ℤ)+A1*(D.n1:ℤ))<=
   2*D0*Mb (udG p q r)+
   4*U*(Mb A.P+Mb B.next+(ACN (C A.eta) B.num B.den).natDegree)-
   4*W*(524288+(B.den.natDegree:ℤ)-Mb R)-
   4*F*(ACN (C A.eta) B.num B.den).natDegree+
   4*AA*(((D.gj 2).natDegree:ℤ)-((uby.Px (D.gj 2)).natDegree:ℤ))+
   C0*(4*(B.den.natDegree:ℤ)+(ACN (C A.eta) B.num B.den).natDegree)-4*GG*(524288+(B.den.natDegree:ℤ))+4*(CC*(ujD D MG Qw:ℤ)-BB*MG.natDegree-SS*tP.natDegree)+4*M*AwU:=by
  unfold AwU
  have A:=mul_le_mul_of_nonneg_left bd hp;have B:=congrArg (D0*·) hk;have C:=congrArg (U*·) hd;clear*-sum low charge FV0 A B C;lia
 have K5:=Int.cast_le (R:=ℚ).mpr row
 push_cast at K5
 rw[uqq (A:=A) (B:=B) (r:=r),
  umx (A:=A) (B:=B) (r:=r),
  u5t (A:=A) (B:=B) (r:=r)] at K5
 unfold uwR Nc
 simp only[SV] at K5 ⊢
 push_cast
 linarith only[K5,RA]
theorem SB1 (data:A.AFC B r) (input:AaX A r)
  (level:((2^4:ℕ):ℤ)=8\/16<=((2^4:ℕ):ℤ))
  (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (lB:A.WT B=J^(2^4)) (Zm:B.den=e^(2^4))
  (DE3:E1y data 4)
  (f:EL) (fn:f≠0) (hf:rho data=f^8) (active:Bool) (flag:active=true↔Ou f≠0)
  (A0 A1 V D0 U F W AA C0 GG DD:ℤ) (hD:0<=DD) (off:active=false ->DD=0)
  (hA:0<=A0) (hC:0<=C0)
  (M:ℤ) (cost:ℚ)
  (mb:∀ON:Finset L,(M:ℚ)*ucG.AM7 (A.WT B) (ACN (C A.eta) B.num B.den) ON<=cost)
  (KX:∀ {i b v k t y w a G c Ld:ℤ},
    EOf active i b v k t y w a G c Ld ->
     V*v-A0*i+A1*b<=D0*k+U*t-W*w-F*y+AA*(a-a%2)+C0*c+M*(if 0<G then y else 0)-GG*G+DD*Ld):
  uwR A0 A1 V D0 U F W AA C0 GG (SV A B r)
   ((uby.Px (D.gj 2)).natDegree:ℚ) cost:=by
 let H:=((2^4:ℕ):ℤ)
 let g:=ext (KT (A.WT B))
 let rv:=ext R
 let k:=ext A.AY2
 let d:=ext (A.AZE B)
 let y:=ext (A.AHp B)
 let ADK:=KT (D.gj 2)
 let K4:=Ou f/f
 let ON:Finset L:=AAa K4 ∪ (
  ((((AAa g ∪ AAa rv) ∪ (AAa k ∪ AAa d)) ∪
   (AAa y ∪ (uil D ∪ ui8 D))) ∪ AAa (ext ADK)) ∪
   ((D.gj 2).map jK).roots.toFinset)
 have sg:AAa g ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have sr:AAa rv ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have sk:AAa k ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have sd:AAa d ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have sy:AAa y ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have sv:uil D ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have sb:ui8 D ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 have sa:AAa (ext ADK) ⊆ ON:=by intro x hx;simp only[ON,Finset.mem_union,hx,true_or,or_true]
 let odd (x:L):=ord x (ext ADK)%2
 have Ar7:(∑ x∈ON,odd x)=((uby.Px (D.gj 2)).natDegree:ℤ):=by
  have h:=unq jK (D.gj 2) D.ucc ON (Finset.subset_union_right.trans Finset.subset_union_right)
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,ADK]
  rw[ucj];omega
 have Ay7:(∑ x∈ON,ord x (ext ADK))=((D.gj 2).natDegree:ℤ):=by
  rw[yA (ext ADK) ON sa,uec jK ADK (AXR D.ucc)]
  exact AAJ _
 have BXJ (x:L) (_:x∈ON):
   V*udQ D x-A0*oM D x+A1*uem D x<=
    D0*ord x k+U*(2*ord x d+ord x y)-W*(ord x g-ord x rv)-F*ord x y+
    AA*(ord x (ext ADK)-odd x)+C0*uf0 4 J x+M*(if 0<ord x g then ord x y else 0)-GG*ord x g+DD*ord x K4:=by
  obtain ⟨kind,AGx⟩:=ujT D input.Kw x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.Kw input.ADn x AGx
  obtain ⟨_,ai,av⟩:=AGx.site_values
  let n:=data.pointNumbers x m
  change AIk kind n at pr
  have hg:=uk9 4 J Jn x
  have hz:=uk9 4 e en x
  dsimp only at hg hz
  rw[<-lB] at hg
  rw[<-Zm] at hz
  have AQT:H∣n.Np:=Int.dvd_iff_emod_eq_zero.mpr hg.2.1
  have Ab2:H∣n.kU:=Int.dvd_iff_emod_eq_zero.mpr hz.2.1
  have hc:uf0 4 J x=n.Np-H*((n.Np/H)%2):=by
   change uf0 4 J x=
    ord x (ext (KT (A.WT B)))-H*(ord x (ext (KT (A.WT B)))/H % 2)
   have hd':((2^4:ℕ):ℤ)∣ord x (ext (KT (A.WT B))):=AQT
   dsimp only[H]
   rw[hg.2.2.1,mul_sub,Int.mul_ediv_cancel' hd']
  have km:H∣2*(n.tE-(2*n.Xq+n.RE)+
    (n.Np-n.W4)):=by
   have h:=DE3 x m pr
   dsimp only at h
   rw[show 2*(n.tE-(2*n.Xq+n.RE)+
    (n.Np-n.W4))=
    2*(n.kU+n.tE-(2*n.Xq+n.RE)+
    (n.Np-n.W4))-2*n.kU by ring]
   exact dvd_sub h (dvd_mul_of_dvd_right Ab2 2)
  rw[ai,av]
  have es:=IeY pr (u6G data input AGx pr) level AQT hc km
  refine KX ⟨es,pr.Awx,hc,?_⟩
  split
  .rename_i act
   rw[<-ai,<-av]
   exact ⟨_,_,_,T60.DPG false data input 4 3 (by decide) (by decide) (by simp)
    J e Jn en lB Zm f (flag.mp act) hf x⟩
  .rename_i inactive
   have K9:Ou f=0:=by by_contra ne;exact inactive (flag.mpr ne)
   have fe:=(utr f fn).2.2.2.2.2.1 K9 x
   have hr:=EqF data x m pr
   dsimp only at hr
   rw[hf,Vj x fn] at hr
   push_cast at hr
   change 16∣n.kU at Ab2
   change 8*ord x f=n.kU+n.tE-
    (2*n.Xq+n.RE)+(n.Np-n.W4) at hr
   change 16∣n.tE-(2*n.Xq+n.RE)+(n.Np-n.W4)
   clear * - Ab2 hr fe
   omega
 have FV0:DD*(∑ x∈ON,ord x K4)<=0:=by
  by_cases act:active=true
  .rw[yA K4 ON Finset.subset_union_left]
   exact mul_nonpos_of_nonneg_of_nonpos hD ((utG fn (flag.mp act)).trans (by decide))
  rw[off (Bool.eq_false_iff.mpr act)]
  simp
 have sum:=Finset.sum_le_sum BXJ
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,<-Finset.mul_sum,
  yA g ON sg,yA rv ON sr,yA k ON sk,
  yA d ON sd,yA y ON sy,uo9 D input.Kw ON sv,
  urE D ON sb,Ar7,Ay7] at sum
 have low:=mul_le_mul_of_nonneg_left (umP D ON) hA
 have charge:=mul_le_mul_of_nonneg_left (u09 A B 4 J e Jn en df lB Zm ON) hC
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 change Mb g=_ at hg
 change 2*Mb k=_ at hk
 change Mb y=_ at hy
 change Mb rv=_ at hr
 change 2*Mb d=_ at hd
 rw[hg,hy,hr] at sum
 let AwU:ℤ:=∑x∈ON,if 0<ord x g then ord x y else 0
 have RA:(M:ℚ)*AwU<=cost:=mb ON
 have row:
   4*(V*(D.n3:ℤ)-A0*((D.n0+D.n1:ℕ):ℤ)+A1*(D.n1:ℤ))<=
   2*D0*Mb (udG p q r)+
   4*U*(Mb A.P+Mb B.next+(ACN (C A.eta) B.num B.den).natDegree)-
   4*W*(524288+(B.den.natDegree:ℤ)-Mb R)-
   4*F*(ACN (C A.eta) B.num B.den).natDegree+
   4*AA*(((D.gj 2).natDegree:ℤ)-((uby.Px (D.gj 2)).natDegree:ℤ))+
   C0*(4*(B.den.natDegree:ℤ)+(ACN (C A.eta) B.num B.den).natDegree)+4*M*AwU-4*GG*(524288+(B.den.natDegree:ℤ)):=by
  unfold AwU
  have A:=congrArg (D0*·) hk;have B:=congrArg (U*·) hd;clear*-sum low charge FV0 A B;lia
 have K5:=Int.cast_le (R:=ℚ).mpr row
 push_cast at K5
 rw[uqq (A:=A) (B:=B) (r:=r),
  umx (A:=A) (B:=B) (r:=r),
  u5t (A:=A) (B:=B) (r:=r)] at K5
 unfold uwR Nc
 simp only[SV] at K5 ⊢
 push_cast
 linarith only[K5,RA]
end
end ProximityPrize.SubmissionBinaryLower.ucl
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table ube
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
theorem LHf {i b v k r e w a g c D:ℤ}
 (h:EOf true i b v k r e w a g c D):
  10851970*v-10000000*i-1053452*b<=5807199*k+2961673*r-4192801*w-6306616*e+
   1080152*(a-a%2)+1289202*c+7235792*(if 0<g then e else 0)-1114981*g+8919848*D:=by
 obtain ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,km,gd,cs⟩,gn,hc,fr⟩:=h
 have re0:e<=r:=OD rn er eu
 have ng:g<=c+16:=OB hc
 have vc0:v=0\/v=1:=OD ii iv vn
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
 have K2:n-2*N0<=1:=by dsimp only[N0];omega
 have K3:0<=R0:=by dsimp only[R0];omega
 have A6w:8*(u-2*Z0)=k-r+w:=by clear*-ord z0;lia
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
         .clear*-bn vn so cn r0 an0 K3 A6w gz aw s2 s3 s4;lia
        .rcases (le_or_gt (r-w) (-1)) with s4|s4
         .clear*-bn vn iv so cn z0 r0 an0 ord K3 gz aw s0 s4;lia
         .rcases (le_or_gt (u-2*Z0) (-1)) with s5|s5
          .clear*-bn eu kn so cn z0 an0 ord gz vh aw s5;lia
          .clear*-bn eu so cn an0 A6w gz vh aw s3 s4 s5;lia
       .clear*-ii bn eu so cn z0 an0 ord gz vh aw s0 s2;lia
     .clear*-bn eu so cn z0 an0 ord loD gz hw vh s0;lia
    .rcases (le_or_gt (u-2*Z0) (-1)) with s0|s0
     .clear*-bn eu kn so cn z0 an0 ord loD gz vh s0;lia
     .rcases (le_or_gt U0 (-1)) with s1|s1
      .clear*-zn z0 uo1 s0 s1;lia
      .rcases (le_or_gt (r-w) 0) with s2|s2
       .rcases (le_or_gt i 0) with s3|s3
        .rcases (le_or_gt (u-2*Z0) 0) with s4|s4
         .clear*-bn vn so cn z0 r0 an0 ord K3 gz aw s2 s3 s4;lia
         .clear*-bn eu so cn z0 an0 ord gz hw vh aw s4;lia
        .rcases (le_or_gt k (-1)) with s4|s4
         .clear*-bn vn iv so cn z0 r0 an0 ord K3 gz aw s0 s4;lia
         .rcases (le_or_gt (u-2*Z0) 0) with s5|s5
          .clear*-bn eu so cn z0 an0 ord gz vh aw s3 s4 s5;lia
          .clear*-bn eu so cn z0 an0 ord gz hw vh aw s5;lia
       .clear*-ii bn eu so cn z0 an0 ord gz vh aw s0 s2;lia
   .have wk:=neg wn
    have wn:w<= -1:=by omega
    rcases away with aw|aw
    .clear*-ii bn eu cn r0 an0 K3 gz vh wn wk aw;lia
    .clear*-ii bn eu cn r0 an0 K3 gz vh wn wk aw;lia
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
 have gp1:16<=g:=OC gp gd
 have UB:Z0=0:=by simp[Z0,zz]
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
     .clear*-bn vn iv en so an zn g0 g1 gd1 an0 K2 ord gp1 nd hu ta dp;lia
     .clear*-bn vn iv en so an zn g0 g1 gd1 an0 K2 ord gp1 hw nd hu ta;lia
    .rcases hdp with dp|dp
     .clear*-bn vn iv en so zn g0 g1 gd1 an0 K2 ord gp1 nd hu ta dp;lia
     .clear*-bn vn en so zn g0 g1 gd1 r0 an0 ord K3 gp1 hu dp;lia
   .rcases (le_or_gt r 15) with s0|s0
    .clear*-vn iv an gp1 hw we s0;lia
    .clear*-bn vn en so g0 g1 gd1 an0 loD gp1 hw s0;lia
  .rcases hg with g16|⟨ge,gr⟩
   .have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have CFK:11<=r:=OG we wu iv vn an g16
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
        .clear*-ii bn eu cn r0 an0 loU A6w UB vh g16 ul s1 s2 s3;lia
       .rcases (le_or_gt A0 0) with s3|s3
        .clear*-ii bn en cn r0 ax1 uo0 ord loU zz vh we g16 s1 s2 s3;lia
        .clear*-bn vn en so cn zn r0 ord loU g16 ul s1 s2 s3;lia
    .rcases (show u<=3\/4<=u by omega) with uu|uu
     .rcases (le_or_gt R0 5) with s0|s0
      .rcases (le_or_gt a 0) with s1|s1
       .clear*-ii bn cn r0 an0 uo1 loU A6w UB vh we g16 CFK ul s0 s1;lia
       .rcases (le_or_gt i 0) with s2|s2
        .clear*-eu r0 gp1 we wp s0 s1 s2;lia
        .rcases (le_or_gt (r-w) (-12)) with s3|s3
         .clear*-vn iv r0 wp g16 CFK s0 s3;lia
         .clear*-bn eu cn r0 an0 uo1 loU A6w UB vh g16 ul s0 s2 s3;lia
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
      clear*-bn en cn an0 ord loD zz vh wp g16 CFK ul;lia
   .have cp:32<=c:=OD ge gr g1
    rcases (le_or_gt U0 3) with s0|s0
    .rcases (le_or_gt G0 2) with s1|s1
     .clear*-bn vn iv en so g0 ax0 an0 loD we wu cp s1;lia
     .clear*-bn vn iv en so an zn g0 an0 uo1 ord loD we gr s0 s1;lia
    .rcases (le_or_gt G1 1) with s1|s1
     .rcases (le_or_gt (u-2*Z0) 8) with s2|s2
      .clear*-bn vn en so g1 an0 ord loU zz UB wu gr s0 s1 s2;lia
      .clear*-bn en g1 an0 ord loD zz UB vh wu wp gr s1 s2;lia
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
     .clear*-bn iv so zn g0 g1 gd1 an0 K2 ord gp1 vh va ve nd hu ta dp;lia
     .clear*-bn iv so zn g0 g1 gd1 an0 K2 ord gp1 vh va ve nd hu vr ta;lia
    .rcases hdp with dp|dp
     .clear*-bn iv so zn g0 g1 gd1 an0 K2 ord gp1 vh ve nd hu ta dp;lia
     .clear*-bn so zn g0 g1 gd1 an0 ord gp1 vh ve hu vr dp;lia
   .clear*-bn iv so g0 g1 gd1 an0 loD gp1 vh va ve hw we;lia
  .rcases hg with g16|⟨ge,gr⟩
   .have cz:c=0:=by rw[g16] at hc;norm_num at hc;exact hc
    have gu:G0=1:=by simp[G0,g16]
    have gv:G1=0:=by simp[G1,gu]
    have CFK:11<=r:=OG we wu iv vn an g16
    rcases (show u<=2\/3<=u by omega) with ul|ul
    .rcases (le_or_gt U0 0) with s0|s0
     .clear*-bn iv so cn zn an0 uo1 ord loD gp1 vh va ve we s0;lia
     .clear*-bn iv so cn zn an0 ord loU gp1 vh va ve we ul s0;lia
    .rcases (show u<=3\/4<=u by omega) with uu|uu
     .clear*-ii bn cn an0 uo1 ord loU zz vh va ve we wu g16 ul;lia
     .have ul:=uu
      clear*-ii bn cn an0 ord loD zz vh va ve we wu g16 ul;lia
   .have cp:32<=c:=OD ge gr g1
    rcases (le_or_gt U0 3) with s0|s0
    .clear*-bn iv so zn an0 uo1 ord loD vh va ve we wu cp s0;lia
    .clear*-ii bn so g0 g1 gd1 an0 ord loU loD zz vh va ve we wu s0;lia
theorem SB3 {x:ℕ->ℚ} {z j:ℚ} (row:DD2 x) (le:uo1 x)
 (AMo:1000000*x 1+2294668*x 4+1147192*x 5-1103801*x 6-96674*z<287576000000)
 (AEZ:1000000*x 1+2277384*x 4+1138549*x 5-1095446*x 6-99008*z<286831205220)
 (AOL:1000000*x 1+2308008*x 4+1153875*x 5-1087569*x 6-89769*z<289807212049)
 (APS:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<283796000000)
 (B6i:uwR 10000000 (-1053452) 10851970 5807199 2961673 6306616 4192801 1080152 1289202 1114981 x z (7235792*j))
 (Aa9:(9170<=LV x/\ 4096*j<=2097152+2131*LV x)):False:=by
 have AYr:=FWk row
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0
 unfold terminalSmall.uhV at n1
 unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8
 unfold terminalSmall.uhl at p9
 unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns
 unfold terminalSmall.uhX at Tb
 unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY
 unfold terminalSmall.uhi at NI
 unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 unfold uwR Nc QY LV at B6i
 norm_num at B6i
 unfold uo1 Nc QY LV at le
 unfold LV at Aa9
 obtain ⟨lo,Kw⟩:=Aa9
 rcases AYr with cc | ⟨c,p,bb⟩
 .linarith only[le,AOL,APS,n0,n3,p9,Nh,Ns,PE,NI,Ox,Oa,odd,B6i,lo,Kw,cc]
 .unfold terminalSmall.umR at c
  unfold terminalSmall.utU at p
  linarith only[le,AOL,APS,n0,n3,p9,Ns,PE,Ox,Oa,odd,B6i,lo,Kw,c,p,bb]
theorem SBz {x:ℕ->ℚ} {z:ℚ} (row:DD2 x)
  (hz:z<=x 8)
  (Ac6:1000*x 1+1300*(2*x 4+x 5)<=318958000+1197*x 6)
  (Rl:1000*x 1+1317*(x 4+x 5)<=322680000+1145*x 6)
  (cf:AMn x z) (e8:uqt x z) (nx:0<=x 20)
  (cases:(upy x/\uo1 x/\url x/\u9W x z)):
  C5x x z:=by
 have Aa:=cf.AMo
 have Ab:=cf.AAk
 have skip (j:ℚ):=SB3 (j:=j) row cases.2.1 cf.AMo cf.AEZ cf.AOL cf.APS
 have c4:=cf.AMo
 unfold uqt at e8
 have AYr:=FWk row
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0
 unfold terminalSmall.uhV at n1
 unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8
 unfold terminalSmall.uhl at p9
 unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns
 unfold terminalSmall.uhX at Tb
 unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY
 unfold terminalSmall.uhi at NI
 unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 unfold Azt Nc at s
 have r:524288+4*x 6-x 14-x 10-3*(x 4+x 5)<=0:=by linarith only[s,OY,n1]
 have hzt:z<=x 1:=hz.trans p9
 unfold C5x A0H A0G uhL
 obtain ⟨FWI,le,mass,row⟩:=cases
 .unfold upy Nc QY LV at FWI
  unfold url Nc QY LV at mass
  unfold uo1 Nc QY LV at le
  by_contra fail
  push Not at fail
  obtain ⟨objD,objL,objE⟩:=fail
  rcases AYr with cc | ⟨c,p,bb⟩
  .unfold u9W uwR Nc QY LV at row
   rcases row with B6i|⟨j,Kw,lo⟩|⟨hy,B6i⟩|⟨hy,B6i⟩
   .linarith only[n0,n1,n3,p9,Nh,Ns,PE,NI,Ox,odd,Ac6,FWI,cc,B6i]
   .exact skip j lo Kw
   .linarith only[cf.AMw,n3,p9,Nh,Ns,PE,NI,Ox,Oa,odd,hzt,mass,objE,cc,hy,B6i]
   .linarith only[cf.AMw,cf.BQn,cf.AfW,Ab,n0,n1,n3,p8,p9,Nh,Ns,PE,OY,NI,Ox,Oa,cc,hy,B6i]
  .unfold terminalSmall.umR at c
   unfold terminalSmall.utU at p
   unfold u9W uwR Nc QY LV at row
   rcases row with B6i|⟨j,Kw,lo⟩|⟨hy,B6i⟩|⟨hy,B6i⟩
   .linarith only[n1,n3,p9,Nh,Tb,PE,NI,Ox,Oa,FWI,c,p,bb,cf.AAk,B6i]
   .exact skip j lo Kw
   .linarith only[cf.AMw,n3,p9,Ns,PE,Ox,Oa,odd,hzt,mass,objE,c,p,bb,hy,B6i]
   .linarith only[n0,n1,n3,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,c4,cf.AAk,c,p,bb,hy,B6i]
end ProximityPrize.SubmissionBinaryLower.ucl
