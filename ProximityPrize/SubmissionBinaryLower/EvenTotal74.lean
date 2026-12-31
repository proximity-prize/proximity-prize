import ProximityPrize.SubmissionBinaryLower.ThinSite69
import ProximityPrize.SubmissionBinaryLower.EvenRows74
import ProximityPrize.SubmissionBinaryLower.EvenSite74
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ube ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN}{s:ubh D}{p q r:K[X]}{R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open BetaKernel.Table
structure EvenLine74 where
 b:ℤ
 v:ℤ
 k:ℤ
 r:ℤ
 e:ℤ
 w:ℤ
 c:ℤ
 j:ℤ
 g:ℤ
 f:ℤ
 t:ℤ
 h:ℤ
def EvenLine74.val(d:EvenLine74)(i b v k r e w c j G f t h:ℤ):ℤ:=
 100000000*i+d.b*b+d.v*v+d.k*k+d.r*r+d.e*e+d.w*w+d.c*c+d.j*j+d.g*G+d.f*f+d.t*t+d.h*h
def EvenLine74.total(d:EvenLine74)(R₀ z K₀ U y low b v a j c f t₂:ℚ):ℚ:=
 200000000*low+2*d.b*b+2*d.v*v+d.k*K₀+2*d.r*U+2*d.e*y+2*d.w*(524288+z-R₀)+
 2*d.c*c+2*d.j*j+2*d.g*(524288+z)+2*d.f*f+d.t*t₂+d.h*a
def EvenLine74.eligible(d:EvenLine74)(flat:Bool):Prop:=
 if flat then d=⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ else
  0<=d.t/\(
  if d.r=11669680 then d=⟨-65205425,-50792810,13726885,11669680,-23608695,-9881894,4489085,44576268,-10121806,10121814,10121817,-11909560⟩ else
  if d.r=12209019 then d=⟨-63932219,-50832651,16247297,12209019,-29226210,-12978998,4960598,44144004,-7458862,7458870,7458873,-6688851⟩ else
  if d.r=13895713 then d=⟨-61816237,-49845752,20243904,13895713,-38183558,-17939739,5783968,46271734,-4044052,4044060,4044063,5⟩ else
  if d.r=13911419 then d=⟨-61638710,-49660227,20360844,13911419,-38361085,-18000327,5817380,46539025,-4088934,4088942,4088945,5⟩ else
  if d.r=13862720 then d=⟨-57025491,-49655542,20223781,13862720,-38132815,-17909119,5778219,46225739,-4046426,4046434,4046437,5⟩ else
  if d.r=31280000 then d=⟨-66640000,-166640000,52080000,31280000,55760000,-47920000,12480000,-5760000,0,0,0,0⟩ else
  if d.r=16000000 then d=⟨0,0,16000000,16000000,-32000000,-20000000,4000000,-88000000,4000000,0,0,72000000⟩ else
  if d.r=21500000 then d=⟨-41250000,-76000000,31250000,21500000,-58750000,-27500000,8250000,58750000,-6000000,6000000,6000000,0⟩ else
  if d.r=25750000 then d=⟨-21750000,-115000000,32000000,25750000,-53750000,-21750000,8500000,55500000,-22500000,22500000,22500000,-26500000⟩ else
  d=⟨-41852423,-73778485,30609576,18914689,-9897803,-22842762,6800069,0,-10492696,10590105,10590105,-13776892⟩ \/
  d=⟨-54475607,-88502303,32246323,18460210,6443582,-19576194,6786479,0,-18236899,18306049,18306049,-24351248⟩ \/
  d=⟨-56564734,100000000,44693814,26816288,-24520084,-34081441,7161387,-1245188,-10197310,10404842,10404842,-20809684⟩ \/
  d=⟨-48680213,-51524029,28583737,16544327,-5464633,-20516770,6511679,0,-10506138,10572848,10572848,-11700076⟩ \/
  d=⟨-49922026,-65455925,30137944,17252157,-8740360,-22102794,6493428,0,-9592586,9649489,9649489,-11859514⟩ \/
  d=⟨-51768206,-64728014,29585629,17102110,-7497531,-21547848,6517487,0,-10079672,10099577,10099577,-10653042⟩ \/
  d=⟨-69018393,-44923180,12344199,10117405,-20912516,-8568324,6701436,20912519,-8519910,8519916,8519918,-10068987⟩ \/
  d=⟨-88854999,-25572708,7840745,5078427,-12579181,-4738443,5035925,19793090,-5439642,5439648,5439650,-5779622⟩ \/
  d=⟨0,0,0,0,0,0,0,0,0,100000000,0,0⟩ \/
  d=⟨-26291000,-103499000,31976000,24806000,-56081000,-24108000,8364000,56082000,-16925000,16927000,16927000,-17623000⟩)
private theorem flatPrice76{i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ}
 (p:HullFlat74 i b v k r e w a c j G f t q aa gg ff d tt u z):
 0<=50*i-48*b+11*k+13*r-13*w+2*c-24*t:=by
 obtain⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,
  h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,hvt,hbr⟩:=p
 have cn:0<=c:=by omega
 have an:0<=aa:=by omega
 have dn:0<=d:=by omega
 have tn:0<=tt:=by omega
 have gn:0<=gg:=by omega
 have zn:0<=z:=by omega
 have t0:0<=t:=by omega
 have t1:t<=1:=by omega
 rcases hbr with zz|ll|hh
 ·obtain⟨⟨a0,a1,a2,a3,a4,a5,a6,a7⟩,_,_,_⟩:=zz
  have cz:c<=0:=by omega
  have ez:gg<=0:=by omega
  have gz:z<=0:=by omega
  rcases(le_or_gt q 0) with s0|s0
  ·rcases(le_or_gt (r-w) (-1)) with s1|s1
   ·linarith only[h3,h4,h6,h11,h21,cn,t1,s0,s1]
   ·rcases(le_or_gt q (-1)) with s2|s2
    ·linarith only[h2,h3,h4,h5,h21,cn,t1,s2]
    ·rcases(le_or_gt u 0) with s3|s3
     ·rcases(le_or_gt (k+w) 0) with s4|s4
      ·linarith only[h2,h10,h20,h31,h35,cn,an,s1,s2,s3,s4]
      ·rcases(le_or_gt i 0) with s5|s5
       ·rcases(le_or_gt (r-w) 0) with s6|s6
        ·linarith only[h1,h3,h11,h21,s0,s4,s5,s6]
        ·linarith only[h0,h2,h20,cn,t1,s2,s6]
       ·rcases(le_or_gt aa 0) with s6|s6
        ·rcases(le_or_gt u (-1)) with s7|s7
         ·rcases(le_or_gt w 1) with s8|s8
          ·linarith only[h2,h20,h31,h35,cn,an,s2,s5,s7,s8]
          ·linarith only[h3,h4,h19,a4,s6,s8]
         ·linarith only[h2,h19,h21,h30,h35,cn,s0,s4,s5,s6,s7]
        ·rcases(le_or_gt (k+w) 1) with s7|s7
         ·linarith only[h2,h20,h31,h35,cn,s1,s2,s3,s5,s6,s7]
         ·rcases(le_or_gt aa 1) with s8|s8
          ·rcases(le_or_gt u (-1)) with s9|s9
           ·rcases(le_or_gt w 2) with s10|s10
            ·linarith only[h2,h20,h31,h35,cn,s2,s5,s6,s9,s10]
            ·linarith only[h3,h4,h19,a4,s8,s10]
           ·linarith only[h2,h19,h21,h30,h35,cn,s0,s5,s7,s8,s9]
          ·rcases(le_or_gt (r-w) 0) with s9|s9
           ·linarith only[h3,h4,h11,h21,h31,h35,cn,s0,s3,s8,s9]
           ·linarith only[h2,h20,cn,t1,s2,s5,s9]
     ·rcases(le_or_gt aa 0) with s4|s4
      ·linarith only[h0,h2,h6,h20,h30,h34,cn,t1,s2,s3,s4]
      ·rcases(le_or_gt (k+w) 0) with s5|s5
       ·linarith only[h2,h3,h4,h14,h20,h28,h30,h35,cn,dn,s2,s3,s4,s5]
       ·rcases(le_or_gt aa 1) with s6|s6
        ·linarith only[h2,h14,h21,h28,h30,h34,cn,dn,t1,s0,s3,s5,s6]
        ·rcases(le_or_gt ff 0) with s7|s7
         ·linarith only[h8,h14,h18,h23,a5,s6,s7]
         ·rcases(le_or_gt aa 2) with s8|s8
          ·linarith only[h2,h7,h14,h20,h22,h28,h30,h34,cn,dn,t1,s2,s3,s7,s8]
          ·rcases(le_or_gt (r-w) 0) with s9|s9
           ·linarith only[h3,h4,h11,h14,h21,h28,h35,cn,dn,s0,s8,s9]
           ·linarith only[h2,h3,h11,h13,h14,h20,h35,cn,t1,s2,s8,s9]
  ·linarith only[h2,h3,h4,h20,cn,t1,a6,s0]
 ·obtain⟨a0,a1,a2,a3,a4⟩:=ll
  rcases(le_or_gt q 0) with s0|s0
  ·rcases(le_or_gt (r-w) (-1)) with s1|s1
   ·linarith only[h3,h4,h6,h11,h17,h21,t1,a0,s0,s1]
   ·rcases(le_or_gt q (-1)) with s2|s2
    ·linarith only[h2,h3,h4,h5,h17,h21,t1,a0,s2]
    ·rcases(le_or_gt ff (-1)) with s3|s3
     ·linarith only[h2,h3,h4,h8,h14,h17,h20,h23,h35,an,a0,s1,s2,s3]
     ·rcases(le_or_gt u 0) with s4|s4
      ·rcases(le_or_gt (k+w) 0) with s5|s5
       ·linarith only[h2,h3,h11,h17,h20,h22,h28,h31,h35,an,dn,a0,a3,s2,s3,s4,s5]
       ·rcases(le_or_gt i 0) with s6|s6
        ·rcases(le_or_gt (r-w) 0) with s7|s7
         ·linarith only[h1,h3,h11,h21,s0,s5,s6,s7]
         ·linarith only[h0,h2,h17,h20,t1,a0,s2,s7]
        ·rcases(le_or_gt u (-1)) with s7|s7
         ·rcases(le_or_gt (k+w) 1) with s8|s8
          ·linarith only[h2,h17,h20,h31,h35,an,a0,s1,s2,s6,s7,s8]
          ·rcases(le_or_gt ff 0) with s9|s9
           ·rcases(le_or_gt tt 0) with s10|s10
            ·linarith only[h8,h21,h23,h33,s0,s8,s9,s10]
            ·linarith only[h2,h3,h4,h11,h17,h21,h22,h32,t1,a0,a3,s0,s3,s10]
           ·rcases(le_or_gt (r-w) 0) with s10|s10
            ·linarith only[h3,h4,h11,h17,h21,h22,h28,dn,t1,a0,a3,s0,s9,s10]
            ·linarith only[h2,h17,h20,t1,a0,s2,s6,s10]
         ·rcases(le_or_gt aa 0) with s8|s8
          ·linarith only[h2,h3,h17,h19,h20,h22,h28,h30,h35,dn,a0,a3,s2,s3,s6,s7,s8]
          ·rcases(le_or_gt tt 0) with s9|s9
           ·rcases(le_or_gt ff 0) with s10|s10
            ·linarith only[h2,h8,h17,h23,h31,h33,h35,a0,s1,s4,s5,s6,s8,s9,s10]
            ·rcases(le_or_gt (r-w) 0) with s11|s11
             ·linarith only[h3,h4,h11,h17,h21,h22,h28,dn,t1,a0,a3,s0,s10,s11]
             ·linarith only[h2,h17,h20,t1,a0,s2,s6,s11]
           ·linarith only[h2,h3,h4,h14,h17,h20,h30,h32,t1,a0,s2,s7,s9]
      ·rcases(le_or_gt aa 1) with s5|s5
       ·rcases(le_or_gt (r-w) 0) with s6|s6
        ·linarith only[h3,h13,h14,h19,h22,h30,a3,s3,s4,s5,s6]
        ·linarith only[h2,h14,h17,h20,h28,h30,dn,t1,a0,s2,s4,s6]
       ·rcases(le_or_gt ff 0) with s6|s6
        ·linarith only[h2,h3,h4,h8,h14,h17,h20,h23,h28,h30,h35,dn,a0,s2,s4,s5,s6]
        ·rcases(le_or_gt (r-w) 0) with s7|s7
         ·linarith only[h3,h4,h11,h17,h21,h22,h28,dn,t1,a0,a3,s0,s6,s7]
         ·linarith only[h0,h2,h17,h20,t1,a0,s2,s7]
  ·linarith only[h2,h3,h4,h17,h20,t1,a0,a4,s0]
 ·obtain⟨a0,a1,a2,a3,a4,a5,a6,a7,a8⟩:=hh
  rcases(le_or_gt q 2) with s0|s0
  ·linarith only[h2,h3,h4,h11,h17,h21,h35,an,t1,a0,a5,s0]
  ·rcases(le_or_gt gg 0) with s1|s1
   ·rcases(le_or_gt (r-w) (-23)) with s2|s2
    ·linarith only[h3,h4,h17,h25,a3,a7,a8,s1,s2]
    ·rcases(le_or_gt r 21) with s3|s3
     ·linarith only[h2,h3,h20,h35,cn,an,a0,a5,a7,s0,s2,s3]
     ·rcases(le_or_gt aa 0) with s4|s4
      ·linarith only[h0,h2,h17,h20,h25,h34,t1,a6,s0,s1,s3,s4]
      ·rcases(le_or_gt r 22) with s5|s5
       ·linarith only[h2,h3,h20,h35,cn,a0,a3,a5,a8,s0,s2,s4,s5]
       ·rcases(le_or_gt aa 1) with s6|s6
        ·linarith only[h0,h2,h17,h20,h25,h34,t1,a6,s0,s1,s5,s6]
        ·rcases(le_or_gt (r-w) (-22)) with s7|s7
         ·linarith only[h2,h3,h8,h17,h20,h25,h35,a3,a5,a8,s0,s1,s6,s7]
         ·linarith only[h0,h2,h20,cn,t1,s0,s7]
   ·rcases(le_or_gt q 8) with s2|s2
    ·rcases(le_or_gt z 2) with s3|s3
     ·linarith only[h2,h3,h4,h11,h24,h27,h35,an,t1,a3,a5,a8,s1,s3]
     ·rcases(le_or_gt (r-w) (-65)) with s4|s4
      ·linarith only[h3,h4,h11,h17,h21,h26,h35,an,a5,s2,s3,s4]
      ·rcases(le_or_gt q 7) with s5|s5
       ·linarith only[h2,h3,h4,h11,h17,h21,h26,h35,an,t1,a5,s3,s5]
       ·rcases(le_or_gt (k+w) 192) with s6|s6
        ·linarith only[h2,h3,h11,h17,h20,h26,h35,an,a5,s3,s4,s5,s6]
        ·rcases(le_or_gt i 0) with s7|s7
         ·rcases(le_or_gt (r-w) (-64)) with s8|s8
          ·linarith only[h1,h3,h11,h21,s2,s6,s7,s8]
          ·linarith only[h0,h2,h17,h20,h26,t1,s3,s5,s8]
         ·rcases(le_or_gt aa 0) with s8|s8
          ·rcases(le_or_gt gg 1) with s9|s9
           ·linarith only[h2,h17,h19,h21,h25,h35,a6,s2,s6,s7,s8,s9]
           ·linarith only[h2,h3,h4,h11,h16,h19,h21,h24,h35,an,a5,s2,s9]
          ·rcases(le_or_gt (k+w) 193) with s9|s9
           ·linarith only[h2,h17,h20,h26,h35,a5,s3,s4,s5,s7,s8,s9]
           ·rcases(le_or_gt aa 1) with s10|s10
            ·rcases(le_or_gt gg 1) with s11|s11
             ·linarith only[h2,h17,h19,h21,h25,h35,a6,s2,s7,s9,s10,s11]
             ·linarith only[h2,h3,h4,h11,h16,h19,h21,h24,h35,a5,s2,s8,s11]
            ·rcases(le_or_gt (r-w) (-64)) with s11|s11
             ·linarith only[h3,h4,h11,h17,h21,h26,h35,a5,s2,s3,s10,s11]
             ·linarith only[h2,h17,h20,h26,t1,s3,s5,s7,s11]
    ·rcases(le_or_gt gg 1) with s3|s3
     ·linarith only[h2,h3,h4,h17,h20,h25,h35,an,t1,a3,a5,a8,s2,s3]
     ·linarith only[h2,h3,h4,h11,h17,h24,h35,an,t1,a3,a5,a8,s3]
private theorem lowB301x79{i b v k r e w a c j G f t:ℤ}
 (p:PointEven74 i b v k r e w a c j G f)
 (h:0<=t/\t%2=0/\a+G-w-f<=t+1/\(G=0\/(r-f)/2-(r-f)/2%2<=t)):
 0<=1250*i-833*b-2083*v+651*k+391*r+697*e-599*w+156*c-72*j:=by
 obtain⟨B,V,⟨ng,dg,cg,m⟩,F,C⟩:=p
 have cn:0<=c:=by clear*-ng dg cg;omega
 have gc:G<=c+32:=by clear*-cg;omega
 have bo:a<=2*r+i+1:=by clear*-F;omega
 have rp:(r-e)%2=0:=by clear*-F;omega
 have pr:r=e\/e+2<=r:=by clear*-B rp;omega
 have cut:k-r+w<=-16\/k-r+w=0\/16<=k-r+w:=by clear*-m;omega
 clear F h
 rcases C with C|⟨g,je,iv,C|C⟩
 ·clear ng dg cg m rp
  rcases cut with z|z|z<;>lia
 ·clear ng dg cg m rp
  rcases cut with z|z|z<;>lia
 clear cut pr
 have cc:G=32\/64<=c:=by clear*-g dg cg;omega
 have kk:k-r+w<=16\/k-r+w=32\/48<=k-r+w:=by clear*-m;omega
 clear ng dg cg m
 have ra:r-e<=24\/26<=r-e:=by clear*-rp;omega
 clear rp
 rcases kk with z|z|z
 ·clear ra;lia
 ·clear ra;lia
 rcases ra with y|y
 ·have rr:r<=21\/r=22\/r=23\/r=24\/r=25:=by clear*-B y;omega
  rcases rr with u|u|u|u|u<;>lia
 ·lia
private theorem lowB302x79{i b v k r e w a c j G f t:ℤ}
 (p:PointEven74 i b v k r e w a c j G f)
 (h:0<=t/\t%2=0/\a+G-w-f<=t+1/\(G=0\/(r-f)/2-(r-f)/2%2<=t)):
 0<=25*i+4*k+4*r-8*e-5*w+1*c-22*j+1*G+18*(a/2):=by
 obtain⟨B,V,⟨ng,dg,cg,m⟩,F,C⟩:=p
 have cn:0<=c:=by clear*-ng dg cg;omega
 have gc:G<=c+32:=by clear*-cg;omega
 have bo:a<=2*r+i+1:=by clear*-F;omega
 have rp:(r-e)%2=0:=by clear*-F;omega
 have pr:r=e\/e+2<=r:=by clear*-B rp;omega
 have cut:k-r+w<=-16\/k-r+w=0\/16<=k-r+w:=by clear*-m;omega
 clear F h
 rcases C with C|⟨g,je,iv,C|C⟩
 ·clear ng dg cg m rp
  rcases cut with z|z|z<;>lia
 ·clear ng dg cg m rp
  rcases cut with z|z|z<;>lia
 clear cut pr
 have cc:G=32\/64<=c:=by clear*-g dg cg;omega
 have kk:k-r+w<=16\/k-r+w=32\/48<=k-r+w:=by clear*-m;omega
 clear ng dg cg m
 have ra:r-e<=24\/26<=r-e:=by clear*-rp;omega
 have rb:r-e<=20\/22<=r-e:=by clear*-rp;omega
 clear rp
 rcases kk with z|z|z
 ·clear rb;rcases ra with y|y<;>lia
 ·clear rb;rcases ra with y|y<;>lia
 clear ra;rcases rb with y|y<;>lia
private theorem lowB305x79{i b v k r e w a c j G f t:ℤ}
 (p:PointEven74 i b v k r e w a c j G f)
 (h:0<=t/\t%2=0/\a+G-w-f<=t+1/\(G=0\/(r-f)/2-(r-f)/2%2<=t)):
 0<=400*i-165*b-304*v+125*k+86*r-235*e-110*w+33*c+235*j-24*G+24*f+24*t:=by
 obtain⟨B,V,⟨ng,dg,cg,m⟩,F,C⟩:=p
 have cn:0<=c:=by clear*-ng dg cg;omega
 have gc:G<=c+32:=by clear*-cg;omega
 have bo:a<=2*r+i+1:=by clear*-F;omega
 have rp:(r-e)%2=0:=by clear*-F;omega
 have pr:r=e\/e+2<=r:=by clear*-B rp;omega
 have cut:k-r+w<=-16\/k-r+w=0\/16<=k-r+w:=by clear*-m;omega
 have eqf:(f+t)%2=e:=by clear*-F h;omega
 have sc:a+G-w-1<=f+t:=by clear*-h;omega
 have ft:-i<=f+t:=by clear*-F h;omega
 have fc:a-i-1<=2*(f+t):=by clear*-F h;omega
 have st:G=0\/r+e-2*i-2<=2*(f+t):=by clear*-B F h;omega
 clear F h
 rcases C with C|⟨g,je,iv,C|C⟩
 ·clear ng dg cg m rp
  rcases cut with z|z|z<;>lia
 ·clear ng dg cg m rp
  rcases cut with z|z|z<;>lia
 clear cut pr
 have cc:G=32\/64<=c:=by clear*-g dg cg;omega
 have kk:k-r+w<=16\/k-r+w=32\/48<=k-r+w:=by clear*-m;omega
 clear ng dg cg m
 have st0:r+e-2*i-2<=2*(f+t):=by clear*-st g;omega
 clear st
 rcases kk with z|z|z
 ·lia
 ·have rb:r-e<=24\/26<=r-e:=by clear*-rp;omega
  have fb:f+t-e<=10\/12<=f+t-e:=by clear*-eqf;omega
  clear eqf rp
  rcases fb with y|y
  ·clear rb;lia
  rcases rb with u|u
  ·lia
  rcases le_or_gt k 19 with p|p<;>lia
 ·have rr:r-e<=20\/r-e=22\/r-e=24\/26<=r-e:=by clear*-rp;omega
  have fb:f+t-e<=30\/32<=f+t-e:=by clear*-eqf;omega
  have rb:r-e<=64\/66<=r-e:=by clear*-rp;omega
  rcases rr with y|y|y|y
  ·clear fb rb;lia
  ·clear fb rb;rcases le_or_gt r 22 with p|p<;>lia
  ·clear fb rb;rcases le_or_gt r 24 with p|p<;>lia
  rcases fb with u|u
  ·clear rb;lia
  rcases rb with p|p<;>lia
private theorem tail341x79{i b v k r e w a c j G f t:ℤ}
 (B:0<=i/\0<=b/\b<=i/\0<=v/\v+i<=1/\ -i<=k/\0<=r/\0<=e/\e<=1/\0<=a/\2*w-r-6*i<=4*k/\4*v-3*i+b<=2*k-w)
 (V:v=0\/(v=1/\a=1/\w+4<=2*k/\1<=r))
 (C:r+i<w/\w=2*G+a-r/\w<=2*r+i-4*v/\5*w<=4*G+4*r-2*e+5*i+2)
 (g:32<=G)(je:j=e)(iv:i+v<=e)(gc:G<=c+32)
 (cc:G=0\/G=32\/64<=c)
 (more:G=32\/(G=64/\64<=c)\/G=96\/128<=G\/G=0)
 (hh:2*(a/2)<=a)(hh1:v=1->a/2=0)
 (st0:r+e-2*i-2<=2*(f+t))(sa0:2*r+a-i-5<=4*(f+t))
 (pr:k=27->a=2*(a/2)+1)
 (cuts:f+t-e<=30\/f+t-e=32\/34<=f+t-e)
 (rs:e=0->r<=22\/r=24\/26<=r)
 (rs64:e=0->64<r->66<=r)
 (z:48<=k-r+w)(u:12<=f+t-e)(t1:26<k):
 0<=400*i-87*b-460*v+128*k+103*r-215*e-87*w+34*c+222*j-90*G+90*f+90*t-106*(a/2):=by
  have ce:0<=c:=by clear*-g gc;omega
  have es:e=0\/e=1:=by clear*-B;omega
  obtain⟨bi,bb,bi',bv,bvi,bk,br,be,be',ba,bw,bk'⟩:=B
  obtain⟨wr,ew,w3,w5⟩:=C
  rcases V with hv|⟨hv,ha,_,_⟩
  ·rcases more with mg|⟨mg,mc⟩|mg|mg|mg
   ·by_cases hk:k=27
    ·specialize pr hk
     rcases es with he|he
     ·rcases rs he with hr|hr|hr
      ·linarith
      ·have hi:i=0:=by clear*-he iv hv bi;omega
       have ha:a<=5:=by clear*-hi he hr mg w5 ew;omega
       linarith
      linarith
     linarith
    have hk':28<=k:=by clear*-hk t1;omega
    linarith
   ·linarith
   ·rcases es with he|he
    ·rcases cuts with pp|pp|pp
     ·linarith
     ·rcases le_or_gt r 64 with rr|rr
      ·linarith
      have r66:66<=r:=rs64 he rr
      rcases le_or_gt (a/2) 0 with ha|ha<;>linarith
     linarith
    linarith
   ·linarith
   exact False.elim (by clear*-g mg;omega)
  have h0:=hh1 hv
  rcases cc with mg|mg|mg<;>linarith
private theorem pointLow341x79{i b v k r e w a c j G f t:ℤ}
 (p:PointEven74 i b v k r e w a c j G f)
 (h:0<=t/\t%2=0/\a+G-w-f<=t+1/\(G=0\/(r-f)/2-(r-f)/2%2<=t)):
 0<=400*i-87*b-460*v+128*k+103*r-215*e-87*w+34*c+222*j-90*G+90*f+90*t-106*(a/2):=by
 obtain⟨B,V,⟨ng,dg,cg,m⟩,F,C⟩:=p
 have cn:0<=c:=by clear*-ng dg cg;omega
 have gc:G<=c+32:=by clear*-cg;omega
 have rp:r=e\/e+2<=r:=by clear*-F B;omega
 have eqf:(f+t)%2=e:=by clear*-F h;omega
 have sc:a+G-w-1<=f+t:=by clear*-h;omega
 have ft:-i<=f+t:=by clear*-F h;omega
 have fc:a-i-1<=2*(f+t):=by clear*-F h;omega
 have st:G=0\/r+e-2*i-2<=2*(f+t):=by clear*-B F h;omega
 have sa:G=0\/2*r+a-i-5<=4*(f+t):=by clear*-F h;omega
 have cc:G=0\/G=32\/64<=c:=by clear*-ng dg cg;omega
 have cut:k-r+w<=-16\/k-r+w=0\/16<=k-r+w:=by clear*-m;omega
 have kk:k-r+w<=16\/k-r+w=32\/48<=k-r+w:=by clear*-m;omega
 have er:r%2=e:=by clear*-F;omega
 have more:G=32\/(G=64/\64<=c)\/G=96\/128<=G\/G=0:=by clear*-ng dg cg;omega
 have parity:(k-r+w)%2=0:=by clear*-m;omega
 clear F h ng dg cg m
 rcases C with C|⟨g,je,iv,C|C⟩
 ·clear more er parity kk V gc rp cc ft st sa
  rcases cut with z|z|z<;>lia
 ·clear parity more kk cn sa fc
  rcases cut with z|z|z
  ·lia
  ·have bd:r+4*v-3*i+b<=3*k:=by clear*-B z;omega
   have hs:0<=a:=by clear*-B;omega
   have ho:2*(a/2)<=a:=by omega
   have red:178*i-13*b-164*v+83*k+7*e+90*a-106*(a/2)+34*c-90<=0+
       (400*i-87*b-460*v+128*k+103*r-215*e-87*w+34*c+222*j-90*G+90*f+90*t-106*(a/2)):=by
    clear*-bd je z sc
    linarith
   have nn:0<=c:=by clear*-gc g;omega
   rcases V with hv|⟨hv,ha,_,rr⟩
   ·by_cases pos:1<=i
    ·clear*-red pos hv B ho nn bd;omega
    have ii:i=0:=by clear*-B pos;omega
    have bb:b=0:=by clear*-ii B;omega
    rcases le_or_gt 2 k with hl|hl
    ·clear*-red ii bb hv hl ho nn B;omega
    by_cases hk:k=1
    ·by_cases hr:r=3
     ·have he:e=1:=by clear*-er B hr;omega
      clear*-red he ii bb hv hk ho nn hs;omega
     have hr':r<=2:=by clear*-bd hk ii bb hv hr;omega
     clear*-ii bb hv hk ho nn hs hr' z sc je B;omega
    have kr:k=0/\r=0/\e=0:=by clear*-B rp ii bb hv bd hl hk;omega
    rcases cc with g0|g0|g0
    ·omega
    ·clear*-ii bb hv kr g0 z sc je eqf nn hs;omega
    clear*-red ii bb hv kr g0 ho hs;omega
   have h2:2<=k:=by clear*-B hv rr bd;omega
   clear*-red hv ha h2 nn B;omega
  ·clear er;rcases le_or_gt r 21 with rr|rr<;>lia
 clear cut cn rp ft fc sc
 have hh:2*(a/2)<=a:=by omega
 have hh1:v=1->a/2=0:=by clear*-V;omega
 have st0:r+e-2*i-2<=2*(f+t):=by clear*-g st;omega
 have sa0:2*r+a-i-5<=4*(f+t):=by clear*-g sa;omega
 clear st sa
 have pr:k=27->a=2*(a/2)+1:=by clear*-C parity;omega
 have cuts:f+t-e<=30\/f+t-e=32\/34<=f+t-e:=by clear*-eqf;omega
 have rs:e=0->r<=22\/r=24\/26<=r:=by clear*-er;omega
 have rs64:e=0->64<r->66<=r:=by clear*-er;omega
 clear parity er
 rcases kk with z|z|z
 ·clear cuts more rs rs64 pr;lia
 ·clear cuts more rs rs64 pr
  have tau:f+t-e<=10\/12<=f+t-e:=by clear*-eqf;omega
  clear eqf
  rcases tau with u|u
  ·lia
  rcases le_or_gt k 19 with t1|t1<;>lia
 ·have tau:f+t-e<=8\/f+t-e=10\/12<=f+t-e:=by clear*-eqf;omega
  clear eqf
  rcases tau with u|u|u
  ·clear cuts more rs rs64 pr;lia
  ·clear cuts more rs rs64 pr
   rcases le_or_gt r 21 with y|y
   ·lia
   rcases le_or_gt k 27 with t1|t1
   ·lia
   obtain⟨_,_,_,_,_,_,_,_,_,_,_,_⟩:=B
   obtain⟨_,_,_,_⟩:=C
   rcases V with hv|⟨hv,ha,_,_⟩<;>rcases cc with mg|mg|mg<;>linarith
  rcases le_or_gt k 26 with t1|t1
  ·clear cuts more rs rs64 pr;lia
  exact tail341x79 B V C g je iv gc cc more hh hh1 st0 sa0 pr cuts rs rs64 z u t1
private theorem peakParity79{kind:TerminalSiteKind}{n:TerminalPointNumbers}
 (pr:TerminalPointRows kind n)
 (src:0<n.secondNumerator->n.finalSource=0->0<n.firstNumerator->n.initialSource=0)
 (high:2*n.terminalDenominator+n.finalSource+kind.lowAllowance<n.secondNumerator-n.firstDirection)
 (pos:0<n.secondNumerator):
 n.finalSource=1\/n.leading<=2*n.firstCoefficient+kind.lowAllowance \/
 n.firstCoefficient=2*n.terminalDenominator+n.finalSource:=by
 have h:=uABY pr
 have p:=h.pay
 have z:=h.poly
 have s:=h.src
 have m:=h.mid
 have a:=h.factor
 have b:=h.low
 have cp:n.crossPolynomial<n.secondNumerator:=by
  by_contra! w
  have t:=(h.atFar pos w).2
  omega
 have g:=(h.cross pos).1 cp
 by_cases nz:0<n.firstNumerator
 .by_cases e:n.finalSource=0
  .have:=src pos e nz
   omega
  omega
 omega
private theorem cutR2603571{i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ}
 (p:HullMoving74 i b v k r e w a c j G f t q aa gg ff d tt u z)(new79:r+i<w->0<G->e=1\/a<=2*f+i\/f=r):
 0<=100000000*i-65205425*b-50792810*v+13726885*k+11669680*r-23608695*e-9881894*w+4489085*c+44576268*j-10121806*G+10121814*f+10121817*t-11909560*aa:=by
 obtain⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,vt,br⟩:=p
 rcases vt with v0|⟨v0,v1,v2,v3,v4,v5⟩
 .rcases br with ⟨⟨g0,g1,g2,g3,g4,g5,g6,g7⟩,hw,hv,hz⟩|⟨b0,b1,b2,b3,b4,b5⟩|⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9⟩
  .rcases hw with b0|b0
   .rcases le_or_gt gg (-1) with s0|s0
    .linarith only[h15,h17,h25,s0]
    .rcases le_or_gt q (-1) with s1|s1
     .linarith only[h0,h2,h5,h8,h11,h12,h18,h21,h24,h30,h33,g1,g2,b0,s0,s1]
     .rcases le_or_gt aa (0) with s2|s2
      .linarith only[h2,h6,h11,h12,h13,h20,h24,h30,v0,g1,g2,g7,s0,s1,s2]
      .rcases le_or_gt d (0) with s3|s3
       .rcases le_or_gt ff (0) with s4|s4
        .rcases le_or_gt f (0) with s5|s5
         .linarith only[h2,h11,h14,h18,h24,h29,h33,v0,g0,g2,g5,g7,s0,s2,s3,s5]
         .linarith only[h0,h2,h18,h20,h23,h24,h29,h30,h33,v0,g1,g2,g7,s0,s1,s3,s4,s5]
        .linarith only[h0,h2,h8,h11,h13,h18,h22,h24,h30,h33,v0,g1,g2,g7,s0,s4]
       .linarith only[h2,h8,h14,h18,h20,h24,h28,h30,v0,g1,g2,g4,g5,s0,s1,s2,s3]
   .rcases le_or_gt gg (-1) with s0|s0
    .linarith only[h15,h17,h25,s0]
    .rcases le_or_gt q (-1) with s1|s1
     .linarith only[h0,h2,h8,h11,h12,h18,h21,h24,h30,h33,v0,g1,g2,b0,s0,s1]
     .rcases le_or_gt aa (0) with s2|s2
      .linarith only[h2,h11,h12,h13,h20,h24,h30,v0,g1,g2,g7,b0,s0,s1,s2]
      .rcases le_or_gt d (0) with s3|s3
       .rcases le_or_gt ff (0) with s4|s4
        .rcases le_or_gt f (0) with s5|s5
         .linarith only[h2,h11,h14,h18,h24,h29,h33,v0,g0,g2,g5,g7,s0,s2,s3,s5]
         .linarith only[h0,h2,h18,h20,h23,h24,h29,h30,h33,v0,g1,g2,g7,s0,s1,s3,s4,s5]
        .linarith only[h0,h2,h8,h11,h13,h18,h22,h24,h30,h33,v0,g1,g2,g7,s0,s4]
       .linarith only[h2,h8,h14,h18,h20,h24,h28,h30,v0,g1,g2,g4,g5,s0,s1,s2,s3]
  .rcases le_or_gt q (0) with s0|s0
   .rcases le_or_gt tt (15) with s1|s1
    .rcases le_or_gt w (0) with s2|s2
     .linarith only[h0,h2,h7,h9,h11,h13,h17,h18,h32,h33,v0,b0,b1,s1,s2]
     .rcases le_or_gt k (0) with s3|s3
      .linarith only[h2,h3,h9,h11,h13,h17,h18,h21,h33,b0,b1,b3,s0,s2,s3]
      .rcases le_or_gt ff (1) with s4|s4
       .rcases le_or_gt d (0) with s5|s5
        .linarith only[h0,h2,h7,h9,h17,h18,h21,h23,h29,h33,v0,b0,b1,s0,s3,s4,s5]
        .rcases le_or_gt ff (0) with s6|s6
         .rcases le_or_gt tt (14) with s7|s7
          .linarith only[h0,h2,h3,h7,h9,h11,h17,h18,h21,h23,h32,h33,b0,b1,s0,s6,s7]
          .linarith only[h0,h2,h7,h11,h12,h17,h18,h21,h31,h33,v0,b0,b1,s0,s3,s7]
         .linarith only[h0,h2,h7,h9,h11,h17,h18,h21,h22,h28,h33,v0,b0,b1,s0,s5,s6]
       .linarith only[h0,h2,h7,h9,h11,h13,h17,h18,h21,h22,h33,v0,b0,b1,s0,s4]
    .rcases le_or_gt aa (0) with s2|s2
     .rcases le_or_gt z (1) with s3|s3
      .linarith only[h0,h2,h6,h7,h11,h12,h17,h21,h27,h31,v0,b1,s0,s1,s2,s3]
      .linarith only[h0,h2,h6,h7,h9,h11,h13,h17,h18,h21,h26,h33,v0,b1,s0,s3]
     .rcases le_or_gt f (0) with s3|s3
      .linarith only[h2,h3,h6,h11,h14,h17,h18,h21,h33,b0,b1,b3,s0,s2,s3]
      .linarith only[h0,h2,h7,h11,h13,h17,h18,h21,h31,h33,v0,b0,b1,s0,s1,s3]
   .linarith only[h0,h2,h7,h11,h12,h14,h17,h18,h20,h29,h33,v0,b1,b4,b5,s0]
  .rcases new79 (by omega) (by omega) with rule|rule|rule
   .rcases le_or_gt q (2) with s0|s0
    .rcases le_or_gt ff (-1) with s1|s1
     .linarith only[h2,h9,h11,h12,h17,h18,h21,h23,h29,v0,b0,b1,b4,b6,rule,s0,s1]
     .linarith only[h0,h2,h9,h11,h17,h18,h21,h22,h29,v0,b0,b1,b4,b6,rule,s0,s1]
    .rcases le_or_gt gg (0) with s1|s1
     .rcases le_or_gt ff (-1) with s2|s2
      .linarith only[h2,h3,h8,h12,h14,h17,h18,h20,h23,h25,h29,b1,b4,b7,b8,s0,s1,s2]
      .rcases le_or_gt tt (4) with s3|s3
       .linarith only[h0,h2,h17,h18,h20,h25,h29,h32,v0,b1,b4,b6,b8,b9,rule,s0,s1,s3]
       .rcases le_or_gt aa (1) with s4|s4
        .rcases le_or_gt d (10) with s5|s5
         .linarith only[h0,h2,h17,h18,h20,h25,h29,h31,v0,b1,b6,b8,b9,rule,s0,s1,s3,s5]
         .linarith only[h0,h2,h17,h20,h22,h25,h28,v0,b1,b4,b9,rule,s0,s1,s2,s4,s5]
        .rcases le_or_gt f (1) with s5|s5
         .linarith only[h2,h14,h17,h18,h20,h25,h29,v0,b1,b4,b6,b9,rule,s0,s1,s4,s5]
         .linarith only[h0,h2,h17,h18,h20,h25,h29,h31,v0,b1,b4,b6,b9,rule,s0,s1,s3,s5]
     .linarith only[h0,h2,h11,h12,h17,h18,h24,h29,v0,b1,b4,b6,b8,b9,rule,s1]
   .rcases le_or_gt q (2) with s0|s0
    .rcases le_or_gt k (19) with s1|s1
     .rcases le_or_gt q (1) with s2|s2
      .linarith only[h1,h3,h4,h9,h11,h21,b0,b5,b6,s2]
      .rcases le_or_gt j (0) with s3|s3
       .linarith only[h1,h3,h9,h11,h20,b0,b1,b3,b6,s1,s2,s3]
       .linarith only[h2,h3,h9,h11,h17,h18,h21,h29,b0,b1,b4,b6,rule,s0,s1,s3]
     .linarith only[h0,h2,h12,h17,h18,h21,h29,v0,b0,b1,b3,b4,b6,rule,s0,s1]
    .rcases le_or_gt gg (0) with s1|s1
     .rcases le_or_gt d (10) with s2|s2
      .rcases le_or_gt r (21) with s3|s3
       .linarith only[h2,h3,h9,h17,h18,h20,h29,b0,b1,b3,b4,b6,b8,s0,s2,s3]
       .rcases le_or_gt k (26) with s4|s4
        .rcases le_or_gt tt (4) with s5|s5
         .linarith only[h2,h3,h17,h18,h20,h25,h29,h32,b1,b3,b4,b6,b9,s0,s1,s3,s4,s5]
         .linarith only[h2,h3,h17,h18,h20,h25,h29,h31,b1,b3,b6,b9,s0,s1,s2,s3,s4,s5]
        .rcases le_or_gt q (3) with s5|s5
         .rcases le_or_gt tt (4) with s6|s6
          .rcases le_or_gt aa (0) with s7|s7
           .linarith only[h0,h2,h17,h21,h25,h29,h32,v0,b1,b3,b4,s1,s3,s4,s5,s6,s7]
           .rcases le_or_gt w (43) with s8|s8
            .linarith only[h0,h2,h17,h18,h20,h29,h32,v0,b0,b1,b3,b4,b6,s0,s6,s7,s8]
            .rcases le_or_gt ff (2) with s9|s9
             .linarith only[h0,h2,h17,h18,h21,h23,h29,h32,v0,b0,b1,b4,b6,s4,s5,s6,s8,s9]
             .rcases le_or_gt aa (2) with s10|s10
              .rcases le_or_gt d (8) with s11|s11
               .linarith only[h0,h2,h17,h18,h21,h29,v0,b0,b1,b3,b4,b6,s4,s5,s8,s11]
               .linarith only[h0,h2,h17,h21,h22,h25,h28,v0,b1,b3,b4,s1,s4,s5,s9,s10,s11]
              .rcases le_or_gt ff (3) with s11|s11
               .linarith only[h2,h17,h18,h21,h23,h29,h32,v0,b0,b1,b4,b6,b9,s4,s5,s6,s10,s11]
               .rcases le_or_gt d (8) with s12|s12
                .linarith only[h0,h2,h17,h18,h21,h29,v0,b0,b1,b3,b4,b6,s4,s5,s10,s12]
                .rcases le_or_gt aa (4) with s13|s13
                 .linarith only[h0,h2,h17,h20,h22,h25,h28,v0,b1,b3,b4,b9,s0,s1,s11,s12,s13]
                 .linarith only[h0,h2,h17,h18,h20,h25,h29,h32,v0,b1,b3,b4,b6,b9,s0,s1,s6,s13]
          .rcases le_or_gt aa (0) with s7|s7
           .linarith only[h0,h2,h17,h21,h25,h29,h31,v0,b1,b3,s1,s2,s3,s4,s5,s6,s7]
           .rcases le_or_gt f (2) with s8|s8
            .linarith only[h18,h21,h29,b0,b6,s2,s4,s5,s7,s8]
            .rcases le_or_gt ff (1) with s9|s9
             .linarith only[h0,h2,h17,h18,h21,h23,h29,h31,v0,b1,b6,b9,s2,s4,s5,s6,s8,s9]
             .rcases le_or_gt aa (2) with s10|s10
              .rcases le_or_gt w (44) with s11|s11
               .linarith only[h0,h2,h17,h18,h21,h22,h31,v0,b0,b1,b3,b6,s4,s5,s6,s9,s11]
               .linarith only[h0,h2,h17,h21,h22,h25,h31,v0,b1,b3,s1,s4,s5,s6,s9,s10,s11]
              .rcases le_or_gt ff (2) with s11|s11
               .linarith only[h2,h17,h18,h21,h23,h29,h31,v0,b0,b1,b6,b9,s2,s4,s5,s6,s10,s11]
               .rcases le_or_gt aa (4) with s12|s12
                .linarith only[h0,h2,h17,h18,h20,h22,h25,h31,v0,b1,b3,b6,b9,s0,s1,s6,s11,s12]
                .linarith only[h0,h2,h17,h18,h20,h25,h29,h31,v0,b1,b3,b6,b9,s0,s1,s2,s6,s12]
         .linarith only[h0,h2,h17,h18,h20,h25,h29,v0,b1,b3,b4,b6,b9,s1,s2,s3,s5]
      .linarith only[h0,h2,h12,h17,h18,h20,h25,h28,v0,b1,b3,b4,b7,rule,s0,s1,s2]
     .rcases le_or_gt tt (15) with s2|s2
      .rcases le_or_gt z (2) with s3|s3
       .linarith only[h0,h2,h3,h11,h12,h18,h24,h27,h29,b1,b3,b4,b6,b8,rule,s1,s3]
       .rcases le_or_gt aa (0) with s4|s4
        .linarith only[h0,h2,h3,h11,h17,h18,h26,h29,h32,b1,b3,b4,b6,b8,s2,s3,s4]
        .linarith only[h0,h2,h3,h11,h17,h18,h26,h29,h32,b1,b3,b4,b6,b9,s2,s3,s4]
      .rcases le_or_gt q (8) with s3|s3
       .linarith only[h0,h2,h3,h11,h12,h17,h18,h21,h31,b1,b3,b6,b8,rule,s2,s3]
       .linarith only[h0,h2,h3,h11,h17,h18,h20,h29,b1,b3,b4,b6,b8,b9,rule,s3]
   .linarith only[h0,h2,h3,h7,h11,h17,h18,h30,b0,b1,b6,b8,b9,rule]
 .rcases br with ⟨⟨g0,g1,g2,g3,g4,g5,g6,g7⟩,hw,hv,hz⟩|⟨b0,b1,b2,b3,b4,b5⟩|⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9⟩
  .rcases hv with h|⟨e0,e1,e2⟩
   .omega
   .rcases hz with h|b0|b0
    .omega
    .rcases le_or_gt gg (-1) with s0|s0
     .linarith only[h17,h25,g0,s0]
     .rcases le_or_gt aa (0) with s1|s1
      .linarith only[h0,h2,h11,h15,h24,h30,h33,v1,v2,g2,e0,e1,e2,s0,s1]
      .linarith only[h18,v3,s1]
    .rcases le_or_gt gg (-1) with s0|s0
     .linarith only[h17,h25,g0,s0]
     .rcases le_or_gt aa (0) with s1|s1
      .linarith only[h0,h2,h11,h15,h24,h30,h33,v1,v2,g2,e0,e1,e2,s0,s1]
      .linarith only[h18,v3,s1]
  .rcases le_or_gt q (0) with s0|s0
   .linarith only[h0,h2,h11,h13,h17,h18,h21,h33,v0,v2,v5,b0,b1,b3,s0]
   .rcases le_or_gt z (1) with s1|s1
    .linarith only[h0,h2,h4,h12,h17,h18,h20,h27,h29,h33,v3,b1,b3,b4,b5,s0,s1]
    .linarith only[h0,h2,h4,h11,h12,h17,h18,h26,h29,h33,v2,b1,b3,b4,b5,s1]
  .rcases new79 (by omega) (by omega) with rule|rule|rule
   .rcases le_or_gt aa (0) with s0|s0
    .rcases le_or_gt q (2) with s1|s1
     .linarith only[h0,h2,h11,h14,h17,h21,h29,v2,v4,b0,b1,b3,b4,b6,s0,s1]
     .rcases le_or_gt gg (0) with s2|s2
      .linarith only[h0,h2,h14,h17,h20,h25,h29,v0,v3,b1,b3,b4,b7,b8,s0,s1,s2]
      .linarith only[h0,h2,h11,h14,h17,h24,h29,v2,v4,b1,b3,b4,b6,b8,s0,s2]
    .linarith only[h18,v3,s0]
   .rcases le_or_gt aa (0) with s0|s0
    .rcases le_or_gt q (2) with s1|s1
     .linarith only[h0,h2,h11,h17,h21,h29,v2,v4,b0,b1,b3,b4,b6,rule,s0,s1]
     .rcases le_or_gt gg (0) with s2|s2
      .linarith only[h0,h2,h17,h20,h25,h29,v0,v3,b1,b3,b4,b7,b8,rule,s0,s1,s2]
      .linarith only[h0,h2,h11,h17,h24,h29,v2,v4,b1,b3,b4,b6,b8,rule,s0,s2]
    .linarith only[h18,v3,s0]
   .linarith only[h1,h2,h17,h18,h30,v0,v3,v4,b0,b1,b3,b6,b8,rule]
private theorem cutR2603589{i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ}
 (p:HullMoving74 i b v k r e w a c j G f t q aa gg ff d tt u z)(new79:r+i<w->0<G->e=1\/a<=2*f+i\/f=r):
 0<=100000000*i-63932219*b-50832651*v+16247297*k+12209019*r-29226210*e-12978998*w+4960598*c+44144004*j-7458862*G+7458870*f+7458873*t-6688851*aa:=by
 obtain⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,vt,br⟩:=p
 rcases vt with v0|⟨v0,v1,v2,v3,v4,v5⟩
 .rcases br with ⟨⟨g0,g1,g2,g3,g4,g5,g6,g7⟩,hw,hv,hz⟩|⟨b0,b1,b2,b3,b4,b5⟩|⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9⟩
  .rcases hw with b0|b0
   .rcases le_or_gt gg (-1) with s0|s0
    .linarith only[h15,h17,h25,s0]
    .rcases le_or_gt q (-1) with s1|s1
     .linarith only[h0,h2,h5,h8,h11,h12,h18,h21,h24,h30,h33,g1,g2,b0,s0,s1]
     .rcases le_or_gt d (0) with s2|s2
      .rcases le_or_gt aa (0) with s3|s3
       .linarith only[h0,h2,h11,h12,h20,h24,h29,h30,v0,g1,g2,g7,s0,s1,s2,s3]
       .rcases le_or_gt ff (0) with s4|s4
        .linarith only[h0,h2,h18,h20,h23,h24,h29,h30,h33,v0,g1,g2,g7,s0,s1,s2,s3,s4]
        .linarith only[h0,h2,h8,h11,h13,h18,h22,h24,h30,h33,v0,g1,g2,g7,s0,s4]
      .linarith only[h2,h8,h12,h14,h18,h20,h24,h28,h30,v0,g1,g2,g4,g5,s0,s1,s2]
   .rcases le_or_gt gg (-1) with s0|s0
    .linarith only[h15,h17,h25,s0]
    .rcases le_or_gt q (-1) with s1|s1
     .linarith only[h0,h2,h8,h11,h12,h18,h21,h24,h30,h33,v0,g1,g2,b0,s0,s1]
     .rcases le_or_gt d (0) with s2|s2
      .rcases le_or_gt aa (0) with s3|s3
       .linarith only[h0,h2,h11,h12,h20,h24,h29,h30,v0,g1,g2,g7,s0,s1,s2,s3]
       .rcases le_or_gt ff (0) with s4|s4
        .linarith only[h0,h2,h18,h20,h23,h24,h29,h30,h33,v0,g1,g2,g7,s0,s1,s2,s3,s4]
        .linarith only[h0,h2,h8,h11,h13,h18,h22,h24,h30,h33,v0,g1,g2,g7,s0,s4]
      .linarith only[h2,h8,h12,h14,h18,h20,h24,h28,h30,v0,g1,g2,g4,g5,s0,s1,s2]
  .rcases le_or_gt q (0) with s0|s0
   .rcases le_or_gt tt (15) with s1|s1
    .rcases le_or_gt k (0) with s2|s2
     .linarith only[h2,h3,h9,h11,h13,h17,h18,h21,h32,h33,b0,b1,b3,s0,s1,s2]
     .linarith only[h0,h2,h7,h9,h11,h13,h17,h18,h21,h33,v0,b0,b1,s0,s2]
    .rcases le_or_gt aa (0) with s2|s2
     .rcases le_or_gt z (1) with s3|s3
      .linarith only[h0,h2,h6,h7,h11,h12,h17,h21,h27,h31,v0,b1,s0,s1,s2,s3]
      .linarith only[h0,h2,h6,h7,h9,h11,h13,h17,h18,h21,h26,h33,v0,b1,s0,s3]
     .linarith only[h0,h2,h7,h11,h13,h14,h17,h18,h21,h33,v0,b0,b1,s0,s2]
   .linarith only[h0,h2,h7,h11,h12,h14,h17,h18,h20,h29,h33,v0,b1,b4,b5,s0]
  .rcases new79 (by omega) (by omega) with rule|rule|rule
   .rcases le_or_gt q (2) with s0|s0
    .rcases le_or_gt r (25) with s1|s1
     .linarith only[h3,h4,h9,h11,h12,h17,h18,h21,h29,b0,b1,b4,b6,rule,s0,s1]
     .rcases le_or_gt k (19) with s2|s2
      .rcases le_or_gt ff (-1) with s3|s3
       .linarith only[h2,h9,h11,h12,h14,h17,h18,h21,h23,h29,v0,b1,b4,b6,s0,s1,s3]
       .linarith only[h0,h2,h3,h11,h17,h18,h22,h29,b0,b1,b4,b6,rule,s1,s2,s3]
      .linarith only[h0,h2,h12,h14,h17,h18,h21,h29,v0,b0,b1,b4,b6,rule,s0,s2]
    .rcases le_or_gt gg (0) with s1|s1
     .rcases le_or_gt ff (-1) with s2|s2
      .linarith only[h2,h3,h8,h12,h14,h17,h18,h20,h23,h25,h29,b1,b4,b7,b8,s0,s1,s2]
      .rcases le_or_gt tt (4) with s3|s3
       .linarith only[h2,h9,h17,h18,h20,h25,h29,h32,v0,b1,b4,b6,b8,b9,rule,s0,s1,s3]
       .rcases le_or_gt aa (1) with s4|s4
        .rcases le_or_gt d (10) with s5|s5
         .linarith only[h0,h2,h17,h18,h20,h25,h29,h31,v0,b1,b6,b8,b9,rule,s0,s1,s3,s5]
         .linarith only[h0,h2,h17,h20,h22,h25,h28,v0,b1,b4,b9,rule,s0,s1,s2,s4,s5]
        .linarith only[h0,h2,h14,h17,h18,h20,h25,h29,v0,b1,b4,b6,b9,rule,s0,s1,s4]
     .linarith only[h0,h2,h3,h11,h12,h17,h18,h24,h29,b1,b4,b6,b8,b9,rule,s1]
   .rcases le_or_gt q (2) with s0|s0
    .rcases le_or_gt k (19) with s1|s1
     .rcases le_or_gt r (25) with s2|s2
      .linarith only[h3,h4,h9,h11,h17,h18,h21,h29,b0,b1,b3,b4,b6,rule,s0,s2]
      .rcases le_or_gt q (1) with s3|s3
       .linarith only[h1,h3,h4,h9,h11,h21,b0,b5,b6,s3]
       .rcases le_or_gt b (0) with s4|s4
        .linarith only[h3,h11,h17,h18,h20,h29,b0,b1,b3,b4,b6,rule,s1,s2,s3,s4]
        .linarith only[h2,h3,h11,h17,h18,h21,h29,b0,b1,b3,b4,b6,rule,s0,s2,s4]
     .linarith only[h0,h2,h9,h17,h18,h21,h29,v0,b0,b1,b3,b4,b6,rule,s0,s1]
    .rcases le_or_gt gg (0) with s1|s1
     .rcases le_or_gt d (10) with s2|s2
      .rcases le_or_gt r (21) with s3|s3
       .linarith only[h2,h3,h9,h17,h18,h20,h29,b0,b1,b3,b4,b6,b8,s0,s2,s3]
       .rcases le_or_gt k (26) with s4|s4
        .rcases le_or_gt j (0) with s5|s5
         .linarith only[h3,h17,h20,h25,b1,b3,b9,s0,s1,s3,s4,s5]
         .linarith only[h2,h17,h18,h20,h25,h29,v0,b1,b4,b6,b9,s0,s1,s2,s3,s4,s5]
        .rcases le_or_gt q (3) with s5|s5
         .rcases le_or_gt tt (4) with s6|s6
          .rcases le_or_gt aa (0) with s7|s7
           .linarith only[h0,h2,h7,h17,h21,h25,h29,h32,v0,b1,b4,s1,s3,s4,s5,s6,s7]
           .rcases le_or_gt r (22) with s8|s8
            .linarith only[h18,h21,b0,b6,s4,s5,s7,s8]
            .rcases le_or_gt ff (2) with s9|s9
             .linarith only[h0,h2,h17,h18,h21,h23,h29,h32,v0,b0,b1,b4,b6,s4,s5,s6,s8,s9]
             .rcases le_or_gt aa (2) with s10|s10
              .rcases le_or_gt w (44) with s11|s11
               .linarith only[h0,h2,h17,h18,h22,h29,v0,b0,b1,b3,b4,b6,s4,s8,s9,s11]
               .linarith only[h0,h2,h17,h21,h22,h25,h29,v0,b1,b3,b4,s1,s4,s5,s9,s10,s11]
              .rcases le_or_gt ff (3) with s11|s11
               .linarith only[h2,h17,h18,h20,h23,h29,h32,v0,b0,b1,b4,b6,b9,s0,s4,s6,s10,s11]
               .linarith only[h0,h2,h17,h18,h20,h22,h25,h29,v0,b1,b3,b4,b6,b9,s0,s1,s4,s11]
          .rcases le_or_gt aa (0) with s7|s7
           .linarith only[h0,h2,h7,h17,h21,h25,h29,h31,v0,b1,s1,s2,s3,s4,s5,s6,s7]
           .rcases le_or_gt f (2) with s8|s8
            .linarith only[h18,h21,h29,b0,b6,s2,s4,s5,s7,s8]
            .rcases le_or_gt ff (1) with s9|s9
             .linarith only[h0,h2,h17,h18,h21,h23,h29,h31,v0,b0,b1,b6,s2,s4,s5,s6,s8,s9]
             .rcases le_or_gt aa (2) with s10|s10
              .linarith only[h0,h2,h17,h21,h22,h25,h29,h31,v0,b1,b3,s1,s2,s4,s5,s6,s9,s10]
              .rcases le_or_gt ff (2) with s11|s11
               .linarith only[h2,h17,h18,h20,h23,h29,h31,v0,b0,b1,b6,b9,s0,s2,s4,s6,s10,s11]
               .linarith only[h0,h2,h17,h18,h20,h22,h25,h29,h31,v0,b1,b3,b6,b9,s0,s1,s2,s6,s11]
         .linarith only[h0,h2,h17,h18,h20,h25,h29,v0,b1,b3,b4,b6,b9,s1,s2,s3,s5]
      .linarith only[h0,h2,h12,h17,h18,h20,h25,h28,v0,b1,b3,b4,b7,rule,s0,s1,s2]
     .rcases le_or_gt tt (15) with s2|s2
      .rcases le_or_gt aa (0) with s3|s3
       .linarith only[h0,h2,h3,h11,h17,h18,h24,h29,h32,b1,b3,b4,b6,b8,s1,s2,s3]
       .linarith only[h0,h2,h3,h11,h17,h18,h24,h29,h32,b1,b3,b4,b6,b9,s1,s2,s3]
      .rcases le_or_gt q (8) with s3|s3
       .linarith only[h0,h2,h3,h11,h12,h17,h18,h21,h31,b1,b3,b6,b8,rule,s2,s3]
       .linarith only[h0,h2,h3,h11,h17,h18,h20,h29,b1,b3,b4,b6,b8,b9,rule,s3]
   .rcases le_or_gt q (2) with s0|s0
    .linarith only[h0,h2,h3,h7,h9,h11,h17,h18,h21,h30,b0,b1,b6,rule,s0]
    .rcases le_or_gt z (1) with s1|s1
     .linarith only[h0,h2,h17,h18,h20,h27,h30,v0,b1,b3,b6,b8,b9,rule,s0,s1]
     .linarith only[h0,h2,h3,h11,h17,h18,h26,h30,b1,b3,b6,b8,b9,rule,s1]
 .rcases br with ⟨⟨g0,g1,g2,g3,g4,g5,g6,g7⟩,hw,hv,hz⟩|⟨b0,b1,b2,b3,b4,b5⟩|⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9⟩
  .rcases hv with h|⟨e0,e1,e2⟩
   .omega
   .rcases hz with h|b0|b0
    .omega
    .rcases le_or_gt gg (-1) with s0|s0
     .linarith only[h17,h25,g0,s0]
     .linarith only[h0,h2,h11,h12,h18,h24,h30,h33,v1,g1,g2,e0,e1,e2,s0]
    .rcases le_or_gt gg (-1) with s0|s0
     .linarith only[h17,h25,g0,s0]
     .linarith only[h0,h2,h11,h12,h18,h24,h30,h33,v1,g1,g2,e0,e1,e2,s0]
  .rcases le_or_gt q (0) with s0|s0
   .linarith only[h0,h2,h11,h13,h17,h18,h21,h33,v0,v2,v5,b0,b1,b3,s0]
   .linarith only[h0,h2,h4,h11,h12,h17,h18,h20,h29,h33,v3,b1,b3,b4,b5,s0]
  .rcases new79 (by omega) (by omega) with rule|rule|rule
   .rcases le_or_gt ff (-1) with s0|s0
    .linarith only[h4,h8,h14,h23,v0,v2,s0]
    .rcases le_or_gt aa (0) with s1|s1
     .rcases le_or_gt q (2) with s2|s2
      .linarith only[h0,h2,h11,h17,h21,h22,h29,v0,v2,b0,b1,b3,b4,b6,s0,s1,s2]
      .rcases le_or_gt gg (0) with s3|s3
       .linarith only[h0,h2,h17,h20,h22,h25,h29,v0,v3,b1,b3,b4,b7,b8,s0,s1,s2,s3]
       .linarith only[h0,h2,h17,h22,h24,h29,v1,v2,v4,b1,b3,b4,b6,b8,s0,s1,s3]
     .linarith only[h18,v3,s1]
   .rcases le_or_gt aa (0) with s0|s0
    .rcases le_or_gt f (0) with s1|s1
     .linarith only[h4,v0,v2,rule,s1]
     .rcases le_or_gt q (2) with s2|s2
      .linarith only[h0,h2,h11,h17,h21,h29,v0,v2,b0,b1,b3,b4,b6,s0,s1,s2]
      .rcases le_or_gt gg (0) with s3|s3
       .linarith only[h0,h2,h17,h20,h25,h29,v0,v3,b1,b3,b4,b7,b8,s0,s1,s2,s3]
       .linarith only[h0,h2,h17,h24,h29,v1,v2,v4,b1,b3,b4,b6,b8,s0,s1,s3]
    .linarith only[h18,v3,s0]
   .linarith only[h1,h2,h11,h17,h18,h30,v3,v4,b0,b1,b3,b6,b8,rule]
private theorem cutR2603592{i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ}
 (p:HullMoving74 i b v k r e w a c j G f t q aa gg ff d tt u z)(new79:r+i<w->0<G->e=1\/a<=2*f+i\/f=r):
 0<=100000000*i-61816237*b-49845752*v+20243904*k+13895713*r-38183558*e-17939739*w+5783968*c+46271734*j-4044052*G+4044060*f+4044063*t+5*aa:=by
 obtain⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,vt,br⟩:=p
 rcases vt with v0|⟨v0,v1,v2,v3,v4,v5⟩
 .rcases br with ⟨⟨g0,g1,g2,g3,g4,g5,g6,g7⟩,hw,hv,hz⟩|⟨b0,b1,b2,b3,b4,b5⟩|⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9⟩
  .rcases hw with b0|b0
   .rcases le_or_gt gg (-1) with s0|s0
    .linarith only[h15,h17,h25,s0]
    .rcases le_or_gt q (-1) with s1|s1
     .linarith only[h1,h2,h5,h8,h9,h11,h12,h19,h21,h24,h30,g1,g2,b0,s0,s1]
     .rcases le_or_gt d (0) with s2|s2
      .rcases le_or_gt aa (-1) with s3|s3
       .linarith only[h9,h19,s3]
       .linarith only[h1,h2,h11,h20,h24,h29,h30,v0,g1,g2,g7,b0,s0,s1,s2,s3]
      .linarith only[h2,h8,h12,h14,h19,h20,h24,h28,h30,v0,g1,g2,g4,g5,s0,s1,s2]
   .rcases le_or_gt gg (-1) with s0|s0
    .linarith only[h15,h17,h25,s0]
    .rcases le_or_gt q (-1) with s1|s1
     .linarith only[h1,h2,h5,h8,h9,h11,h12,h19,h21,h24,h30,g1,g2,b0,s0,s1]
     .rcases le_or_gt d (0) with s2|s2
      .rcases le_or_gt aa (-1) with s3|s3
       .linarith only[h9,h19,s3]
       .linarith only[h1,h2,h11,h20,h24,h29,h30,v0,g1,g2,g7,b0,s0,s1,s2,s3]
      .linarith only[h2,h8,h12,h14,h19,h20,h24,h28,h30,v0,g1,g2,g4,g5,s0,s1,s2]
  .rcases le_or_gt tt (15) with s0|s0
   .rcases le_or_gt k (0) with s1|s1
    .linarith only[h2,h3,h9,h11,h13,h17,h19,h32,h33,b0,b1,b3,b5,s0,s1]
    .linarith only[h1,h2,h9,h11,h13,h17,h19,h33,v0,b0,b1,b3,b5,s1]
   .linarith only[h1,h2,h6,h9,h11,h12,h17,h19,h31,v0,b0,b1,b3,b5,s0]
  .rcases new79 (by omega) (by omega) with rule|rule|rule
   .rcases le_or_gt aa (-1) with s0|s0
    .linarith only[h9,h19,s0]
    .rcases le_or_gt q (2) with s1|s1
     .rcases le_or_gt r (25) with s2|s2
      .linarith only[h3,h4,h9,h11,h12,h17,h21,h29,b0,b1,b4,b6,rule,s0,s1,s2]
      .rcases le_or_gt k (19) with s3|s3
       .rcases le_or_gt q (1) with s4|s4
        .linarith only[h1,h3,h4,h9,h11,h21,b0,b5,b6,s4]
        .rcases le_or_gt b (0) with s5|s5
         .linarith only[h3,h11,h12,h14,h17,h20,h29,b1,b4,b7,rule,s0,s2,s3,s4,s5]
         .rcases le_or_gt w (39) with s6|s6
          .linarith only[h2,h12,h14,h17,h20,h29,v0,b1,b3,b4,b7,s0,s2,s4,s5,s6]
          .linarith only[h2,h3,h11,h12,h14,h17,h21,h29,b1,b3,b4,b7,s0,s1,s5,s6]
       .linarith only[h1,h2,h11,h12,h14,h17,h21,h29,v0,b1,b4,b7,rule,s0,s1,s3]
     .rcases le_or_gt gg (0) with s2|s2
      .rcases le_or_gt r (21) with s3|s3
       .linarith only[h2,h3,h4,h9,h14,h17,h20,h29,b1,b4,b7,b8,rule,s0,s1,s3]
       .rcases le_or_gt d (10) with s4|s4
        .rcases le_or_gt tt (4) with s5|s5
         .linarith only[h1,h2,h17,h19,h20,h25,h29,h32,v0,b1,b4,b7,b9,rule,s1,s2,s3,s5]
         .linarith only[h1,h2,h17,h19,h20,h25,h29,h31,v0,b1,b7,b9,rule,s1,s2,s3,s4,s5]
        .linarith only[h0,h2,h14,h17,h19,h20,h25,h28,v0,b1,b4,b7,rule,s1,s2,s3,s4]
      .linarith only[h1,h2,h9,h11,h12,h17,h24,h29,b1,b4,b6,b8,b9,rule,s0,s2]
   .rcases le_or_gt aa (-1) with s0|s0
    .linarith only[h9,h19,s0]
    .rcases le_or_gt q (2) with s1|s1
     .rcases le_or_gt r (25) with s2|s2
      .linarith only[h3,h4,h9,h11,h17,h21,h29,b0,b1,b3,b4,b6,rule,s0,s1,s2]
      .rcases le_or_gt k (19) with s3|s3
       .rcases le_or_gt q (1) with s4|s4
        .linarith only[h1,h3,h4,h9,h11,h21,b0,b5,b6,s4]
        .rcases le_or_gt i (0) with s5|s5
         .linarith only[h1,h3,h11,h20,s2,s3,s4,s5]
         .rcases le_or_gt ff (-1) with s6|s6
          .linarith only[h3,h4,h8,h9,h23,rule,s6]
          .linarith only[h2,h3,h11,h17,h19,h21,h22,h29,b0,b1,b3,b4,b7,s1,s2,s5,s6]
       .linarith only[h1,h2,h9,h11,h17,h21,h29,v0,b1,b3,b4,b7,rule,s0,s1,s3]
     .rcases le_or_gt gg (0) with s2|s2
      .rcases le_or_gt d (10) with s3|s3
       .rcases le_or_gt r (21) with s4|s4
        .linarith only[h2,h3,h9,h17,h20,h29,b0,b1,b3,b4,b6,b8,s0,s1,s3,s4]
        .rcases le_or_gt k (26) with s5|s5
         .rcases le_or_gt i (0) with s6|s6
          .linarith only[h7,h17,h20,h25,b9,s1,s2,s4,s5,s6]
          .rcases le_or_gt tt (4) with s7|s7
           .linarith only[h2,h17,h19,h20,h25,h29,h32,v0,b1,b3,b4,b7,b9,s1,s2,s4,s6,s7]
           .linarith only[h2,h17,h19,h20,h25,h29,h31,v0,b1,b3,b7,b9,s1,s2,s3,s4,s6,s7]
         .rcases le_or_gt q (3) with s6|s6
          .rcases le_or_gt tt (4) with s7|s7
           .linarith only[h1,h2,h17,h19,h21,h29,h32,v0,b0,b1,b3,b4,b7,s4,s5,s6,s7]
           .linarith only[h1,h2,h17,h19,h21,h29,h31,v0,b0,b1,b3,b7,s3,s4,s5,s6,s7]
          .linarith only[h1,h2,h17,h19,h20,h25,h29,v0,b1,b3,b4,b7,b9,s2,s3,s4,s6]
       .linarith only[h1,h2,h9,h17,h20,h25,h28,v0,b1,b3,b4,b7,rule,s0,s1,s2,s3]
      .rcases le_or_gt tt (15) with s3|s3
       .linarith only[h1,h2,h3,h9,h11,h17,h24,h29,h32,b1,b3,b4,b6,b8,s0,s2,s3]
       .linarith only[h1,h2,h3,h9,h11,h17,h24,h31,b1,b3,b7,b8,rule,s0,s2,s3]
   .rcases le_or_gt q (2) with s0|s0
    .linarith only[h1,h2,h3,h9,h11,h17,h19,h21,h30,b0,b1,b3,b6,rule,s0]
    .rcases le_or_gt z (1) with s1|s1
     .linarith only[h1,h2,h17,h19,h20,h27,h30,v0,b1,b3,b7,b8,b9,rule,s0,s1]
     .linarith only[h1,h2,h3,h9,h11,h17,h19,h26,h30,b1,b3,b6,b8,rule,s1]
 .rcases br with ⟨⟨g0,g1,g2,g3,g4,g5,g6,g7⟩,hw,hv,hz⟩|⟨b0,b1,b2,b3,b4,b5⟩|⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9⟩
  .rcases hv with h|⟨e0,e1,e2⟩
   .omega
   .rcases hz with h|b0|b0
    .omega
    .rcases le_or_gt gg (-1) with s0|s0
     .linarith only[h17,h25,g0,s0]
     .linarith only[h1,h2,h11,h12,h19,h24,h30,v1,v2,g1,g2,e0,e1,e2,s0]
    .rcases le_or_gt gg (-1) with s0|s0
     .linarith only[h17,h25,g0,s0]
     .linarith only[h1,h2,h11,h12,h19,h24,h30,v1,v2,g1,g2,e0,e1,e2,s0]
  .linarith only[h1,h2,h11,h13,h17,h19,h33,v1,v2,v5,b0,b1,b3,b5]
  .rcases new79 (by omega) (by omega) with rule|rule|rule
   .rcases le_or_gt ff (-1) with s0|s0
    .linarith only[h4,h8,h14,h23,v0,v2,s0]
    .rcases le_or_gt q (2) with s1|s1
     .linarith only[h1,h2,h11,h17,h19,h21,h22,h29,v2,v4,b0,b1,b4,b6,rule,s0,s1]
     .rcases le_or_gt gg (0) with s2|s2
      .linarith only[h1,h2,h17,h19,h20,h22,h25,h29,v0,v3,b1,b4,b7,b8,rule,s0,s1,s2]
      .linarith only[h1,h2,h11,h17,h19,h22,h24,h29,v2,v4,b1,b4,b6,b8,rule,s0,s2]
   .rcases le_or_gt f (0) with s0|s0
    .linarith only[h4,v0,v2,rule,s0]
    .rcases le_or_gt q (2) with s1|s1
     .linarith only[h1,h2,h11,h17,h19,h21,h29,v2,v4,b0,b1,b3,b4,b6,s0,s1]
     .rcases le_or_gt gg (0) with s2|s2
      .linarith only[h1,h2,h17,h19,h20,h25,h29,v0,v3,b1,b3,b4,b7,b8,s0,s1,s2]
      .linarith only[h1,h2,h11,h17,h19,h24,h29,v2,v4,b1,b3,b4,b6,b8,s0,s2]
   .rcases le_or_gt q (2) with s0|s0
    .linarith only[h1,h2,h11,h17,h19,h21,h30,v2,v4,b0,b1,b3,b6,rule,s0]
    .rcases le_or_gt z (1) with s1|s1
     .linarith only[h1,h2,h17,h19,h20,h27,h30,v0,v3,b1,b3,b7,b8,rule,s0,s1]
     .linarith only[h1,h2,h11,h17,h19,h26,h30,v2,v4,b1,b3,b6,b8,rule,s1]
private theorem cutR2603628{i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ}
 (p:HullMoving74 i b v k r e w a c j G f t q aa gg ff d tt u z)(new79:r+i<w->0<G->e=1\/a<=2*f+i\/f=r):
 0<=100000000*i-61638710*b-49660227*v+20360844*k+13911419*r-38361085*e-18000327*w+5817380*c+46539025*j-4088934*G+4088942*f+4088945*t+5*aa:=by
 obtain⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,vt,br⟩:=p
 rcases vt with v0|⟨v0,v1,v2,v3,v4,v5⟩
 .rcases br with ⟨⟨g0,g1,g2,g3,g4,g5,g6,g7⟩,hw,hv,hz⟩|⟨b0,b1,b2,b3,b4,b5⟩|⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9⟩
  .rcases hw with b0|b0
   .rcases le_or_gt gg (-1) with s0|s0
    .linarith only[h15,h17,h25,s0]
    .rcases le_or_gt q (-1) with s1|s1
     .linarith only[h1,h2,h5,h8,h9,h11,h12,h19,h21,h24,h30,g1,g2,b0,s0,s1]
     .rcases le_or_gt d (0) with s2|s2
      .rcases le_or_gt aa (-1) with s3|s3
       .linarith only[h9,h19,s3]
       .linarith only[h1,h2,h11,h20,h24,h29,h30,v0,g1,g2,g7,b0,s0,s1,s2,s3]
      .linarith only[h2,h8,h12,h14,h19,h20,h24,h28,h30,v0,g1,g2,g4,g5,s0,s1,s2]
   .rcases le_or_gt gg (-1) with s0|s0
    .linarith only[h15,h17,h25,s0]
    .rcases le_or_gt q (-1) with s1|s1
     .linarith only[h1,h2,h5,h8,h9,h11,h12,h19,h21,h24,h30,g1,g2,b0,s0,s1]
     .rcases le_or_gt d (0) with s2|s2
      .rcases le_or_gt aa (-1) with s3|s3
       .linarith only[h9,h19,s3]
       .linarith only[h1,h2,h11,h20,h24,h29,h30,v0,g1,g2,g7,b0,s0,s1,s2,s3]
      .linarith only[h2,h8,h12,h14,h19,h20,h24,h28,h30,v0,g1,g2,g4,g5,s0,s1,s2]
  .rcases le_or_gt tt (15) with s0|s0
   .rcases le_or_gt k (0) with s1|s1
    .linarith only[h2,h3,h9,h11,h13,h17,h19,h32,h33,b0,b1,b3,b5,s0,s1]
    .rcases le_or_gt q (0) with s2|s2
     .linarith only[h1,h2,h9,h11,h13,h17,h19,h21,h33,v0,b0,b1,b3,s1,s2]
     .linarith only[h1,h2,h9,h11,h12,h17,h19,h20,h29,v0,b0,b1,b3,b4,b5,s2]
   .linarith only[h1,h2,h6,h9,h11,h12,h17,h19,h31,v0,b0,b1,b3,b5,s0]
  .rcases new79 (by omega) (by omega) with rule|rule|rule
   .rcases le_or_gt aa (-1) with s0|s0
    .linarith only[h9,h19,s0]
    .rcases le_or_gt q (2) with s1|s1
     .rcases le_or_gt r (25) with s2|s2
      .linarith only[h3,h4,h9,h11,h12,h17,h21,h29,b0,b1,b4,b6,rule,s0,s1,s2]
      .rcases le_or_gt k (19) with s3|s3
       .rcases le_or_gt q (1) with s4|s4
        .linarith only[h1,h3,h4,h9,h11,h21,b0,b5,b6,s4]
        .rcases le_or_gt b (0) with s5|s5
         .linarith only[h3,h11,h12,h14,h17,h20,h29,b1,b4,b7,rule,s0,s2,s3,s4,s5]
         .rcases le_or_gt w (39) with s6|s6
          .linarith only[h2,h12,h14,h17,h20,h29,v0,b1,b3,b4,b7,s0,s2,s4,s5,s6]
          .linarith only[h2,h3,h11,h12,h14,h17,h21,h29,b1,b3,b4,b7,s0,s1,s5,s6]
       .linarith only[h1,h2,h11,h12,h14,h17,h21,h29,v0,b1,b4,b7,rule,s0,s1,s3]
     .rcases le_or_gt gg (0) with s2|s2
      .rcases le_or_gt r (21) with s3|s3
       .linarith only[h2,h3,h4,h9,h14,h17,h20,h29,b1,b4,b7,b8,rule,s0,s1,s3]
       .rcases le_or_gt d (10) with s4|s4
        .rcases le_or_gt tt (4) with s5|s5
         .linarith only[h1,h2,h17,h19,h20,h25,h29,h32,v0,b1,b4,b7,b9,rule,s1,s2,s3,s5]
         .linarith only[h1,h2,h17,h19,h20,h25,h29,h31,v0,b1,b7,b9,rule,s1,s2,s3,s4,s5]
        .linarith only[h0,h2,h14,h17,h19,h20,h25,h28,v0,b1,b4,b7,rule,s1,s2,s3,s4]
      .linarith only[h1,h2,h9,h11,h12,h17,h24,h29,b1,b4,b6,b8,b9,rule,s0,s2]
   .rcases le_or_gt aa (-1) with s0|s0
    .linarith only[h9,h19,s0]
    .rcases le_or_gt q (2) with s1|s1
     .rcases le_or_gt r (25) with s2|s2
      .linarith only[h3,h4,h9,h11,h17,h21,h29,b0,b1,b3,b4,b6,rule,s0,s1,s2]
      .rcases le_or_gt k (19) with s3|s3
       .rcases le_or_gt q (1) with s4|s4
        .linarith only[h1,h3,h4,h9,h11,h21,b0,b5,b6,s4]
        .rcases le_or_gt i (0) with s5|s5
         .linarith only[h1,h3,h11,h20,s2,s3,s4,s5]
         .rcases le_or_gt ff (-1) with s6|s6
          .linarith only[h3,h4,h8,h9,h23,rule,s6]
          .linarith only[h2,h3,h11,h17,h19,h21,h22,h29,b0,b1,b3,b4,b7,s1,s2,s5,s6]
       .linarith only[h1,h2,h9,h11,h17,h21,h29,v0,b1,b3,b4,b7,rule,s0,s1,s3]
     .rcases le_or_gt gg (0) with s2|s2
      .rcases le_or_gt d (10) with s3|s3
       .rcases le_or_gt r (21) with s4|s4
        .linarith only[h2,h3,h9,h17,h20,h29,b0,b1,b3,b4,b6,b8,s0,s1,s3,s4]
        .rcases le_or_gt k (26) with s5|s5
         .rcases le_or_gt i (0) with s6|s6
          .linarith only[h7,h17,h20,h25,b9,s1,s2,s4,s5,s6]
          .rcases le_or_gt tt (4) with s7|s7
           .linarith only[h2,h17,h19,h20,h25,h29,h32,v0,b1,b3,b4,b7,b9,s1,s2,s4,s6,s7]
           .linarith only[h2,h17,h19,h20,h25,h29,h31,v0,b1,b3,b7,b9,s1,s2,s3,s4,s6,s7]
         .rcases le_or_gt q (3) with s6|s6
          .rcases le_or_gt tt (4) with s7|s7
           .linarith only[h1,h2,h17,h19,h21,h29,h32,v0,b0,b1,b3,b4,b7,s4,s5,s6,s7]
           .linarith only[h1,h2,h17,h19,h21,h29,h31,v0,b0,b1,b3,b7,s3,s4,s5,s6,s7]
          .linarith only[h1,h2,h17,h19,h20,h25,h29,v0,b1,b3,b4,b7,b9,s2,s3,s4,s6]
       .linarith only[h1,h2,h9,h17,h20,h25,h28,v0,b1,b3,b4,b7,rule,s0,s1,s2,s3]
      .rcases le_or_gt tt (15) with s3|s3
       .linarith only[h1,h2,h3,h9,h11,h17,h24,h29,h32,b1,b3,b4,b6,b8,s0,s2,s3]
       .linarith only[h1,h2,h3,h9,h11,h17,h24,h31,b1,b3,b7,b8,rule,s0,s2,s3]
   .rcases le_or_gt q (2) with s0|s0
    .linarith only[h1,h2,h3,h9,h11,h17,h19,h21,h30,b0,b1,b3,b6,rule,s0]
    .rcases le_or_gt z (1) with s1|s1
     .linarith only[h1,h2,h17,h19,h20,h27,h30,v0,b1,b3,b7,b8,b9,rule,s0,s1]
     .linarith only[h1,h2,h3,h9,h11,h17,h19,h26,h30,b1,b3,b6,b8,rule,s1]
 .rcases br with ⟨⟨g0,g1,g2,g3,g4,g5,g6,g7⟩,hw,hv,hz⟩|⟨b0,b1,b2,b3,b4,b5⟩|⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9⟩
  .rcases hv with h|⟨e0,e1,e2⟩
   .omega
   .rcases hz with h|b0|b0
    .omega
    .rcases le_or_gt gg (-1) with s0|s0
     .linarith only[h17,h25,g0,s0]
     .linarith only[h1,h2,h11,h12,h19,h24,h30,v1,v2,g1,g2,e0,e1,e2,s0]
    .rcases le_or_gt gg (-1) with s0|s0
     .linarith only[h17,h25,g0,s0]
     .linarith only[h1,h2,h11,h12,h19,h24,h30,v1,v2,g1,g2,e0,e1,e2,s0]
  .linarith only[h1,h2,h11,h13,h17,h19,h33,v1,v2,v5,b0,b1,b3,b5]
  .rcases new79 (by omega) (by omega) with rule|rule|rule
   .rcases le_or_gt ff (-1) with s0|s0
    .linarith only[h4,h8,h14,h23,v0,v2,s0]
    .rcases le_or_gt q (2) with s1|s1
     .linarith only[h1,h2,h11,h17,h19,h21,h22,h29,v2,v4,b0,b1,b4,b6,rule,s0,s1]
     .rcases le_or_gt gg (0) with s2|s2
      .linarith only[h1,h2,h17,h19,h20,h22,h25,h29,v0,v3,b1,b4,b7,b8,rule,s0,s1,s2]
      .linarith only[h1,h2,h11,h17,h19,h22,h24,h29,v2,v4,b1,b4,b6,b8,rule,s0,s2]
   .rcases le_or_gt f (0) with s0|s0
    .linarith only[h4,v0,v2,rule,s0]
    .rcases le_or_gt q (2) with s1|s1
     .linarith only[h1,h2,h11,h17,h19,h21,h29,v2,v4,b0,b1,b3,b4,b6,s0,s1]
     .rcases le_or_gt gg (0) with s2|s2
      .linarith only[h1,h2,h17,h19,h20,h25,h29,v0,v3,b1,b3,b4,b7,b8,s0,s1,s2]
      .linarith only[h1,h2,h11,h17,h19,h24,h29,v2,v4,b1,b3,b4,b6,b8,s0,s2]
   .rcases le_or_gt q (2) with s0|s0
    .linarith only[h1,h2,h11,h17,h19,h21,h30,v2,v4,b0,b1,b3,b6,rule,s0]
    .rcases le_or_gt z (1) with s1|s1
     .linarith only[h1,h2,h17,h19,h20,h27,h30,v0,v3,b1,b3,b7,b8,rule,s0,s1]
     .linarith only[h1,h2,h11,h17,h19,h26,h30,v2,v4,b1,b3,b6,b8,rule,s1]
private theorem cutR2603630{i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ}
 (p:HullMoving74 i b v k r e w a c j G f t q aa gg ff d tt u z)(new79:r+i<w->0<G->e=1\/a<=2*f+i\/f=r):
 0<=100000000*i-57025491*b-49655542*v+20223781*k+13862720*r-38132815*e-17909119*w+5778219*c+46225739*j-4046426*G+4046434*f+4046437*t+5*aa:=by
 obtain⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,vt,br⟩:=p
 rcases vt with v0|⟨v0,v1,v2,v3,v4,v5⟩
 .rcases br with ⟨⟨g0,g1,g2,g3,g4,g5,g6,g7⟩,hw,hv,hz⟩|⟨b0,b1,b2,b3,b4,b5⟩|⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9⟩
  .rcases hw with b0|b0
   .rcases le_or_gt gg (-1) with s0|s0
    .linarith only[h15,h17,h25,s0]
    .rcases le_or_gt q (-1) with s1|s1
     .linarith only[h1,h2,h5,h8,h9,h11,h12,h19,h21,h24,h30,g1,g2,b0,s0,s1]
     .rcases le_or_gt d (0) with s2|s2
      .rcases le_or_gt aa (-1) with s3|s3
       .linarith only[h9,h19,s3]
       .linarith only[h1,h2,h11,h20,h24,h29,h30,v0,g1,g2,g7,b0,s0,s1,s2,s3]
      .linarith only[h2,h8,h12,h14,h19,h20,h24,h28,h30,v0,g1,g2,g4,g5,s0,s1,s2]
   .rcases le_or_gt gg (-1) with s0|s0
    .linarith only[h15,h17,h25,s0]
    .rcases le_or_gt q (-1) with s1|s1
     .linarith only[h1,h2,h5,h8,h9,h11,h12,h19,h21,h24,h30,g1,g2,b0,s0,s1]
     .rcases le_or_gt d (0) with s2|s2
      .rcases le_or_gt aa (-1) with s3|s3
       .linarith only[h9,h19,s3]
       .linarith only[h1,h2,h11,h20,h24,h29,h30,v0,g1,g2,g7,b0,s0,s1,s2,s3]
      .linarith only[h2,h8,h12,h14,h19,h20,h24,h28,h30,v0,g1,g2,g4,g5,s0,s1,s2]
  .rcases le_or_gt tt (15) with s0|s0
   .rcases le_or_gt k (0) with s1|s1
    .linarith only[h2,h3,h9,h11,h13,h17,h19,h32,h33,b0,b1,b3,b5,s0,s1]
    .rcases le_or_gt q (0) with s2|s2
     .linarith only[h1,h2,h9,h11,h13,h17,h19,h21,h33,v0,b0,b1,b3,s1,s2]
     .linarith only[h1,h2,h9,h11,h12,h17,h19,h20,h29,v0,b0,b1,b3,b4,b5,s2]
   .linarith only[h1,h2,h6,h9,h11,h12,h17,h19,h31,v0,b0,b1,b3,b5,s0]
  .rcases new79 (by omega) (by omega) with rule|rule|rule
   .rcases le_or_gt aa (-1) with s0|s0
    .linarith only[h9,h19,s0]
    .rcases le_or_gt q (2) with s1|s1
     .rcases le_or_gt r (25) with s2|s2
      .linarith only[h3,h4,h9,h11,h12,h17,h21,h29,b0,b1,b4,b6,rule,s0,s1,s2]
      .rcases le_or_gt k (19) with s3|s3
       .rcases le_or_gt q (1) with s4|s4
        .linarith only[h1,h3,h4,h9,h11,h21,b0,b5,b6,s4]
        .rcases le_or_gt b (0) with s5|s5
         .linarith only[h3,h11,h12,h14,h17,h20,h29,b1,b4,b7,rule,s0,s2,s3,s4,s5]
         .linarith only[h2,h3,h11,h12,h14,h17,h21,h29,b1,b3,b4,b7,s0,s1,s2,s5]
       .linarith only[h1,h2,h11,h12,h14,h17,h21,h29,v0,b1,b4,b7,rule,s0,s1,s3]
     .rcases le_or_gt gg (0) with s2|s2
      .rcases le_or_gt r (21) with s3|s3
       .linarith only[h2,h3,h9,h12,h17,h20,h29,b0,b1,b4,b6,b8,rule,s0,s1,s3]
       .rcases le_or_gt w (43) with s4|s4
        .linarith only[h1,h2,h12,h14,h17,h20,h29,v0,b1,b4,b7,rule,s0,s1,s3,s4]
        .rcases le_or_gt d (10) with s5|s5
         .linarith only[h2,h17,h19,h20,h25,h29,v0,b1,b4,b7,b9,rule,s1,s2,s3,s4,s5]
         .linarith only[h2,h14,h17,h19,h20,h25,h28,v0,b1,b4,b7,b9,rule,s1,s2,s4,s5]
      .linarith only[h1,h2,h9,h11,h12,h17,h24,h29,b1,b4,b6,b8,b9,rule,s0,s2]
   .rcases le_or_gt aa (-1) with s0|s0
    .linarith only[h9,h19,s0]
    .rcases le_or_gt q (2) with s1|s1
     .rcases le_or_gt k (19) with s2|s2
      .rcases le_or_gt r (25) with s3|s3
       .linarith only[h3,h4,h9,h11,h17,h21,h29,b0,b1,b3,b4,b6,rule,s0,s1,s3]
       .rcases le_or_gt q (1) with s4|s4
        .linarith only[h1,h3,h4,h9,h11,h21,b0,b5,b6,s4]
        .rcases le_or_gt b (0) with s5|s5
         .linarith only[h3,h9,h11,h17,h20,h29,b1,b3,b4,b7,rule,s0,s2,s3,s4,s5]
         .linarith only[h2,h3,h9,h11,h17,h21,h29,b1,b3,b4,b7,rule,s0,s1,s3,s5]
      .linarith only[h1,h2,h9,h11,h17,h21,h29,v0,b1,b3,b4,b7,rule,s0,s1,s2]
     .rcases le_or_gt gg (0) with s2|s2
      .rcases le_or_gt d (10) with s3|s3
       .rcases le_or_gt r (21) with s4|s4
        .linarith only[h2,h3,h9,h17,h20,h29,b0,b1,b3,b4,b6,b8,s0,s1,s3,s4]
        .rcases le_or_gt k (26) with s5|s5
         .rcases le_or_gt j (0) with s6|s6
          .linarith only[h3,h17,h20,h25,b1,b3,b9,s1,s2,s4,s5,s6]
          .linarith only[h2,h17,h19,h20,h25,h29,v0,b1,b4,b7,b9,s1,s2,s3,s4,s5,s6]
         .rcases le_or_gt q (3) with s6|s6
          .rcases le_or_gt tt (4) with s7|s7
           .linarith only[h1,h2,h17,h19,h21,h29,h32,v0,b0,b1,b3,b4,b7,s4,s5,s6,s7]
           .linarith only[h1,h2,h17,h19,h21,h29,h31,v0,b0,b1,b3,b7,s3,s4,s5,s6,s7]
          .linarith only[h1,h2,h17,h19,h20,h25,h29,v0,b1,b3,b4,b7,b9,s2,s3,s4,s6]
       .linarith only[h1,h2,h9,h17,h20,h25,h28,v0,b1,b3,b4,b7,rule,s0,s1,s2,s3]
      .rcases le_or_gt tt (15) with s3|s3
       .linarith only[h1,h2,h3,h9,h11,h17,h24,h29,h32,b1,b3,b4,b6,b8,s0,s2,s3]
       .linarith only[h1,h2,h3,h9,h11,h17,h24,h31,b1,b3,b7,b8,rule,s0,s2,s3]
   .rcases le_or_gt q (2) with s0|s0
    .linarith only[h1,h2,h3,h9,h11,h17,h19,h21,h30,b0,b1,b3,b6,rule,s0]
    .rcases le_or_gt z (1) with s1|s1
     .linarith only[h1,h2,h17,h19,h20,h27,h30,v0,b1,b3,b7,b8,b9,rule,s0,s1]
     .linarith only[h1,h2,h3,h9,h11,h17,h19,h26,h30,b1,b3,b6,b8,rule,s1]
 .rcases br with ⟨⟨g0,g1,g2,g3,g4,g5,g6,g7⟩,hw,hv,hz⟩|⟨b0,b1,b2,b3,b4,b5⟩|⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9⟩
  .rcases hv with h|⟨e0,e1,e2⟩
   .omega
   .rcases hz with h|b0|b0
    .omega
    .rcases le_or_gt gg (-1) with s0|s0
     .linarith only[h17,h25,g0,s0]
     .linarith only[h1,h2,h11,h12,h19,h24,h30,v1,v2,g1,g2,e0,e1,e2,s0]
    .rcases le_or_gt gg (-1) with s0|s0
     .linarith only[h17,h25,g0,s0]
     .linarith only[h1,h2,h11,h12,h19,h24,h30,v1,v2,g1,g2,e0,e1,e2,s0]
  .linarith only[h1,h2,h11,h13,h17,h19,h33,v1,v2,v5,b0,b1,b3,b5]
  .rcases new79 (by omega) (by omega) with rule|rule|rule
   .rcases le_or_gt ff (-1) with s0|s0
    .linarith only[h4,h8,h14,h23,v0,v2,s0]
    .rcases le_or_gt q (2) with s1|s1
     .linarith only[h1,h2,h11,h17,h19,h21,h22,h29,v2,v4,b0,b1,b4,b6,rule,s0,s1]
     .rcases le_or_gt gg (0) with s2|s2
      .linarith only[h1,h2,h17,h19,h20,h22,h25,h29,v0,v3,b1,b4,b7,b8,rule,s0,s1,s2]
      .linarith only[h1,h2,h11,h17,h19,h22,h24,h29,v2,v4,b1,b4,b6,b8,rule,s0,s2]
   .rcases le_or_gt f (0) with s0|s0
    .linarith only[h4,v0,v2,rule,s0]
    .rcases le_or_gt q (2) with s1|s1
     .linarith only[h1,h2,h11,h17,h19,h21,h29,v2,v4,b0,b1,b3,b4,b6,s0,s1]
     .rcases le_or_gt gg (0) with s2|s2
      .linarith only[h1,h2,h17,h19,h20,h25,h29,v0,v3,b1,b3,b4,b7,b8,s0,s1,s2]
      .linarith only[h1,h2,h11,h17,h19,h24,h29,v2,v4,b1,b3,b4,b6,b8,s0,s2]
   .rcases le_or_gt q (2) with s0|s0
    .linarith only[h1,h2,h11,h17,h19,h21,h30,v2,v4,b0,b1,b3,b6,rule,s0]
    .rcases le_or_gt z (1) with s1|s1
     .linarith only[h1,h2,h17,h19,h20,h27,h30,v0,v3,b1,b3,b7,b8,rule,s0,s1]
     .linarith only[h1,h2,h11,h17,h19,h26,h30,v2,v4,b1,b3,b6,b8,rule,s1]
theorem EvenLine74.point{i b v k r₀ e w a c j G f t:ℤ}(d:EvenLine74){flat:Bool}
 (new79:r₀+i<w->0<G->e=1\/a<=2*f+i\/f=r₀)
 (ok:d.eligible flat)(p:PointEven74 i b v k r₀ e w a c j G f)
 (h0:flat=true->(a-w-r₀)%2=0/\(r₀-f)%4=0/\t=a%2)
 (h1:flat=false->0<=t/\t%2=0/\a+G-w-f<=t+1/\(G=0\/(r₀-f)/2-(r₀-f)/2%2<=t)):
 0<=d.val i b v k r₀ e w c j G f t (a/2):=by
 unfold eligible at ok
 cases flat
 ·rw[if_neg (by decide)] at ok
  have hd:=ok.2
  by_cases cut80x0:d.r=11669680
  ·rw[if_pos cut80x0] at hd
   subst d
   simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg]
   linarith only[cutR2603571 (p.uAA1 (h1 rfl)) new79]
  rw[if_neg cut80x0] at hd
  by_cases cut80x1:d.r=12209019
  ·rw[if_pos cut80x1] at hd
   subst d
   simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg]
   linarith only[cutR2603589 (p.uAA1 (h1 rfl)) new79]
  rw[if_neg cut80x1] at hd
  by_cases cut80x2:d.r=13895713
  ·rw[if_pos cut80x2] at hd
   subst d
   simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg]
   linarith only[cutR2603592 (p.uAA1 (h1 rfl)) new79]
  rw[if_neg cut80x2] at hd
  by_cases cut80x3:d.r=13911419
  ·rw[if_pos cut80x3] at hd
   subst d
   simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg]
   linarith only[cutR2603628 (p.uAA1 (h1 rfl)) new79]
  rw[if_neg cut80x3] at hd
  by_cases cut80x4:d.r=13862720
  ·rw[if_pos cut80x4] at hd
   subst d
   simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg]
   linarith only[cutR2603630 (p.uAA1 (h1 rfl)) new79]
  rw[if_neg cut80x4] at hd
  split at hd
  ·subst d
   simp only[val,zero_mul,add_zero]
   linarith only[lowB301x79 p (h1 rfl)]
  split at hd
  ·subst d
   simp only[val,zero_mul,add_zero]
   linarith only[lowB302x79 p (h1 rfl)]
  split at hd
  ·subst d
   simp only[val,zero_mul,add_zero]
   linarith only[lowB305x79 p (h1 rfl)]
  by_cases r79:d.r=25750000
  ·rw [if_pos r79] at hd
   subst d
   simp only[val,zero_mul,add_zero]
   linarith only[pointLow341x79 p (h1 rfl)]
  rw [if_neg r79] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  ·simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut0 (h1 rfl)
  ·simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut1 (h1 rfl)
  ·simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut2 (h1 rfl)
  ·simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut3 (h1 rfl)
  ·simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut4 (h1 rfl)
  ·simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut5 (h1 rfl)
  ·simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg];linarith only[p.ez0 (h1 rfl)]
  ·simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg];linarith only[p.ez1 (h1 rfl)]
  ·simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg];linarith only[p.fst.1]
  ·simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg];linarith only[p.bill78 (h1 rfl)]
 rw[if_pos rfl] at ok
 subst d
 simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg]
 linarith only[flatPrice76 (p.uCN5 (h0 rfl))]
theorem easy76{H i b v k r e w a c j G f t:ℤ}(hH:H=64\/H=128\/H=256)(p:PointEven76 H i b v k r e w a c j G f)
 (h:0<=t/\t%2=0/\a+G-w-f<=t+1/\(G=0\/(r-f)/2-(r-f)/2%2<=t)):
 0<=2*i+r-G+f+t-2*(a/2):=by
 obtain⟨B,_,O,F,C⟩:=p
 have ev:G%2=0:=by rcases hH with rfl|rfl|rfl<;>omega
 clear O
 rcases C with C|⟨_,_,_,C|C⟩
 ·omega
 ·omega
 ·omega
theorem flat76{H i b v k r e w a c j G f t:ℤ}(hH:H=64\/H=128\/H=256)(p:PointEven76 H i b v k r e w a c j G f)
 (h:(a-w-r)%2=0/\(r-f)%4=0/\t=a%2):
 0<=4*i-4*b+k+r-w+c-2*t:=by
 obtain⟨B,V,O,F,C⟩:=p
 rcases hH with rfl|rfl|rfl<;>rcases C with C|⟨_,_,_,C|C⟩<;>omega
private theorem pricePair78{i b v k r e w a c j G f:ℤ}
 (p:PointEven76 128 i b v k r e w a c j G f):
 0<=50*i-50*b-84*v+25*k+17*r-6*e-24*w+6*c+26*j+14*(a/2) /\
 0<=8*i-14*v+4*k+3*r-5*e-4*w+c+4*j:=by
 obtain⟨B,V,O,F,C⟩:=p
 have kn:(k-r+w)%64=0:=by exact O.2.2.2
 have cn:=O.1
 have ch:=O.2.2.1
 have cl:0<=c:=by
  have hg:=O.2.1
  clear*-cn hg ch
  omega
 have gc:G<=c+128:=by clear*-ch;omega
 have re:e<=r:=by clear*-B F;omega
 have pr:r=e\/e+2<=r:=by clear*-F re;omega
 have card:k-r+w<=-64\/k-r+w=0\/64<=k-r+w:=by clear*-kn;omega
 rcases C with C|⟨ge,je,iv,h|h⟩
 ·clear F gc O kn ch cn
  rcases card with h|h|h<;>lia
 ·clear F gc O kn ch cn
  rcases card with h|h|h<;>lia
 ·have rp:(r-e)%2=0:=by clear*-F;omega
  have gs:G=128\/256<=c:=by
   have hg:=O.2.1
   clear*-ge gc hg ch
   have:G=128\/G=256\/384<=G:=by omega
   rcases this with gg|gg|gg
   ·exact Or.inl gg
   ·right
    rw [gg] at ch
    omega
   ·omega
  have cutG:G<=256\/G=384\/512<=G:=by have hg:=O.2.1;clear*-hg;omega
  clear card pr F ch cn O
  rcases gs with gs|gs
  ·have cut:k-r+w<=64\/k-r+w=128\/k-r+w=192\/256<=k-r+w:=by clear*-kn;omega
   clear cutG
   clear kn
   rcases cut with hh|hh|hh|hh
   ·clear rp;lia
   ·have rr:r-e<=100\/r-e=102\/104<=r-e:=by clear*-rp;omega
    clear rp
    rcases rr with rr|rr|rr<;>lia
   ·have rr:r-e<=84\/r-e=86\/r-e=88\/90<=r-e:=by clear*-rp;omega
    clear rp
    rcases rr with rr|rr|rr|rr<;>lia
   ·clear rp;lia
  ·have cut:k-r+w<=448\/k-r+w=512\/576<=k-r+w:=by clear*-kn;omega
   have rr:r-e<=254\/256<=r-e:=by clear*-rp;omega
   clear kn rp
   rcases cut with hh|hh|hh
   ·clear cutG;lia
   ·rcases cutG with hu|hu|hu<;>lia
   ·clear cutG;lia
private theorem pointCost256{i b v k r e w a c j G f:ℤ}
 (p:PointEven76 256 i b v k r e w a c j G f):
 0<=8*i-6*b-14*v+4*k+3*r-5*e-4*w+c+8*j /\
 0<=8*i-2*b-14*v+4*k+3*r-e-4*w+c:=by
 obtain⟨B,V,⟨ng,dg,cg,m⟩,F,C⟩:=p
 have cn:0<=c:=by clear*-ng dg cg;omega
 have low:G<=c+256:=by clear*-cg;omega
 have rp:(r-e)%2=0:=by clear*-F;omega
 have re:e<=r:=by clear*-F B;omega
 have pr:r=e\/e+2<=r:=by clear*-re rp;omega
 have cut:k-r+w<=-128\/k-r+w=0\/128<=k-r+w:=by clear*-m;omega
 have aw:a-i-1<=2*r:=by clear*-F;omega
 clear F ng
 rcases C with C|⟨ga,je,ie,C|C⟩
 ·clear m low cg dg rp
  rcases cut with h|h|h<;>lia
 ·clear m low cg dg rp
  rcases cut with h|h|h<;>lia
 ·have tt:k-r+w<=256\/384<=k-r+w:=by clear*-m;omega
  have gt:G=256\/G=512\/G=768\/1024<=G:=by clear*-ga dg;omega
  clear m dg cut pr
  rcases gt with gh|gh|gh|gh
  ·have rr:r-e<=168\/r-e=170\/r-e=172\/174<=r-e:=by clear*-rp;omega
   clear rp cg
   rcases tt with ht|ht
   ·lia
   ·rcases rr with hr|hr|hr|hr<;>lia
  ·rw [gh] at cg
   have cc:c=512:=by clear*-cg;omega
   clear rp cg
   lia
  ·have rr:r-e<=510\/512<=r-e:=by clear*-rp;omega
   clear rp cg
   rcases V with vh|vh<;>rcases rr with rr|rr<;>lia
  ·clear rp cg V tt
   omega
private theorem pointCost64x79{i b v k r e w a c j G f:ℤ}
 (p:PointEven76 64 i b v k r e w a c j G f):
 0<=125*i+33*b-218*v+62*k+47*r-109*e-63*w+17*c+108*j+17*(a/2):=by
 obtain⟨B,V,⟨ng,dg,cg,m⟩,F,C⟩:=p
 have cn:0<=c:=by clear*-ng dg cg;omega
 have rp:(r-e)%2=0:=by clear*-F;omega
 have pr:r=e\/e+2<=r:=by clear*-B rp;omega
 clear F
 rcases C with C|⟨g,je,iv,C|C⟩
 ·have cut:k-r+w<=-32\/k-r+w=0\/32<=k-r+w:=by clear*-m;omega
  clear ng dg cg m rp pr
  rcases cut with h|h|h<;>omega
 ·have cut:k-r+w<=-32\/k-r+w=0\/32<=k-r+w:=by clear*-m;omega
  clear ng dg cg m rp
  rcases cut with h|h|h<;>omega
 ·have cut:k-r+w<=32\/k-r+w=64\/96<=k-r+w:=by clear*-m;omega
  have cc:G=64\/128<=c:=by clear*-g dg cg;omega
  have gc:G<=c+64:=by clear*-cg;omega
  have rc:r-e<=42\/44<=r-e:=by clear*-rp;omega
  have rd:r-e<=126\/128<=r-e:=by clear*-rp;omega
  clear ng dg cg m pr rp
  rcases cut with ht|ht|ht
  ·clear cc rc rd;lia
  ·clear cc rc rd;lia
  rcases rc with y|y
  ·clear rd;rcases cc with h|h<;>lia
  rcases cc with h|h
  ·clear rd;lia
  rcases rd with z|z<;>lia
private theorem pointB168x79{H i b v k r e w a c j G f:ℤ}
 (lev:H=64\/H=128\/H=256)(p:PointEven76 H i b v k r e w a c j G f):
 0<=80*i-52*b-134*v+39*k+28*r-41*e-38*w+9*c+52*j-2*(a/2):=by
 obtain⟨B,V,⟨ng,dg,cg,m⟩,F,C⟩:=p
 have cn:0<=c:=by clear*-ng dg cg lev;rcases lev with rfl|rfl|rfl<;>omega
 have bo:a<=2*r+i+1:=by clear*-F;omega
 have rp:(r-e)%2=0:=by clear*-F;omega
 have pr:r=e\/e+2<=r:=by clear*-B rp;omega
 have cut:k-r+w<=-32\/k-r+w=0\/32<=k-r+w:=by clear*-lev m;rcases lev with rfl|rfl|rfl<;>omega
 clear F
 rcases C with C|⟨g,je,iv,C|C⟩
 ·clear ng dg cg m rp lev
  rcases cut with h|h|h<;>lia
 ·clear ng dg cg m rp lev g
  rcases cut with h|h|h<;>lia
 clear cut pr rp
 have gc:G<=c+H:=by clear*-lev cg;rcases lev with rfl|rfl|rfl<;>omega
 have cf:G=H\/2*H<=c:=by clear*-lev g dg cg;rcases lev with rfl|rfl|rfl<;>omega
 have md:k-r+w<=H\/3*H<=2*(k-r+w):=by clear*-lev m;rcases lev with rfl|rfl|rfl<;>omega
 have gap:G<=2*H\/3*H<=G:=by clear*-lev dg;rcases lev with rfl|rfl|rfl<;>omega
 have km:k-r+w<=4*H\/9*H<=2*(k-r+w):=by clear*-lev m;rcases lev with rfl|rfl|rfl<;>omega
 have ks:2*(k-r+w)<=7*H\/4*H<=k-r+w:=by clear*-lev m;rcases lev with rfl|rfl|rfl<;>omega
 have lb:64<=H:=by clear*-lev;omega
 have xl:H=64\/128<=H:=by clear*-lev;omega
 clear lev m ng dg cg bo
 obtain⟨ni,nb,bi,nv,vi,_,_,ne,ee,na,_,kb⟩:=B
 obtain⟨_,ww,wv,gg⟩:=C
 have al:2*(a/2)<=a:=by clear*-na;omega
 rcases md with d0|d1
 ·rcases V with vv|⟨vv,aa,_⟩
  ·rcases xl with xh|xh
   ·rcases le_or_gt w 77 with wh|wh
    ·linarith only[kb,je,wh,na,vv,g,cn,al,ww,bi,lb,iv]
    ·have wh:78<=w:=by clear*-wh;omega
     linarith only[ww,vi,d0,kb,g,bi,cn,wh,je,al,nv,ne,xh]
   ·linarith only[vi,nv,bi,iv,g,ww,na,al,d0,kb,xh,je,cn]
  ·linarith only[aa,vv,d0,lb,ww,g,iv,je,cn,al,kb,vi,bi]
 rcases cf with cv|cm
 ·rcases V with vv|⟨vv,aa,_⟩
  ·rcases xl with xh|xh
   ·rcases le_or_gt k 52 with kh|kh
    ·linarith only[lb,d1,wv,kh,iv,cv,vi,nv,gg]
    ·have kh:53<=k:=by clear*-kh;omega
     linarith only[iv,cn,ww,bi,cv,xh,ne,je,kh,d1,gg,vv,al]
   ·linarith only[vv,gg,cv,al,bi,ww,iv,cn,wv,vi,d1,je,xh]
  ·linarith only[cn,ww,vv,iv,lb,cv,vi,aa,d1,je,wv,al,bi]
 rcases gap with gg2|gg3
 ·linarith only[kb,ww,je,iv,nv,bi,lb,cm,gg2,wv,vi,al,gg]
 rcases km with kl|kh
 ·rcases eq_or_lt_of_le gg3 with gi|gi
  ·have gi:G=3*H:=gi.symm
   rcases ks with kk|kk
   ·linarith only[vi,nv,ww,wv,je,gg3,lb,kb,bi,cm,al,kk,iv]
   have kk:k-r+w=4*H:=le_antisymm kl kk
   rcases V with vv|⟨vv,aa,_⟩
   ·rcases le_or_gt a 2 with ap|ap
    ·have uw:3*a+b<=5*(r-2*H)+3*i:=by linarith only[ww,kb,kk,gi,vv]
     have bound:78*a+52*b<=80*i+144*(r-2*H)+11*e:=by
      have ax:a=0\/a=1\/a=2:=by clear*-ap na;omega
      clear*-ax uw ni nb bi vi iv vv ne ee
      generalize hd:r-2*H=d at uw ⊢
      have ci:i=0\/i=1:=by omega
      have cb:b=0\/b=1:=by omega
      clear hd
      rcases ci with ci|ci<;>rcases cb with cb|cb<;>rcases ax with ax|ax|ax<;>omega
     linarith only[al,bound,ww,kk,gi,vv,je,cm]
    ·have ap:3<=a:=by clear*-ap;omega
     linarith only[vi,kb,ww,kk,je,nv,iv,ap,al,bi,cm,gg3]
   ·linarith only[vi,kk,kb,ww,iv,aa,vv,je,gg3,bi,cm,al]
  ·have gi:3*H+1<=G:=by clear*-gi;omega
   linarith only[na,ww,gi,bi,je,vi,al,iv,gc,kl,nv,kb]
 ·linarith only[kb,kh,bi,lb,je,gg,wv,iv,ww,nv,vi,al,gc]
private theorem pointB169x79{H i b v k r e w a c j G f:ℤ}
 (lev:H=64\/H=128\/H=256)(p:PointEven76 H i b v k r e w a c j G f):
 0<=8*i-8*b-14*v+4*k+3*r-7*e-4*w+1*c+14*j+3*(a/2):=by
 obtain⟨B,V,⟨ng,dg,cg,m⟩,F,C⟩:=p
 have cn:0<=c:=by clear*-ng dg cg lev;rcases lev with rfl|rfl|rfl<;>omega
 have bo:a<=2*r+i+1:=by clear*-F;omega
 have rp:(r-e)%2=0:=by clear*-F;omega
 have pr:r=e\/e+2<=r:=by clear*-B rp;omega
 have cut:k-r+w<=-32\/k-r+w=0\/32<=k-r+w:=by clear*-lev m;rcases lev with rfl|rfl|rfl<;>omega
 clear F
 rcases C with C|⟨g,je,iv,C|C⟩
 ·clear ng dg cg m rp lev
  rcases cut with h|h|h<;>lia
 ·clear ng dg cg m rp lev g
  rcases cut with h|h|h<;>lia
 clear cut pr
 have gc:G<=c+H:=by clear*-lev cg;rcases lev with rfl|rfl|rfl<;>omega
 have cv:G=H\/2*H<=c:=by clear*-lev g dg cg;rcases lev with rfl|rfl|rfl<;>omega
 have md:k-r+w<=H\/3*H<=2*(k-r+w):=by clear*-lev m;rcases lev with rfl|rfl|rfl<;>omega
 clear ng cg m dg lev bo
 obtain⟨_,ww,wv,gg⟩:=C
 obtain⟨ni,_,bi,nv,_,_,_,ne,ee,na,_,kb⟩:=B
 have an:0<=a/2:=by clear*-na;omega
 have ah:a<=2*(a/2)+1:=by clear*-na;omega
 rcases md with md|md
 ·linarith only[md,ww,g,iv,je,an,cn,kb,na,ne,nv,bi]
 rcases cv with cv|cv
 ·rcases le_or_gt a 1 with tiny|large
  ·have inc:10*H+8*a+14*v<=15*r+7*e:=by
    have c0:2*H+a+4*v<=3*r+i:=by linarith only[ww,wv,cv]
    clear*-c0 tiny na ne ee ni nv iv rp
    by_cases tie:e=i/\a=1
    ·have odd:(3*r+i-(2*H+a+4*v))%2=1:=by omega
     have spare:2*H+a+4*v+1<=3*r+i:=by omega
     linarith only[spare,iv,nv,ne,tiny]
    have small:3*a+5*i<=7*e+6*v:=by omega
    linarith only[c0,small]
   linarith only[inc,md,ww,cv,cn,je,bi,an]
  ·have vz:v=0:=by clear*-V large;omega
   have ap:1<=a/2:=by clear*-large;omega
   linarith only[md,ww,cv,cn,je,bi,ap,gg,large,iv,vz,ne,ee,ni]
 ·by_contra! hn
  have oo:=Int.add_one_le_of_lt hn
  linarith only[oo,bi,gc,kb,je,cv,ne,iv,ah,an,nv,ww,wv]
private theorem pointPair79{H i b v k r e w a c j G f:ℤ}
 (lev:H=256)(p:PointEven76 H i b v k r e w a c j G f):
 0<=3200*i-596*b-4792*v+1489*k+1095*r-1114*e-1474*w+365*c+359*j-237*(a/2) /\
 0<=5000*i-1256*b-4574*v+2334*k+1702*r-1747*e-2304*w+30000*c+1678*j-361*(a/2):=by
 obtain⟨B,V,⟨ng,dg,cg,m⟩,F,C⟩:=p
 have cn:0<=c:=by clear*-ng dg cg lev;subst H<;>omega
 have bo:a<=2*r+i+1:=by clear*-F;omega
 have rp:(r-e)%2=0:=by clear*-F;omega
 have pr:r=e\/e+2<=r:=by clear*-B rp;omega
 have cut:k-r+w<=-32\/k-r+w=0\/32<=k-r+w:=by clear*-lev m;subst H<;>omega
 clear F
 rcases C with C|⟨g,je,iv,C|C⟩
 ·clear ng dg cg m rp lev
  rcases cut with h|h|h<;>lia
 ·clear ng dg cg m rp lev g
  rcases cut with h|h|h
  ·lia
  ·rcases pr with pr|pr
   ·have ee:e=0\/e=1:=by clear*-B;omega
    rcases ee with hh|hh
    ·lia
    rcases le_or_gt w 0 with u|u<;>lia
   ·obtain⟨ni,nb,_,nv,_,_,_,ne,ee,_,_,kb⟩:=B
    have al:2*(a/2)<=a:=by omega
    rcases V with vv|⟨vv,aa,_⟩
    ·constructor<;>linarith only[ni,nb,nv,ne,ee,kb,al,cn,je,iv,h,pr,bo,vv]
    ·constructor<;>linarith only[ni,nb,nv,ne,ee,kb,al,cn,je,iv,h,pr,bo,vv,aa]
  ·lia
 clear cut pr
 have gc:G<=c+H:=by clear*-lev cg;subst H<;>omega
 subst H
 have d0:k-r+w<=256\/384<=k-r+w:=by clear*-m;omega
 have d1:r-e<=204\/206<=r-e:=by clear*-rp;omega
 have d2:G<=256\/512<=c:=by clear*-dg cg ng;omega
 have d3:r-e<=510\/512<=r-e:=by clear*-rp;omega
 have d4:k-r+w<=1024\/1152<=k-r+w:=by clear*-m;omega
 have d5:r-e<=202\/204<=r-e:=by clear*-rp;omega
 have d6:k-r+w<=128\/256<=k-r+w:=by clear*-m;omega
 clear dg cg m rp ng
 rcases d3 with y3|y3
 ·clear d4
  rcases d2 with y2|y2
  ·rcases d0 with y0|y0
   ·rcases d1 with y1|y1
    ·rcases d5 with u|u
     ·clear d6;lia
     rcases d6 with v0|v0
     ·lia
     have ee:e=0\/e=1:=by clear*-B;omega
     rcases ee with e0|e0<;>lia
    ·clear d5 d6;lia
   ·clear d1 d5 d6;lia
  ·clear d0 d1 d5 d6;lia
 ·clear d0 d1 d2 d5 d6
  rcases d4 with u|u<;>lia
private theorem pointB177x79{H i b v k r e w a c j G f:ℤ}
 (lev:H=128\/H=256)(p:PointEven76 H i b v k r e w a c j G f):
 0<=250*i-136*b-404*v+117*k+85*r-87*e-115*w+29*c+157*j-18*(a/2):=by
 obtain⟨B,V,⟨ng,dg,cg,m⟩,F,C⟩:=p
 have cn:0<=c:=by clear*-ng dg cg lev;rcases lev with rfl|rfl<;>omega
 have bo:a<=2*r+i+1:=by clear*-F;omega
 have rp:(r-e)%2=0:=by clear*-F;omega
 have pr:r=e\/e+2<=r:=by clear*-B rp;omega
 have cut:k-r+w<=-32\/k-r+w=0\/32<=k-r+w:=by clear*-lev m;rcases lev with rfl|rfl<;>omega
 clear F
 rcases C with C|⟨g,je,iv,C|C⟩
 ·clear ng dg cg m rp lev
  rcases cut with h|h|h<;>lia
 ·clear ng dg cg m rp lev g
  rcases cut with h|h|h<;>lia
 clear cut pr
 have gc:G<=c+H:=by clear*-lev cg;rcases lev with rfl|rfl<;>omega
 have cv:G=H\/2*H<=c:=by clear*-lev g dg cg;rcases lev with rfl|rfl<;>omega
 have md:k-r+w<=H\/3*H<=2*(k-r+w):=by clear*-lev m;rcases lev with rfl|rfl<;>omega
 have lb:128<=H:=by clear*-lev;omega
 clear dg cg m rp ng lev
 rcases md with y|y
 ·clear cv;lia
 rcases cv with gh|gh
 ·rcases V with u|u<;>lia
 ·lia
private theorem pointHi321x79{i b v k r e w a c j G f t:ℤ}
 (p:PointEven76 256 i b v k r e w a c j G f)
 (h:0<=t/\t%2=0/\a+G-w-f<=t+1/\(G=0\/(r-f)/2-(r-f)/2%2<=t)):
 0<=160*i-75*b-84*v+k+80*r-e+960*c+76*j-80*G+80*f+80*t-159*(a/2):=by
 have paid:=easy76 (Or.inr (Or.inr rfl)) p h
 obtain⟨B,V,⟨ng,dg,cg,m⟩,F,C⟩:=p
 have cn:0<=c:=by clear*-ng dg cg;omega
 have jn:0<=j:=by clear*-B C;rcases C with C|C<;>omega
 have an:0<=a/2:=by clear*-B;omega
 have cost:75*b+84*v+e<=85:=by clear*-B;omega
 have nk:-1<=k:=by clear*-B;omega
 have par:2<=2*i+r-G+f+t-2*(a/2)\/2*i+r-G+f+t-2*(a/2)=0:=by
  clear*-paid dg F h
  omega
 clear paid ng dg cg
 rcases par with big|zero
 ·linarith only[big,cn,jn,an,nk,cost]
 have pay:r+2*i-1<=w:=by clear*-zero h;omega
 have gate:w<=r+i\/127<=k:=by
  clear*-B C
  rcases C with C|⟨_,_,_,C|C⟩<;>omega
 rcases gate with small|high
 ·have gap:k-r+w=0\/128<=k-r+w:=by clear*-nk pay B m;omega
  rcases gap with eq|ge
  ·have vz:v=0:=by clear*-eq pay V B;omega
   have aux:75*b+e<=k+76*j+a/2:=by
    clear*-vz eq pay small B C zero h F an
    rcases C with C|C<;>omega
   linarith only[aux,zero,vz,cn]
  have high:127<=k:=by clear*-ge small B;omega
  linarith only[high,zero,cost,jn,cn,an]
 ·linarith only[high,zero,cost,jn,cn,an]
def EvenLine74.eligible76(d:EvenLine74)(_H:ℤ)(flat:Bool):Prop:=
 (flat=false->0<=d.t) /\
 (if d.h=(-99375000) then d=⟨-46875000,-52500000,625000,50000000,-625000,0,600000000,47500000,-50000000,50000000,50000000,-99375000⟩ /\ _H=256/\flat=false
  else if d.h=(-2500000) then d=⟨-65000000,-167500000,48750000,35000000,-51250000,-47500000,11250000,65000000,0,0,0,-2500000⟩ /\ (_H=64\/_H=128\/_H=256)
  else if d.h=37500000 then d=⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ /\ (_H=64\/_H=128\/_H=256)
  else if d.h=(-7406250) then d=⟨-18625000,-149750000,46531250,34218750,-34812500,-46062500,11406250,11218750,0,0,0,-7406250⟩ /\ (_H=256)
  else if d.h=(-7200000) then d=⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ /\ (_H=128\/_H=256)
  else if d.h=(-7220000) then d=⟨-25120000,-91480000,46680000,34040000,-34940000,-46080000,600000000,33560000,0,0,0,-7220000⟩ /\ (_H=256)
  else if d.b=26400000 then d=⟨26400000,-174400000,49600000,37600000,-87200000,-50400000,13600000,86400000,0,0,0,13600000⟩ /\ _H=64
  else if d.b=(-25000000) then d=⟨-25000000,-175000000,50000000,37500000,-12500000,-50000000,12500000,0,0,0,0,0⟩ /\ _H=256
  else if d.b=(-75000000) then d=⟨-75000000,-175000000,50000000,37500000,-62500000,-50000000,12500000,100000000,0,0,0,0⟩ /\ _H=256
  else if d.r=34000000 then d=⟨-100000000,-168000000,50000000,34000000,-12000000,-48000000,12000000,52000000,0,0,0,28000000⟩ /\ _H=128
  else if d.r=37500000 then d=⟨0,-175000000,50000000,37500000,-62500000,-50000000,12500000,50000000,0,0,0,0⟩ /\ _H=128
  else if flat then d=⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩
  else d=⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩)
theorem EvenLine74.point76{H i b v k r₀ e w a c j G f t:ℤ}(d:EvenLine74){flat:Bool}
 (level:H=64\/H=128\/H=256)(ok:d.eligible76 H flat)(p:PointEven76 H i b v k r₀ e w a c j G f)
 (h0:flat=true->(a-w-r₀)%2=0/\(r₀-f)%4=0/\t=a%2)
 (h1:flat=false->0<=t/\t%2=0/\a+G-w-f<=t+1/\(G=0\/(r₀-f)/2-(r₀-f)/2%2<=t)):
 0<=d.val i b v k r₀ e w c j G f t (a/2):=by
 have hd:=ok.2
 by_cases hhi:d.h=(-99375000)
 ·rw [if_pos hhi] at hd
  obtain⟨rfl,rfl,rfl⟩:=hd
  simp only[val,zero_mul,add_zero]
  linarith only[pointHi321x79 p (h1 rfl)]
 rw [if_neg hhi] at hd
 split at hd
 ·obtain⟨rfl,hh⟩:=hd
  simp only[val,zero_mul,add_zero]
  linarith only[pointB168x79 hh p]
 split at hd
 ·obtain⟨rfl,hh⟩:=hd
  simp only[val,zero_mul,add_zero]
  linarith only[pointB169x79 hh p]
 split at hd
 ·obtain⟨rfl,hh⟩:=hd
  simp only[val,zero_mul,add_zero]
  linarith only[(pointPair79 hh p).1]
 split at hd
 ·obtain⟨rfl,hh⟩:=hd
  simp only[val,zero_mul,add_zero]
  linarith only[pointB177x79 hh p]
 split at hd
 ·obtain⟨rfl,hh⟩:=hd
  simp only[val,zero_mul,add_zero]
  linarith only[(pointPair79 hh p).2]
 split at hd
 ·obtain⟨rfl,rfl⟩:=hd
  simp only[val,zero_mul,add_zero]
  linarith only[pointCost64x79 p]
 split at hd
 ·obtain⟨rfl,rfl⟩:=hd
  simp only[val,zero_mul,add_zero]
  linarith only[(pointCost256 p).2]
 split at hd
 ·obtain⟨rfl,rfl⟩:=hd
  simp only[val,zero_mul,add_zero]
  linarith only[(pointCost256 p).1]
 split at hd
 ·obtain⟨rfl,rfl⟩:=hd
  simp only[val,zero_mul,add_zero]
  linarith only[(pricePair78 p).1]
 split at hd
 ·obtain⟨rfl,rfl⟩:=hd
  simp only[val,zero_mul,add_zero]
  linarith only[(pricePair78 p).2]
 cases flat
 ·change d=⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ at hd
  subst d
  simp only[val,zero_mul,add_zero]
  linarith only[easy76 level p (h1 rfl)]
 ·change d=⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ at hd
  subst d
  simp only[val,zero_mul,add_zero]
  linarith only[flat76 level p (h0 rfl)]
theorem EvenLine74.finish{R₀ z k K₀ U y low i b v a j c f t a₂ t₂:ℤ}(d:EvenLine74)
 (hk:2*k=K₀)(hi:i<=low)(ha:2*a=a₂)(ht:d.t*(2*t)<=d.t*t₂)
 (h:0<=d.val i b v k U y (524288+z-R₀) c j (524288+z) f t a):
 0<=d.total R₀ z K₀ U y low b v a₂ j c f t₂:=by
 have ok:0<=200000000*low+2*d.b*b+2*d.v*v+d.k*K₀+2*d.r*U+2*d.e*y+2*d.w*(524288+z-R₀)+
  2*d.c*c+2*d.j*j+2*d.g*(524288+z)+2*d.f*f+d.t*t₂+d.h*a₂:=by
  rw[<-hk,<-ha]
  unfold val at h
  linarith only[h,ht,hi]
 unfold total
 exact_mod_cast ok
def uAn3(R₀ z K₀ U y low b v a z₀ f D₀ P₀ g j c:ℚ):Prop:=
 ∃ flat:Bool,∀ d:EvenLine74,d.eligible flat ->
  0<=d.total R₀ z K₀ U y low b v a j c f (if flat then 2*z₀ else P₀-g+2*D₀-2*z-2)
def uAYk32(P:ℤ)(db dt back δ R₀ z K₀ U y low b v a z₀ f D₀ P₀ g:ℚ):Prop:=
 P=32 -> ∃ j c:ℚ,ubf.Band53 P z y j c 0 /\
  uAn3 R₀ z K₀ U y low b v a z₀ f D₀ P₀ g j c /\
  (y<=15744\/23296<=y\/y<=4*z+1024\/4*z+23168<=y\/24*j<=135167+3*y\/(y<=4*z+17024/\704*j<=2097152+203*y)\/(y<=4*z+16384/\c<=2*z+256)) /\
  ∀ d:ubf.Line53,ubf.ub6 .even P d ->
   0<=d.total P db dt back δ R₀ z K₀ U y low b v a j c 0 0
def uAn76(P:ℤ)(R₀ z K₀ U y low b v a z₀ f D₀ P₀ g j c:ℚ):Prop:=
 ∃ flat:Bool,∀ d:EvenLine74,d.eligible76 P flat ->
  0<=d.total R₀ z K₀ U y low b v a j c f (if flat then 2*z₀ else P₀-g+2*D₀-2*z-2)
def uAYk76(P:ℤ)(db dt back δ R₀ z K₀ U y low b v a z₀ f D₀ P₀ g:ℚ):Prop:=
 (P=64\/P=128\/P=256) -> ∃ j c:ℚ,ubf.Band53 P z y j c 0 /\
  uAn76 P R₀ z K₀ U y low b v a z₀ f D₀ P₀ g j c /\
  ∀ d:ubf.Line53,ubf.ub6 .even P d ->
   0<=d.total P db dt back δ R₀ z K₀ U y low b v a j c 0 0
theorem tariffGrid79{H G c t:ℤ}(lb:128<=H)(ev:H%2=0)
 (ng:0<=G)(dg:G%H=0)(cg:c=G-H*((G/H)%2))(m:t%(H/2)=0):
 0<=c/\(t<=-32\/t=0\/32<=t)/\G<=c+H/\(H<=G->G=H\/2*H<=c) /\
 (t<=H\/3*H<=2*t):=by
 have hp:0<=H:=by omega
 obtain⟨u,hu⟩:=Int.dvd_of_emod_eq_zero dg
 have ec:c=G-H*(u%2):=by rw[cg,hu,Int.mul_ediv_cancel_left u (by omega:H≠0)]
 have gc:G<=c+H:=by
  have b:=mul_le_mul_of_nonneg_left (show u%2<=1 by omega) hp
  omega
 have cn:0<=c:=by
  rcases le_or_gt u 0 with l|l
  ·have hh:=mul_le_mul_of_nonneg_left l hp
   have hzero:G=0:=by omega
   rw[hzero,Int.zero_ediv] at cg
   norm_num at cg;omega
  have hh:=mul_le_mul_of_nonneg_left (show 1<=u by omega) hp
  omega
 have cv:H<=G->G=H\/2*H<=c:=by
  intro hg
  rcases le_or_gt u 1 with l|l
  ·have hh:=mul_le_mul_of_nonneg_left l hp
   exact Or.inl (by omega)
  right
  rcases eq_or_ne u 2 with he|he
  ·rw[he] at ec hu
   norm_num at ec
   omega
  have hh:=mul_le_mul_of_nonneg_left (show 3<=u by omega) hp
  omega
 obtain⟨v,hv⟩:=Int.dvd_of_emod_eq_zero m
 have hq:0<=H/2:=by omega
 refine⟨cn,?_,gc,cv,?_⟩
 ·rcases lt_trichotomy v 0 with hv'|hv'|hv'
  ·have hh:=mul_le_mul_of_nonneg_left (show v<=-1 by omega) hq
   rw[mul_neg_one] at hh
   omega
  ·rw[hv'] at hv;omega
  have hh:=mul_le_mul_of_nonneg_left (show 1<=v by omega) hq
  omega
 rcases le_or_gt v 2 with h|h
 ·have hh:=mul_le_mul_of_nonneg_left h hq
  omega
 have hh:=mul_le_mul_of_nonneg_left (show 3<=v by omega) hq
 omega
theorem high169x79{H i b v k r e w a c j G f:ℤ}
 (lev:128<=H)(ev:H%2=0)(p:PointEven76 H i b v k r e w a c j G f):
 0<=8*i-8*b-14*v+4*k+3*r-7*e-4*w+1*c+14*j+3*(a/2):=by
 obtain⟨B,V,⟨ng,dg,cg,m⟩,F,C⟩:=p
 obtain⟨cn,cut,gc,cv0,md⟩:=tariffGrid79 lev ev ng dg cg m
 have bo:a<=2*r+i+1:=by clear*-F;omega
 have rp:(r-e)%2=0:=by clear*-F;omega
 have pr:r=e\/e+2<=r:=by clear*-B rp;omega
 clear F
 rcases C with C|⟨g,je,iv,C|C⟩
 ·clear ng dg cg m rp lev gc cv0 md ev
  rcases cut with h|h|h<;>lia
 ·clear ng dg cg m rp lev gc cv0 md ev g
  rcases cut with h|h|h<;>lia
 clear cut pr
 have cv:=cv0 g
 clear ng cg m dg lev bo
 obtain⟨_,ww,wv,gg⟩:=C
 obtain⟨ni,_,bi,nv,_,_,_,ne,ee,na,_,kb⟩:=B
 have an:0<=a/2:=by clear*-na;omega
 have ah:a<=2*(a/2)+1:=by clear*-na;omega
 rcases md with md|md
 ·linarith only[md,ww,g,iv,je,an,cn,kb,na,ne,nv,bi]
 rcases cv with cv|cv
 ·rcases le_or_gt a 1 with tiny|large
  ·have inc:10*H+8*a+14*v<=15*r+7*e:=by
    have c0:2*H+a+4*v<=3*r+i:=by linarith only[ww,wv,cv]
    clear*-c0 tiny na ne ee ni nv iv rp
    by_cases tie:e=i/\a=1
    ·have odd:(3*r+i-(2*H+a+4*v))%2=1:=by omega
     have spare:2*H+a+4*v+1<=3*r+i:=by omega
     linarith only[spare,iv,nv,ne,tiny]
    have small:3*a+5*i<=7*e+6*v:=by omega
    linarith only[c0,small]
   linarith only[inc,md,ww,cv,cn,je,bi,an]
  ·have vz:v=0:=by clear*-V large;omega
   have ap:1<=a/2:=by clear*-large;omega
   linarith only[md,ww,cv,cn,je,bi,ap,gg,large,iv,vz,ne,ee,ni]
 ·by_contra! hn
  have oo:=Int.add_one_le_of_lt hn
  linarith only[oo,bi,gc,kb,je,cv,ne,iv,ah,an,nv,ww,wv]
theorem high177x79{H i b v k r e w a c j G f:ℤ}
 (lev:128<=H)(ev:H%2=0)(p:PointEven76 H i b v k r e w a c j G f):
 0<=250*i-136*b-404*v+117*k+85*r-87*e-115*w+29*c+157*j-18*(a/2):=by
 obtain⟨B,V,⟨ng,dg,cg,m⟩,F,C⟩:=p
 obtain⟨cn,cut,gc,cv0,md⟩:=tariffGrid79 lev ev ng dg cg m
 have bo:a<=2*r+i+1:=by clear*-F;omega
 have rp:(r-e)%2=0:=by clear*-F;omega
 have pr:r=e\/e+2<=r:=by clear*-B rp;omega
 clear F
 rcases C with C|⟨g,je,iv,C|C⟩
 ·clear ng dg cg m rp lev gc cv0 md ev
  rcases cut with h|h|h<;>lia
 ·clear ng dg cg m rp lev gc cv0 md ev g
  rcases cut with h|h|h<;>lia
 clear cut pr
 have cv:=cv0 g
 have lb:128<=H:=by clear*-lev;omega
 clear dg cg m rp ng lev
 rcases md with y|y
 ·clear cv;lia
 rcases cv with gh|gh
 ·rcases V with u|u<;>lia
 ·lia
theorem bigCut79{H t:ℤ}(level:512<=H)(m:t%(H/2)=0):
 t<=-256\/t=0\/256<=t:=by
 obtain⟨v,hv⟩:=Int.dvd_of_emod_eq_zero m
 have hq:0<=H/2:=by omega
 rcases lt_trichotomy v 0 with hv'|hv'|hv'
 ·have hh:=mul_le_mul_of_nonneg_left (show v<=-1 by omega) hq
  rw[mul_neg_one] at hh
  omega
 ·rw[hv'] at hv;omega
 have hh:=mul_le_mul_of_nonneg_left (show 1<=v by omega) hq
 omega
theorem highFlat79{H i b v k r e w a c j G f t:ℤ}
 (level:512<=H)(ev:H%2=0)(p:PointEven76 H i b v k r e w a c j G f)
 (h:(a-w-r)%2=0/\(r-f)%4=0/\t=a%2):
 0<=4*i-4*b-4*v+k+r-w+24*c-2*t:=by
 obtain⟨B,V,⟨ng,dg,cg,m⟩,_,C⟩:=p
 have cut:=bigCut79 level m
 obtain⟨cn,_,gc,_,md⟩:=tariffGrid79 (by omega) ev ng dg cg m
 obtain⟨ni,nb,bi,nv,iv,nk,nr,ne,_,na,_,so⟩:=B
 have tn:t<=1:=by clear*-h;omega
 have localpay (le:w<=r+i):0<=4*i-4*b-4*v+k+r-w+24*c-2*t:=by
  have vt:v=0\/a=1:=by rcases V with vv|⟨_,hh,_⟩;exact .inl vv;exact .inr hh
  have par:(r-w-t)%2=0:=by clear*-h;omega
  clear*-vt par ni nb bi nv iv nk nr so le tn cn cut
  rcases cut with u|u|u
  ·omega
  ·rcases vt with vv|hh
   ·omega
   omega
  omega
 rcases C with C|⟨g,je,iv',C|⟨_,ww,up,lo⟩⟩
 ·exact localpay C.2.2.2.2.1
 ·exact localpay C
 clear*-gc md ni nb bi nv iv ne na so up lo ww g tn cn level
 by_cases cp:0<c
 ·omega
 have gh:G=H:=by omega
 rcases md with hh|hh<;>omega
theorem highNonflat79{H i b v k r e w a c j G f t:ℤ}
 (level:512<=H)(ev:H%2=0)(p:PointEven76 H i b v k r e w a c j G f)
 (h:0<=t/\t%2=0/\a+G-w-f<=t+1/\(G=0\/(r-f)/2-(r-f)/2%2<=t)):
 0<=250*i-82*b-251*v+k+125*r-e-w+1500*c+250*j-124*G+124*f+124*t-248*(a/2):=by
 obtain⟨B,V,⟨ng,dg,cg,m⟩,F,C⟩:=p
 have cut:=bigCut79 level m
 have cn:=(tariffGrid79 (by omega) ev ng dg cg m).1
 have eg:G%2=0:=Int.emod_eq_zero_of_dvd (dvd_trans (Int.dvd_of_emod_eq_zero ev) (Int.dvd_of_emod_eq_zero dg))
 obtain⟨ni,nb,bi,nv,iv,nk,nr,ne,ee,na,_,so⟩:=B
 obtain⟨nf,_,fa,_,rf⟩:=F
 obtain⟨nt,et,lb,rb⟩:=h
 have av:2*(a/2)<=a:=by clear*-na;omega
 have base:r-w-1<=r+f+t-G-2*(a/2):=by linarith only[av,lb]
 have even:(r+f+t-G-2*(a/2))%2=0:=by clear*-rf et eg;omega
 have pay (le:w<=r+i): -2*i<=r+f+t-G-2*(a/2):=by clear*-base le ni even;omega
 rcases C with C|⟨g,je,iv',C⟩
 ·obtain⟨gz,jz,_,ie,le,er,_,vz⟩:=C
  have paid:=pay le
  rcases vz with vv|⟨ez,rr,ww,_⟩
  ·clear*-vv jz ie le er ni nb bi nv iv nk nr so ne ee cn cut base paid
   rcases le_or_gt w r with lo|hi
   ·by_cases h:i=0
    ·omega
    omega
   have he:w=r+1/\i=1/\e=0:=by omega
   rcases cut with u|u|u
   ·omega
   ·have hb:b=0:=by omega
    omega
   omega
  rcases V with vv|⟨vv,aa,_⟩
  ·clear*-vv jz ez rr ww ni bi nk cn base;omega
  clear*-vv aa ni bi nv iv ez rr ww so jz gz nt nf cn
  omega
 have score: -2*i<=r+f+t-G-2*(a/2):=by
  rcases C with le|⟨_,ww,_,hh⟩
  ·exact pay le
  have ca:r-f<=2*t+2:=by clear*-level g rb rf;omega
  have q: -13*i-19<=12*(r+f+t-G-2*(a/2)):=by
   linarith only[hh,ww,ca,fa,av,na,ne]
  clear*-q even ni iv nv;omega
 have term:4*v-2*i<=k+r-w:=by
  rcases C with le|⟨_,_,up,_⟩
  ·rcases V with vv|⟨vv,aa,_,rr⟩
   ·linarith only[nk,le,vv]
   clear*-vv cut ni iv rr so nb le nk
   omega
  linarith only[up,so,nb]
 clear*-score term je iv' ni bi nv ne ee iv cn
 omega
def EvenLine74.eligibleHigh79(d:EvenLine74)(flat:Bool):Prop:=
 (flat=false->0<=d.t) /\
 (d=⟨-100000000,-175000000,50000000,37500000,-87500000,-50000000,12500000,175000000,0,0,0,37500000⟩ \/
 d=⟨-54400000,-161600000,46800000,34000000,-34800000,-46000000,11600000,62800000,0,0,0,-7200000⟩ \/
 (flat=true/\d=⟨-100000000,-100000000,25000000,25000000,0,-25000000,600000000,0,0,0,-50000000,0⟩)\/(flat=false/\d=⟨-32800000,-100400000,400000,50000000,-400000,-400000,600000000,100000000,-49600000,49600000,49600000,-99200000⟩))
theorem EvenLine74.pointHigh79{H i b v k r₀ e w a c j G f t:ℤ}(d:EvenLine74){flat:Bool}
 (level:512<=H)(ev:H%2=0)(ok:d.eligibleHigh79 flat)(p:PointEven76 H i b v k r₀ e w a c j G f)
 (h0:flat=true->(a-w-r₀)%2=0/\(r₀-f)%4=0/\t=a%2)
 (h1:flat=false->0<=t/\t%2=0/\a+G-w-f<=t+1/\(G=0\/(r₀-f)/2-(r₀-f)/2%2<=t)):
 0<=d.val i b v k r₀ e w c j G f t (a/2):=by
 rcases ok.2 with rfl|rfl|⟨eq,rfl⟩|⟨eq,rfl⟩
 ·simp only[val,zero_mul,add_zero]
  linarith only[high169x79 (by omega) ev p]
 ·simp only[val,zero_mul,add_zero]
  linarith only[high177x79 (by omega) ev p]
 ·simp only[val,zero_mul,add_zero]
  linarith only[highFlat79 level ev p (h0 eq)]
 simp only[val,zero_mul,add_zero]
 linarith only[highNonflat79 level ev p (h1 eq)]
def uAnHigh79(R₀ z K₀ U y low b v a z₀ f D₀ P₀ g j c:ℚ):Prop:=
 ∃ flat:Bool,∀ d:EvenLine74,d.eligibleHigh79 flat ->
  0<=d.total R₀ z K₀ U y low b v a j c f (if flat then 2*z₀ else P₀-g+2*D₀-2*z-2)
def uAYkHigh79(P:ℤ)(db dt back δ R₀ z K₀ U y low b v a z₀ f D₀ P₀ g:ℚ):Prop:=
 512<=P -> ∃ j c:ℚ,ubf.Band53 P z y j c 0 /\
  uAnHigh79 R₀ z K₀ U y low b v a z₀ f D₀ P₀ g j c /\
  ∀ d:ubf.Line53,ubf.ub6 .even P d ->
   0<=d.total P db dt back δ R₀ z K₀ U y low b v a j c 0 0
theorem feesHigh79(data:A.TerminalData B r)(input:NativeInputs A r)
 (j:ℕ)(large:5<=j)(level:512<=((2^j:ℕ):ℤ))(J e:K[X])
 (Jn:J≠0)(en:e≠0)(gPow:A.secondG B=J^(2^j))(dPow:B.den=e^(2^j))
 (hpower:uADC data j)(dr:rationalDerivative (rho data)=0)
 (sites:Finset L)
 (sg:terminalSupport (ext (planeMap (A.secondG B)))⊆sites)
 (sr:terminalSupport (ext R)⊆sites)
 (sk:terminalSupport (ext A.terminalK)⊆sites)
 (sd:terminalSupport (ext (A.terminalD B))⊆sites)
 (sy:terminalSupport (ext (A.terminalY B))⊆sites)
 (sv:uil D⊆sites)
 (sb:ui8 D⊆sites)
 (sf:terminalSupport (ext A.layer.next)⊆sites)
 (st:terminalSupport (ur9 A)⊆sites)
 (asum:(∑x∈sites,ord x (ext (planeMap (D.gj 2))))=((D.gj 2).natDegree:ℤ))
 (osum:(∑x∈sites,ord x (ext (planeMap (D.gj 2)))%2)=
   ((uby.denominator (D.gj 2)).natDegree:ℤ)):
 let z₀:ℤ:=(uby.denominator (D.gj 2)).natDegree
 let y₀:=alphaY (C A.eta) B.num B.den
 uAnHigh79 (spatialDegree R) B.den.natDegree (spatialDegree (udG p q r))
  (spatialDegree A.P+spatialDegree B.next+(y₀.natDegree:ℤ):ℤ) y₀.natDegree
  ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (((D.gj 2).natDegree:ℤ)-z₀:ℤ) z₀
  (spatialDegree A.layer.next) A.layer.den.natDegree (spatialDegree A.P) (spatialDegree B.next)
  (ucG.Mass (A.secondG B) y₀ sites) (∑ x∈sites,uf0 j J x:ℤ):=by
 intro z₀ y₀
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let dd:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let f:=ext A.layer.next
 let lead:=ext (planeMap (D.gj 2))
 let flat:Bool:=decide (ur9 A=0)
 let wt (x:L):ℤ:=if flat then ord x lead%2 else ord x (ur9 A)
 let tt:ℤ:=if flat then 2*z₀ else spatialDegree A.P-spatialDegree B.next+
   2*(A.layer.den.natDegree:ℤ)-2*B.den.natDegree-2
 refine⟨flat,?_⟩
 intro d ok
 have h32 : ∃ J₁ e₁:K[X],A.secondG B=J₁^(2^5)/\B.den=e₁^(2^5):=by
   have hj:j-5+5=j:=by omega
   refine⟨J^(2^(j-5)),e^(2^(j-5)),?_⟩
   rw [gPow,dPow,<- pow_mul,<- pow_mul,<- pow_add,hj]
   exact⟨rfl,rfl⟩
 obtain⟨J₁,e₁,gPow32,dPow32⟩:=h32
 have ha:2*(∑x∈sites,ord x lead/2)=((D.gj 2).natDegree:ℤ)-z₀:=by
  unfold z₀ lead
  rw[<-asum,<-osum,Finset.mul_sum,<-Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun x _=>by omega)
 have ht:d.t*(2*(∑x∈sites,wt x))<=d.t*tt:=by
  unfold wt tt
  by_cases eq:flat=true
  ·simp only[eq,ite_true,lead,osum,z₀,le_refl]
  have nz:ur9 A≠0:=by simpa [flat] using eq
  simp only[if_neg eq]
  exact mul_le_mul_of_nonneg_left (uD1M data input J₁ e₁ gPow32 dPow32 sites st nz) (ok.1 (by simpa using eq))
 have point (x:L)(_:x∈sites):
  0<=d.val (ucY D x) (uem D x) (udQ D x)
   (ord x k) (2*ord x dd+ord x y) (ord x y) (ord x g-ord x rv)
   (uf0 j J x) (if 0<ord x g then ord x y else 0)
   (ord x g) (ord x f) (wt x) (ord x lead/2):=by
  obtain⟨kind,atSite⟩:=ujT D input.cap x
  obtain⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  have pl:=uC7P76 data input j large J e Jn en gPow dPow hpower x atSite pr
  have he:((2^j:ℕ):ℤ)%2=0:=by
   have dvd:(2:ℕ)∣2^j:=by simpa only [pow_one] using pow_dvd_pow (2:ℕ) (show 1<=j by omega)
   exact Int.emod_eq_zero_of_dvd (by exact_mod_cast dvd)
  have localwt:=uD1J data input.qn J₁ e₁ gPow32 dPow32 dr x pr
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  refine d.pointHigh79 (t:=wt x) level he ok pl ?_ ?_
  ·intro eq
   have nz:ur9 A=0:=by simpa [flat] using eq
   exact⟨(localwt.1 nz).1,(localwt.1 nz).2,by simp only[wt,eq,ite_true]⟩
  intro eq
  have nz:ur9 A≠0:=by simpa [flat] using eq
  obtain⟨pos,ev,lb,cb⟩:=localwt.2 nz
  simp only[wt,eq,Bool.false_eq_true,ite_false]
  refine⟨pos,ev,lb,?_⟩
  by_cases eq₀:n.secondNumerator=0
  ·exact .inl eq₀
  have pg:0<n.secondNumerator:=lt_of_le_of_ne pr.second_numerator_nonneg (Ne.symm eq₀)
  have cf:(2*n.terminalDenominator+n.finalSource-n.firstCoefficient)/2=n.crossPolynomial:=by
   have sf:=pr.second_factor
   have de:=pr.D_eq
   omega
  right
  change (2*ord x dd+ord x y-ord x f)/2=n.crossPolynomial at cf
  rw[cf]
  exact cb pg
 have total:=Finset.sum_nonneg point
 obtain⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 have hf:spatialDegree f=spatialDegree A.layer.next:=uec _ _ A.layer.next_ne
 have low:=umP D sites
 have valid:=d.finish (R₀:=spatialDegree R) (z:=(B.den.natDegree:ℤ))
  (U:=spatialDegree A.P+spatialDegree B.next+(y₀.natDegree:ℤ)) (y:=(y₀.natDegree:ℤ))
  (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ)) (c:=∑ x∈sites,uf0 j J x)
  (j:=ucG.Mass (A.secondG B) y₀ sites) (f:=spatialDegree A.layer.next)
  hk low ha ht (by
   simp only[EvenLine74.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW g sites sg,ucW rv sites sr,ucW k sites sk,
    ucW dd sites sd,ucW y sites sy,uo9 D input.cap sites sv,
    urE D sites sb,ucW f sites sf,hf] at total ⊢
   rw[hg,hy,hr,hd] at total
   exact total)
 unfold tt at valid
 push_cast at valid ⊢
 exact valid
def uAYk(P:ℤ)(db dt back δ R₀ z K₀ U y low b v a z₀ f D₀ P₀ g:ℚ):Prop:=
 uAYk32 P db dt back δ R₀ z K₀ U y low b v a z₀ f D₀ P₀ g /\
 uAYk76 P db dt back δ R₀ z K₀ U y low b v a z₀ f D₀ P₀ g /\
 uAYkHigh79 P db dt back δ R₀ z K₀ U y low b v a z₀ f D₀ P₀ g
theorem fees74(data:A.TerminalData B r)(input:NativeInputs A r)(J e:K[X])
 (Jn:J≠0)(en:e≠0)(gPow:A.secondG B=J^(2^5))(dPow:B.den=e^(2^5))
 (hpower:uADC data 5)(dr:rationalDerivative (rho data)=0)
 (sites:Finset L)
 (sg:terminalSupport (ext (planeMap (A.secondG B)))⊆sites)
 (sr:terminalSupport (ext R)⊆sites)
 (sk:terminalSupport (ext A.terminalK)⊆sites)
 (sd:terminalSupport (ext (A.terminalD B))⊆sites)
 (sy:terminalSupport (ext (A.terminalY B))⊆sites)
 (sv:uil D⊆sites)
 (sb:ui8 D⊆sites)
 (sf:terminalSupport (ext A.layer.next)⊆sites)
 (st:terminalSupport (ur9 A)⊆sites)
 (asum:(∑x∈sites,ord x (ext (planeMap (D.gj 2))))=((D.gj 2).natDegree:ℤ))
 (osum:(∑x∈sites,ord x (ext (planeMap (D.gj 2)))%2)=
   ((uby.denominator (D.gj 2)).natDegree:ℤ)):
 let z₀:ℤ:=(uby.denominator (D.gj 2)).natDegree
 let y₀:=alphaY (C A.eta) B.num B.den
 uAn3 (spatialDegree R) B.den.natDegree (spatialDegree (udG p q r))
  (spatialDegree A.P+spatialDegree B.next+(y₀.natDegree:ℤ):ℤ) y₀.natDegree
  ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (((D.gj 2).natDegree:ℤ)-z₀:ℤ) z₀
  (spatialDegree A.layer.next) A.layer.den.natDegree (spatialDegree A.P) (spatialDegree B.next)
  (ucG.Mass (A.secondG B) y₀ sites) (∑ x∈sites,uf0 5 J x:ℤ):=by
 intro z₀ y₀
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let dd:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let f:=ext A.layer.next
 let lead:=ext (planeMap (D.gj 2))
 let flat:Bool:=decide (ur9 A=0)
 let wt (x:L):ℤ:=if flat then ord x lead%2 else ord x (ur9 A)
 let tt:ℤ:=if flat then 2*z₀ else spatialDegree A.P-spatialDegree B.next+
   2*(A.layer.den.natDegree:ℤ)-2*B.den.natDegree-2
 refine⟨flat,?_⟩
 intro d ok
 have ha:2*(∑x∈sites,ord x lead/2)=((D.gj 2).natDegree:ℤ)-z₀:=by
  unfold z₀ lead
  rw[<-asum,<-osum,Finset.mul_sum,<-Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun x _=>by omega)
 have ht:d.t*(2*(∑x∈sites,wt x))<=d.t*tt:=by
  unfold wt tt
  by_cases eq:flat=true
  ·simp only[eq,ite_true,lead,osum,z₀,le_refl]
  have nz:ur9 A≠0:=by simpa [flat] using eq
  unfold EvenLine74.eligible at ok
  rw[if_neg eq] at ok
  simp only[if_neg eq]
  exact mul_le_mul_of_nonneg_left (uD1M data input J e gPow dPow sites st nz) ok.1
 have point (x:L)(_:x∈sites):
  0<=d.val (ucY D x) (uem D x) (udQ D x)
   (ord x k) (2*ord x dd+ord x y) (ord x y) (ord x g-ord x rv)
   (uf0 5 J x) (if 0<ord x g then ord x y else 0)
   (ord x g) (ord x f) (wt x) (ord x lead/2):=by
  obtain⟨kind,atSite⟩:=ujT D input.cap x
  obtain⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  have pl:=uC7P data input J e Jn en gPow dPow hpower x atSite pr
  have localwt:=uD1J data input.qn J e gPow dPow dr x pr
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  refine d.point (t:=wt x) ?_ ok pl ?_ ?_
  .obtain⟨_,h,_⟩:=atSite.site_values
   rw[h]
   exact peakParity79 pr (uCcH data x m atSite pr)
  ·intro eq
   have nz:ur9 A=0:=by simpa [flat] using eq
   exact⟨(localwt.1 nz).1,(localwt.1 nz).2,by simp only[wt,eq,ite_true]⟩
  intro eq
  have nz:ur9 A≠0:=by simpa [flat] using eq
  obtain⟨pos,ev,lb,cb⟩:=localwt.2 nz
  simp only[wt,eq,Bool.false_eq_true,ite_false]
  refine⟨pos,ev,lb,?_⟩
  by_cases eq₀:n.secondNumerator=0
  ·exact .inl eq₀
  have pg:0<n.secondNumerator:=lt_of_le_of_ne pr.second_numerator_nonneg (Ne.symm eq₀)
  have cf:(2*n.terminalDenominator+n.finalSource-n.firstCoefficient)/2=n.crossPolynomial:=by
   have sf:=pr.second_factor
   have de:=pr.D_eq
   omega
  right
  change (2*ord x dd+ord x y-ord x f)/2=n.crossPolynomial at cf
  rw[cf]
  exact cb pg
 have total:=Finset.sum_nonneg point
 obtain⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 have hf:spatialDegree f=spatialDegree A.layer.next:=uec _ _ A.layer.next_ne
 have low:=umP D sites
 have valid:=d.finish (R₀:=spatialDegree R) (z:=(B.den.natDegree:ℤ))
  (U:=spatialDegree A.P+spatialDegree B.next+(y₀.natDegree:ℤ)) (y:=(y₀.natDegree:ℤ))
  (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ)) (c:=∑ x∈sites,uf0 5 J x)
  (j:=ucG.Mass (A.secondG B) y₀ sites) (f:=spatialDegree A.layer.next)
  hk low ha ht (by
   simp only[EvenLine74.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW g sites sg,ucW rv sites sr,ucW k sites sk,
    ucW dd sites sd,ucW y sites sy,uo9 D input.cap sites sv,
    urE D sites sb,ucW f sites sf,hf] at total ⊢
   rw[hg,hy,hr,hd] at total
   exact total)
 unfold tt at valid
 push_cast at valid ⊢
 exact valid
theorem fees76(data:A.TerminalData B r)(input:NativeInputs A r)
 (j:ℕ)(large:5<=j)(level:((2^j:ℕ):ℤ)=64\/((2^j:ℕ):ℤ)=128\/((2^j:ℕ):ℤ)=256)(J e:K[X])
 (Jn:J≠0)(en:e≠0)(gPow:A.secondG B=J^(2^j))(dPow:B.den=e^(2^j))
 (hpower:uADC data j)(dr:rationalDerivative (rho data)=0)
 (sites:Finset L)
 (sg:terminalSupport (ext (planeMap (A.secondG B)))⊆sites)
 (sr:terminalSupport (ext R)⊆sites)
 (sk:terminalSupport (ext A.terminalK)⊆sites)
 (sd:terminalSupport (ext (A.terminalD B))⊆sites)
 (sy:terminalSupport (ext (A.terminalY B))⊆sites)
 (sv:uil D⊆sites)
 (sb:ui8 D⊆sites)
 (sf:terminalSupport (ext A.layer.next)⊆sites)
 (st:terminalSupport (ur9 A)⊆sites)
 (asum:(∑x∈sites,ord x (ext (planeMap (D.gj 2))))=((D.gj 2).natDegree:ℤ))
 (osum:(∑x∈sites,ord x (ext (planeMap (D.gj 2)))%2)=
   ((uby.denominator (D.gj 2)).natDegree:ℤ)):
 let z₀:ℤ:=(uby.denominator (D.gj 2)).natDegree
 let y₀:=alphaY (C A.eta) B.num B.den
 uAn76 ((2^j:ℕ):ℤ) (spatialDegree R) B.den.natDegree (spatialDegree (udG p q r))
  (spatialDegree A.P+spatialDegree B.next+(y₀.natDegree:ℤ):ℤ) y₀.natDegree
  ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (((D.gj 2).natDegree:ℤ)-z₀:ℤ) z₀
  (spatialDegree A.layer.next) A.layer.den.natDegree (spatialDegree A.P) (spatialDegree B.next)
  (ucG.Mass (A.secondG B) y₀ sites) (∑ x∈sites,uf0 j J x:ℤ):=by
 intro z₀ y₀
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let dd:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let f:=ext A.layer.next
 let lead:=ext (planeMap (D.gj 2))
 let flat:Bool:=decide (ur9 A=0)
 let wt (x:L):ℤ:=if flat then ord x lead%2 else ord x (ur9 A)
 let tt:ℤ:=if flat then 2*z₀ else spatialDegree A.P-spatialDegree B.next+
   2*(A.layer.den.natDegree:ℤ)-2*B.den.natDegree-2
 refine⟨flat,?_⟩
 intro d ok
 have h32 : ∃ J₁ e₁:K[X],A.secondG B=J₁^(2^5)/\B.den=e₁^(2^5):=by
   have hj:j-5+5=j:=by omega
   refine⟨J^(2^(j-5)),e^(2^(j-5)),?_⟩
   rw [gPow,dPow,<- pow_mul,<- pow_mul,<- pow_add,hj]
   exact⟨rfl,rfl⟩
 obtain⟨J₁,e₁,gPow32,dPow32⟩:=h32
 have ha:2*(∑x∈sites,ord x lead/2)=((D.gj 2).natDegree:ℤ)-z₀:=by
  unfold z₀ lead
  rw[<-asum,<-osum,Finset.mul_sum,<-Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun x _=>by omega)
 have ht:d.t*(2*(∑x∈sites,wt x))<=d.t*tt:=by
  unfold wt tt
  by_cases eq:flat=true
  ·simp only[eq,ite_true,lead,osum,z₀,le_refl]
  have nz:ur9 A≠0:=by simpa [flat] using eq
  simp only[if_neg eq]
  exact mul_le_mul_of_nonneg_left (uD1M data input J₁ e₁ gPow32 dPow32 sites st nz) (ok.1 (by simpa using eq))
 have point (x:L)(_:x∈sites):
  0<=d.val (ucY D x) (uem D x) (udQ D x)
   (ord x k) (2*ord x dd+ord x y) (ord x y) (ord x g-ord x rv)
   (uf0 j J x) (if 0<ord x g then ord x y else 0)
   (ord x g) (ord x f) (wt x) (ord x lead/2):=by
  obtain⟨kind,atSite⟩:=ujT D input.cap x
  obtain⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  have pl:=uC7P76 data input j large J e Jn en gPow dPow hpower x atSite pr
  have localwt:=uD1J data input.qn J₁ e₁ gPow32 dPow32 dr x pr
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  refine d.point76 (t:=wt x) level ok pl ?_ ?_
  ·intro eq
   have nz:ur9 A=0:=by simpa [flat] using eq
   exact⟨(localwt.1 nz).1,(localwt.1 nz).2,by simp only[wt,eq,ite_true]⟩
  intro eq
  have nz:ur9 A≠0:=by simpa [flat] using eq
  obtain⟨pos,ev,lb,cb⟩:=localwt.2 nz
  simp only[wt,eq,Bool.false_eq_true,ite_false]
  refine⟨pos,ev,lb,?_⟩
  by_cases eq₀:n.secondNumerator=0
  ·exact .inl eq₀
  have pg:0<n.secondNumerator:=lt_of_le_of_ne pr.second_numerator_nonneg (Ne.symm eq₀)
  have cf:(2*n.terminalDenominator+n.finalSource-n.firstCoefficient)/2=n.crossPolynomial:=by
   have sf:=pr.second_factor
   have de:=pr.D_eq
   omega
  right
  change (2*ord x dd+ord x y-ord x f)/2=n.crossPolynomial at cf
  rw[cf]
  exact cb pg
 have total:=Finset.sum_nonneg point
 obtain⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 have hf:spatialDegree f=spatialDegree A.layer.next:=uec _ _ A.layer.next_ne
 have low:=umP D sites
 have valid:=d.finish (R₀:=spatialDegree R) (z:=(B.den.natDegree:ℤ))
  (U:=spatialDegree A.P+spatialDegree B.next+(y₀.natDegree:ℤ)) (y:=(y₀.natDegree:ℤ))
  (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ)) (c:=∑ x∈sites,uf0 j J x)
  (j:=ucG.Mass (A.secondG B) y₀ sites) (f:=spatialDegree A.layer.next)
  hk low ha ht (by
   simp only[EvenLine74.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW g sites sg,ucW rv sites sr,ucW k sites sk,
    ucW dd sites sd,ucW y sites sy,uo9 D input.cap sites sv,
    urE D sites sb,ucW f sites sf,hf] at total ⊢
   rw[hg,hy,hr,hd] at total
   exact total)
 unfold tt at valid
 push_cast at valid ⊢
 exact valid
end
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
theorem uBTM{H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (caps:ucG.Joint53 H z y j)(extra:H=32->y=2048->z=0->j<=1800\/c<=0)(zn:0<=z)(mn:4*z+2*H<=y)
  (cc:4*c<=4*z+y)(xx:4*x<=8*z+y)(dz:H∣z)(dy:2*H∣y)(dc:2*H∣c)(dx:H∣x)
  (hk:2*k=K)(hi:i<=low)(hp:p<=back)(hl:L<=-H\/Mode53.even=.even)
  (fee:Fee53 .even z y (8*(z:ℚ)+2*K-4*U-4*R) S)
  (sum:∀(P:ℤ)(d:Line53),ubJ P H->ub6 .even P d ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j):
  Band53 (min H 2048) z y j c x/\Fee53 .even z y (8*(z:ℚ)+2*K-4*U-4*R) S /\
  ∀ d:Line53,ub6 .even (min H 2048) d ->
   0<=d.total (min H 2048) db dt back δ R z K U y low b v a j c x S:=by
 refine⟨band53 caps extra zn mn cc xx dz dy dc dx,fee,?_⟩
 have lev:ubJ (min H 2048) H:=by unfold ubJ;split<;>omega
 intro d eligible
 refine uAh1 hk hi hp ?_ lev d eligible (sum _ d lev eligible)
 exact hl.imp_left (fun h=>le_trans h (neg_le_neg (min_le_left _ _)))
end ProximityPrize.SubmissionBinaryLower.ube.ubf
