import ProximityPrize.SubmissionBinaryLower.EvenWeight74
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.EvenCuts47
import ProximityPrize.SubmissionBinaryLower.EvenRows74
set_option Elab.async false
set_option linter.all false
section _Merged_EvenSite74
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
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open BetaKernel.Table
lemma uC7Q {k g w a e G C₀ v i b m c f:ℤ}(d:ubf.Place53 k g w a e G C₀ v i b m 0 0)(b0:0<=b)(bi:b<= i)(nn:0<=G)(x:G%32=0)(r:c=G-32*((G/32)%2))(y:(k-g+w)%16=0)(o: -i<=f)(p:f<=g)(n:a-i-1<=2*f)(q:f%2=e) :
 PointEven74 i b v k g e w a c (if 0<G then e else 0) G f:=by
 have aa:=d.basic;have low:=d.low;have S:=d.src;have P:=d.par;refine ⟨?_,?_,⟨nn,x,r,y⟩,⟨o,p,n,q,by omega⟩,?_⟩
 .have:=d.lead
  have:=d.so;omega
 .by_cases h:v=1
  .exact .inr ⟨h,d.three h⟩
  exact .inl (by omega)
 by_cases h:G=0
 .have z:=d.zero h
  refine .inl ⟨h,if_neg (by omega),(d.pay.tight h).1,?_,z.hw,?_,?_,?_⟩
  .by_cases j:i=1
   .exact .inr (z.src j)
   exact .inl (by omega)
  .rcases S with s|s
   .exact .inl s
   exact .inr (z.gap s)
  .exact or_iff_not_imp_left.mpr (fun e=>z.neg (by omega))
  by_cases j:v=1
  .obtain ⟨he,hr,hw,hk⟩:=z.hv j
   exact .inr ⟨he,hr,hw,or_iff_not_imp_left.mpr (fun e=>hk (by omega))⟩
  exact .inl (by omega)
 have l:0<G:=by omega
 refine .inr ⟨by omega,if_pos l,(d.pos l).1,?_⟩
 obtain t|t:=le_or_gt w (g+i)
 .exact .inl t
 exact .inr ⟨t,d.peak (by omega) (by omega) (.inr t)⟩
lemma uC7P (data:A.TerminalData B r)(a:NativeInputs A r)(J e:K[X])(Jn:J≠0)(en:e≠0)(v:A.secondG B=J^(2^5))(t:B.den=e^(2^5))(s:uADC data 5)(x:L) {f:TerminalSiteKind}(d:TerminalSiteAt D x f)
 {m:ℤ}(b:TerminalPointRows f (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 PointEven74 (ucY D x) (uem D x) (udQ D x)
   n.determinantRoot (2*n.terminalDenominator+n.finalSource) n.finalSource
   (n.secondNumerator-n.firstDirection) n.leading (uf0 5 J x)
   (if 0<n.secondNumerator then n.finalSource else 0) n.secondNumerator n.firstCoefficient:=by
 intro n;obtain ⟨_,ai,av⟩:=d.site_values;change TerminalPointRows f n at b;have c:=uk9 5 J Jn x;have g:=uk9 5 e en x;dsimp only at c g;rw[<- v] at c;rw[<- t] at g;have j:32∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr c.2.1;have aa:32∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr g.2.1
 have hc:uf0 5 J x=n.secondNumerator-32*((n.secondNumerator/32)%2):=by
  change uf0 5 J x =
    ord x (ext (planeMap (A.secondG B)))-((2^5:ℕ):ℤ)*(ord x (ext (planeMap (A.secondG B)))/((2^5:ℕ):ℤ) % 2)
  have z:((2^5:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=j;rw[c.2.2.1,mul_sub,Int.mul_ediv_cancel' z]
 have km:(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))%16=0:=by
  have h:32∣2*(n.secondDenominator+n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)):=s x m b
  omega
 rw[ai,av];have o:=uAjE (D:=D) x;rw[ai] at o;have y:0<=uem D x:=by unfold uem;split<;>decide
 have p:=data.S_order_lower A B a.p0 a.bn a.qn a.p2 a.q2 a.r2
   a.Tn a.norm a.cap a.primitive x
 rw[ai,av] at p
 have q:=data.uso a.p0 a.bn a.qn a.p2 a.q2 a.r2 a.Tn
   a.norm a.width a.cap a.primitive x d 1 1 b
 have i:=data.utH a.p2 a.q2 a.r2 1 1 x d b a.bn a.qn q;rw[map_one,map_one,ord_one] at i;have pl:=free53 b p i
 refine uC7Q pl y o b.second_numerator_nonneg
   (Int.dvd_iff_emod_eq_zero.mp j) hc km b.uiX ?_ ?_ ?_
 .have k:=b.cross_polynomial_nonneg
  have l:=b.D_eq;have w:=b.second_factor;omega
 .have k:=b.first_source_simple
  have l:=b.middle_lower;have w:=b.first_factor;omega
 have k:=b.second_source_simple;have l:=b.second_factor;omega
structure PointEven76 (H i b v k r e w a c j G f:ℤ):Prop where
 base:0<= i/\0<=b/\b<= i/\0<=v/\v+i<=1/\ -i<=k/\0<=r/\0<=e/\e<=1/\0<=a/\2*w-r-6*i<=4*k/\4*v-3*i+b<=2*k-w
 three:v=0 \/ (v=1 /\ a=1/\w+4<=2*k/\1<=r)
 ords:0<=G /\ G%H=0 /\ c=G-H*((G/H)%2) /\ (k-r+w)%(H/2)=0
 fst: -i<=f /\ f<=r /\ a-i-1<=2*f /\ f%2=e /\ (r-f)%2=0
 branches:(G=0 /\ j=0 /\ 2*w-2*i<=a /\ (i=0 \/ e=0) /\ w<=r+i /\ (e=0 \/ w<r) /\ (0<=w \/ -w<=k) /\
   (v=0 \/ (e=0 /\ 2<=r /\ w<=0 /\ (0<=w \/ 1-w<=k)))) \/
   (H<=G /\ j=e /\ i+v<=e /\ (w<=r+i \/ (r+i<w /\ w=2*G+a-r /\ w<=2*r+i-4*v /\ 5*w<=4*G+4*r-2*e+5*i+2)))
lemma uC7Q76 {H k g w a e G C₀ v i b m c f:ℤ}(d:ubf.Place53 k g w a e G C₀ v i b m 0 0)(b0:0<=b)(bi:b<= i)(aa:32<=H)(gap:G=0\/H<=G)(nn:0<=G)(x:G%H=0)(r:c=G-H*((G/H)%2))(y:(k-g+w)%(H/2)=0)(o: -i<=f)(p:f<=g)(n:a-i-1<=2*f)(q:f%2=e) :
 PointEven76 H i b v k g e w a c (if 0<G then e else 0) G f:=by
 have ab:=d.basic;have low:=d.low;have S:=d.src;have P:=d.par;refine ⟨?_,?_,⟨nn,x,r,y⟩,⟨o,p,n,q,by omega⟩,?_⟩
 .have:=d.lead
  have:=d.so;omega
 .by_cases h:v=1
  .exact .inr ⟨h,d.three h⟩
  exact .inl (by omega)
 by_cases h:G=0
 .have z:=d.zero h
  refine .inl ⟨h,if_neg (by omega),(d.pay.tight h).1,?_,z.hw,?_,?_,?_⟩
  .by_cases j:i=1
   .exact .inr (z.src j)
   exact .inl (by omega)
  .rcases S with s|s
   .exact .inl s
   exact .inr (z.gap s)
  .exact or_iff_not_imp_left.mpr (fun e=>z.neg (by omega))
  by_cases j:v=1
  .obtain ⟨he,hr,hw,hk⟩:=z.hv j
   exact .inr ⟨he,hr,hw,or_iff_not_imp_left.mpr (fun e=>hk (by omega))⟩
  exact .inl (by omega)
 have l:0<G:=by omega
 refine .inr ⟨gap.resolve_left h,if_pos l,(d.pos l).1,?_⟩;obtain t|t:=le_or_gt w (g+i)
 .exact .inl t
 exact .inr ⟨t,d.peak (by omega) (by omega) (.inr t)⟩
lemma uC7P76 (data:A.TerminalData B r)(a:NativeInputs A r)(j:ℕ)(ab:5<=j)(J e:K[X])(Jn:J≠0)(en:e≠0)(ad:A.secondG B=J^(2^j))(ac:B.den=e^(2^j))(y:uADC data j)(x:L) {g:TerminalSiteKind}(f:TerminalSiteAt D x g)
 {m:ℤ}(b:TerminalPointRows g (data.pointNumbers x m)):
 let n:=data.pointNumbers x m
 PointEven76 ((2^j:ℕ):ℤ) (ucY D x) (uem D x) (udQ D x)
   n.determinantRoot (2*n.terminalDenominator+n.finalSource) n.finalSource
   (n.secondNumerator-n.firstDirection) n.leading (uf0 j J x)
   (if 0<n.secondNumerator then n.finalSource else 0) n.secondNumerator n.firstCoefficient:=by
 intro n;let H:ℤ:=((2^j:ℕ):ℤ);obtain ⟨_,ai,av⟩:=f.site_values;change TerminalPointRows g n at b;have d:=uk9 j J Jn x;have i:=uk9 j e en x;dsimp only at d i;rw[<- ad] at d;rw[<- ac] at i;have o:H∣n.secondNumerator:=Int.dvd_iff_emod_eq_zero.mpr d.2.1;have aa:H∣n.secondDenominator:=Int.dvd_iff_emod_eq_zero.mpr i.2.1
 have hc:uf0 j J x=n.secondNumerator-H*((n.secondNumerator/H)%2):=by
  change uf0 j J x =
    ord x (ext (planeMap (A.secondG B)))-((2^j:ℕ):ℤ)*(ord x (ext (planeMap (A.secondG B)))/((2^j:ℕ):ℤ) % 2)
  have ah:((2^j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=o;rw[d.2.2.1,mul_sub,Int.mul_ediv_cancel' ah]
 have km:(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))%(H/2)=0:=by
  have h:H∣2*(n.secondDenominator+n.determinantRoot-
   (2*n.terminalDenominator+n.finalSource)+(n.secondNumerator-n.firstDirection)):=y x m b
  let c:ℤ:=((2^(j-1):ℕ):ℤ);have jp:j-1+1=j:=by omega
  have k:H = 2*c:=by
   dsimp only[H,c];rw[<- jp,pow_succ]
   push_cast
   ring
  have z:H/2 = c:=by rw[k];omega
  rw[z];obtain ⟨v,hv⟩:=h;obtain ⟨u,hu⟩:=aa;rw[k] at hv hu;apply Int.dvd_iff_emod_eq_zero.mp;refine ⟨v-2*u,?_⟩
  have aj : 2*(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection)) = 2*(c*(v-2*u)):=by
   linear_combination hv - 2*hu
  omega
 rw[ai,av];have q:=uAjE (D:=D) x;rw[ai] at q;have af:0<=uem D x:=by unfold uem;split<;>decide
 have s:=data.S_order_lower A B a.p0 a.bn a.qn a.p2 a.q2 a.r2
   a.Tn a.norm a.cap a.primitive x
 rw[ai,av] at s
 have w:=data.uso a.p0 a.bn a.qn a.p2 a.q2 a.r2 a.Tn
   a.norm a.width a.cap a.primitive x f 1 1 b
 have l:=data.utH a.p2 a.q2 a.r2 1 1 x f b a.bn a.qn w;rw[map_one,map_one,ord_one] at l;have pl:=free53 b s l
 have ag:n.secondNumerator=0\/H<=n.secondNumerator:=by
  rcases d.2.2.2.2.2.1 with h | h
  .exact .inl (le_antisymm h b.second_numerator_nonneg)
  .exact .inr h
 have t : 32<=H:=by
  have h : 32<=(2^j:ℕ):=Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ab
  dsimp only[H];exact_mod_cast h
 refine uC7Q76 pl af q t ag b.second_numerator_nonneg
   (Int.dvd_iff_emod_eq_zero.mp o) hc km b.uiX ?_ ?_ ?_
 .have p:=b.cross_polynomial_nonneg
  have c:=b.D_eq;have ae:=b.second_factor;omega
 .have p:=b.first_source_simple
  have c:=b.middle_lower;have ae:=b.first_factor;omega
 have p:=b.second_source_simple;have c:=b.second_factor;omega
end
end ProximityPrize.SubmissionBinaryLower.T60
end _Merged_EvenSite74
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
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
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
def EvenLine74.val (d:EvenLine74)(i b v k r e w c j G f t h:ℤ):ℤ:=
 100000000*i+d.b*b+d.v*v+d.k*k+d.r*r+d.e*e+d.w*w+d.c*c+d.j*j+d.g*G+d.f*f+d.t*t+d.h*h
def EvenLine74.total (d:EvenLine74)(R₀ z i U y m b v a j c f l:ℚ):ℚ:=
 200000000*m+2*d.b*b+2*d.v*v+d.k*i+2*d.r*U+2*d.e*y+2*d.w*(524288+z-R₀)+
 2*d.c*c+2*d.j*j+2*d.g*(524288+z)+2*d.f*f+d.t*l+d.h*a
def EvenLine74.eligible (d:EvenLine74)(a:Bool):Prop:=
 if a then d=⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ else
  0<=d.t /\ (
  d=⟨-41852423,-73778485,30609576,18914689,-9897803,-22842762,6800069,0,-10492696,10590105,10590105,-13776892⟩ \/
  d=⟨-54475607,-88502303,32246323,18460210,6443582,-19576194,6786479,0,-18236899,18306049,18306049,-24351248⟩ \/
  d=⟨-56564734,100000000,44693814,26816288,-24520084,-34081441,7161387,-1245188,-10197310,10404842,10404842,-20809684⟩ \/
  d=⟨-48680213,-51524029,28583737,16544327,-5464633,-20516770,6511679,0,-10506138,10572848,10572848,-11700076⟩ \/
  d=⟨-49922026,-65455925,30137944,17252157,-8740360,-22102794,6493428,0,-9592586,9649489,9649489,-11859514⟩ \/
  d=⟨-51768206,-64728014,29585629,17102110,-7497531,-21547848,6517487,0,-10079672,10099577,10099577,-10653042⟩ \/
  d=⟨-69018393,-44923180,12344199,10117405,-20912516,-8568324,6701436,20912519,-8519910,8519916,8519918,-10068987⟩ \/
  d=⟨-88854999,-25572708,7840745,5078427,-12579181,-4738443,5035925,19793090,-5439642,5439648,5439650,-5779622⟩ \/
  d=⟨0,0,0,0,0,0,0,0,0,100000000,0,0⟩ \/
  d=⟨-66189662,-45376130,14187850,10861014,-24170616,-9982852,3678274,24170680,-8761380,8761388,8761392,-9639512⟩)
private lemma flatPrice76 {i b v k r e w a c j G f t q m o s d x u z:ℤ}(p:HullFlat74 i b v k r e w a c j G f t q m o s d x u z):
 0 <= 50*i-48*b+11*k+13*r-13*w+2*c-24*t:=by
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,
  h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,hvt,hbr⟩:=p
 have h:0<=c:=by omega
 have l:0<=m:=by omega
 have n:0<=d:=by omega
 have tn:0<=x:=by omega
 have gn:0<=o:=by omega
 have zn:0<=z:=by omega
 have t0:0<=t:=by omega
 have g:t<=1:=by omega
 rcases hbr with zz|ll|hh
 .obtain ⟨⟨a0,a1,a2,a3,a4,a5,a6,a7⟩,_,_,_⟩:=zz
  have y:c<=0:=by omega
  have ez:o<=0:=by omega
  have gz:z<=0:=by omega
  rcases (le_or_gt q 0) with s0|s0
  .rcases (le_or_gt (r-w) (-1)) with s1|s1
   .linarith only[h3,h4,h6,h11,h21,h,g,s0,s1]
   .rcases (le_or_gt q (-1)) with s2|s2
    .linarith only[h2,h3,h4,h5,h21,h,g,s2]
    .rcases (le_or_gt u 0) with s3|s3
     .rcases (le_or_gt (k+w) 0) with s4|s4
      .linarith only[h2,h10,h20,h31,h35,h,l,s1,s2,s3,s4]
      .rcases (le_or_gt i 0) with s5|s5
       .rcases (le_or_gt (r-w) 0) with s6|s6
        .linarith only[h1,h3,h11,h21,s0,s4,s5,s6]
        .linarith only[h0,h2,h20,h,g,s2,s6]
       .rcases (le_or_gt m 0) with s6|s6
        .rcases (le_or_gt u (-1)) with s7|s7
         .rcases (le_or_gt w 1) with s8|s8
          .linarith only[h2,h20,h31,h35,h,l,s2,s5,s7,s8]
          .linarith only[h3,h4,h19,a4,s6,s8]
         .linarith only[h2,h19,h21,h30,h35,h,s0,s4,s5,s6,s7]
        .rcases (le_or_gt (k+w) 1) with s7|s7
         .linarith only[h2,h20,h31,h35,h,s1,s2,s3,s5,s6,s7]
         .rcases (le_or_gt m 1) with s8|s8
          .rcases (le_or_gt u (-1)) with s9|s9
           .rcases (le_or_gt w 2) with s10|s10
            .linarith only[h2,h20,h31,h35,h,s2,s5,s6,s9,s10]
            .linarith only[h3,h4,h19,a4,s8,s10]
           .linarith only[h2,h19,h21,h30,h35,h,s0,s5,s7,s8,s9]
          .rcases (le_or_gt (r-w) 0) with s9|s9
           .linarith only[h3,h4,h11,h21,h31,h35,h,s0,s3,s8,s9]
           .linarith only[h2,h20,h,g,s2,s5,s9]
     .rcases (le_or_gt m 0) with s4|s4
      .linarith only[h0,h2,h6,h20,h30,h34,h,g,s2,s3,s4]
      .rcases (le_or_gt (k+w) 0) with s5|s5
       .linarith only[h2,h3,h4,h14,h20,h28,h30,h35,h,n,s2,s3,s4,s5]
       .rcases (le_or_gt m 1) with s6|s6
        .linarith only[h2,h14,h21,h28,h30,h34,h,n,g,s0,s3,s5,s6]
        .rcases (le_or_gt s 0) with s7|s7
         .linarith only[h8,h14,h18,h23,a5,s6,s7]
         .rcases (le_or_gt m 2) with s8|s8
          .linarith only[h2,h7,h14,h20,h22,h28,h30,h34,h,n,g,s2,s3,s7,s8]
          .rcases (le_or_gt (r-w) 0) with s9|s9
           .linarith only[h3,h4,h11,h14,h21,h28,h35,h,n,s0,s8,s9]
           .linarith only[h2,h3,h11,h13,h14,h20,h35,h,g,s2,s8,s9]
  .linarith only[h2,h3,h4,h20,h,g,a6,s0]
 .obtain ⟨a0,a1,a2,a3,a4⟩:=ll
  rcases (le_or_gt q 0) with s0|s0
  .rcases (le_or_gt (r-w) (-1)) with s1|s1
   .linarith only[h3,h4,h6,h11,h17,h21,g,a0,s0,s1]
   .rcases (le_or_gt q (-1)) with s2|s2
    .linarith only[h2,h3,h4,h5,h17,h21,g,a0,s2]
    .rcases (le_or_gt s (-1)) with s3|s3
     .linarith only[h2,h3,h4,h8,h14,h17,h20,h23,h35,l,a0,s1,s2,s3]
     .rcases (le_or_gt u 0) with s4|s4
      .rcases (le_or_gt (k+w) 0) with s5|s5
       .linarith only[h2,h3,h11,h17,h20,h22,h28,h31,h35,l,n,a0,a3,s2,s3,s4,s5]
       .rcases (le_or_gt i 0) with s6|s6
        .rcases (le_or_gt (r-w) 0) with s7|s7
         .linarith only[h1,h3,h11,h21,s0,s5,s6,s7]
         .linarith only[h0,h2,h17,h20,g,a0,s2,s7]
        .rcases (le_or_gt u (-1)) with s7|s7
         .rcases (le_or_gt (k+w) 1) with s8|s8
          .linarith only[h2,h17,h20,h31,h35,l,a0,s1,s2,s6,s7,s8]
          .rcases (le_or_gt s 0) with s9|s9
           .rcases (le_or_gt x 0) with s10|s10
            .linarith only[h8,h21,h23,h33,s0,s8,s9,s10]
            .linarith only[h2,h3,h4,h11,h17,h21,h22,h32,g,a0,a3,s0,s3,s10]
           .rcases (le_or_gt (r-w) 0) with s10|s10
            .linarith only[h3,h4,h11,h17,h21,h22,h28,n,g,a0,a3,s0,s9,s10]
            .linarith only[h2,h17,h20,g,a0,s2,s6,s10]
         .rcases (le_or_gt m 0) with s8|s8
          .linarith only[h2,h3,h17,h19,h20,h22,h28,h30,h35,n,a0,a3,s2,s3,s6,s7,s8]
          .rcases (le_or_gt x 0) with s9|s9
           .rcases (le_or_gt s 0) with s10|s10
            .linarith only[h2,h8,h17,h23,h31,h33,h35,a0,s1,s4,s5,s6,s8,s9,s10]
            .rcases (le_or_gt (r-w) 0) with s11|s11
             .linarith only[h3,h4,h11,h17,h21,h22,h28,n,g,a0,a3,s0,s10,s11]
             .linarith only[h2,h17,h20,g,a0,s2,s6,s11]
           .linarith only[h2,h3,h4,h14,h17,h20,h30,h32,g,a0,s2,s7,s9]
      .rcases (le_or_gt m 1) with s5|s5
       .rcases (le_or_gt (r-w) 0) with s6|s6
        .linarith only[h3,h13,h14,h19,h22,h30,a3,s3,s4,s5,s6]
        .linarith only[h2,h14,h17,h20,h28,h30,n,g,a0,s2,s4,s6]
       .rcases (le_or_gt s 0) with s6|s6
        .linarith only[h2,h3,h4,h8,h14,h17,h20,h23,h28,h30,h35,n,a0,s2,s4,s5,s6]
        .rcases (le_or_gt (r-w) 0) with s7|s7
         .linarith only[h3,h4,h11,h17,h21,h22,h28,n,g,a0,a3,s0,s6,s7]
         .linarith only[h0,h2,h17,h20,g,a0,s2,s7]
  .linarith only[h2,h3,h4,h17,h20,g,a0,a4,s0]
 .obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8⟩:=hh
  rcases (le_or_gt q 2) with s0|s0
  .linarith only[h2,h3,h4,h11,h17,h21,h35,l,g,a0,a5,s0]
  .rcases (le_or_gt o 0) with s1|s1
   .rcases (le_or_gt (r-w) (-23)) with s2|s2
    .linarith only[h3,h4,h17,h25,a3,a7,a8,s1,s2]
    .rcases (le_or_gt r 21) with s3|s3
     .linarith only[h2,h3,h20,h35,h,l,a0,a5,a7,s0,s2,s3]
     .rcases (le_or_gt m 0) with s4|s4
      .linarith only[h0,h2,h17,h20,h25,h34,g,a6,s0,s1,s3,s4]
      .rcases (le_or_gt r 22) with s5|s5
       .linarith only[h2,h3,h20,h35,h,a0,a3,a5,a8,s0,s2,s4,s5]
       .rcases (le_or_gt m 1) with s6|s6
        .linarith only[h0,h2,h17,h20,h25,h34,g,a6,s0,s1,s5,s6]
        .rcases (le_or_gt (r-w) (-22)) with s7|s7
         .linarith only[h2,h3,h8,h17,h20,h25,h35,a3,a5,a8,s0,s1,s6,s7]
         .linarith only[h0,h2,h20,h,g,s0,s7]
   .rcases (le_or_gt q 8) with s2|s2
    .rcases (le_or_gt z 2) with s3|s3
     .linarith only[h2,h3,h4,h11,h24,h27,h35,l,g,a3,a5,a8,s1,s3]
     .rcases (le_or_gt (r-w) (-65)) with s4|s4
      .linarith only[h3,h4,h11,h17,h21,h26,h35,l,a5,s2,s3,s4]
      .rcases (le_or_gt q 7) with s5|s5
       .linarith only[h2,h3,h4,h11,h17,h21,h26,h35,l,g,a5,s3,s5]
       .rcases (le_or_gt (k+w) 192) with s6|s6
        .linarith only[h2,h3,h11,h17,h20,h26,h35,l,a5,s3,s4,s5,s6]
        .rcases (le_or_gt i 0) with s7|s7
         .rcases (le_or_gt (r-w) (-64)) with s8|s8
          .linarith only[h1,h3,h11,h21,s2,s6,s7,s8]
          .linarith only[h0,h2,h17,h20,h26,g,s3,s5,s8]
         .rcases (le_or_gt m 0) with s8|s8
          .rcases (le_or_gt o 1) with s9|s9
           .linarith only[h2,h17,h19,h21,h25,h35,a6,s2,s6,s7,s8,s9]
           .linarith only[h2,h3,h4,h11,h16,h19,h21,h24,h35,l,a5,s2,s9]
          .rcases (le_or_gt (k+w) 193) with s9|s9
           .linarith only[h2,h17,h20,h26,h35,a5,s3,s4,s5,s7,s8,s9]
           .rcases (le_or_gt m 1) with s10|s10
            .rcases (le_or_gt o 1) with s11|s11
             .linarith only[h2,h17,h19,h21,h25,h35,a6,s2,s7,s9,s10,s11]
             .linarith only[h2,h3,h4,h11,h16,h19,h21,h24,h35,a5,s2,s8,s11]
            .rcases (le_or_gt (r-w) (-64)) with s11|s11
             .linarith only[h3,h4,h11,h17,h21,h26,h35,a5,s2,s3,s10,s11]
             .linarith only[h2,h17,h20,h26,g,s3,s5,s7,s11]
    .rcases (le_or_gt o 1) with s3|s3
     .linarith only[h2,h3,h4,h17,h20,h25,h35,l,g,a3,a5,a8,s2,s3]
     .linarith only[h2,h3,h4,h11,h17,h24,h35,l,g,a3,a5,a8,s3]
set_option maxHeartbeats 5000000 in
private lemma cutR2200001 {i b v k r e w a c j G f t q g l m d n u z:ℤ}(p:HullMoving74 i b v k r e w a c j G f t q g l m d n u z):
 0<=100000000*i-66189662*b-45376130*v+14187850*k+10861014*r-24170616*e-9982852*w+3678274*c+24170680*j-8761380*G+8761388*f+8761392*t-9639512*g:=by obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,vt,br⟩:=p;rcases vt with v0|⟨v0,v1,v2,v3,v4,v5⟩;{rcases br with ⟨⟨g0,g1,g2,g3,g4,g5,g6,g7⟩,hw,hv,hz⟩|⟨b0,b1,b2,b3,b4,b5⟩|⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9⟩;{rcases hw with b0|b0;{rcases le_or_gt l (-1) with s0|s0;{linarith only[h15,h17,h25,s0]};{rcases le_or_gt q (-1) with s1|s1;{linarith only[h0,h2,h5,h8,h11,h12,h18,h21,h24,h30,h33,g1,g2,b0,s0,s1]};{rcases le_or_gt g (0) with s2|s2;{linarith only[h0,h2,h11,h12,h13,h20,h24,h30,v0,g1,g2,g7,s0,s1,s2]};{rcases le_or_gt d (0) with s3|s3;{rcases le_or_gt m (0) with s4|s4;{rcases le_or_gt t (0) with s5|s5;{linarith only[h2,h18,h20,h23,h24,h29,h33,v0,g0,g2,g7,s0,s1,s2,s3,s4,s5]};{linarith only[h0,h2,h13,h14,h18,h20,h23,h24,v0,g1,g2,g7,s0,s1,s2,s4,s5]}};{linarith only[h0,h2,h8,h11,h13,h18,h22,h24,h30,h33,v0,g1,g2,g7,s0,s4]}};{linarith only[h2,h8,h14,h18,h20,h24,h28,h30,v0,g1,g2,g4,g5,s0,s1,s2,s3]}}}}};{rcases le_or_gt l (-1) with s0|s0;{linarith only[h15,h17,h25,s0]};{rcases le_or_gt q (-1) with s1|s1;{linarith only[h0,h2,h8,h11,h12,h18,h21,h24,h30,h33,v0,g1,g2,b0,s0,s1]};{rcases le_or_gt g (0) with s2|s2;{linarith only[h0,h2,h11,h12,h13,h20,h24,h30,v0,g1,g2,g7,s0,s1,s2]};{rcases le_or_gt d (0) with s3|s3;{rcases le_or_gt m (0) with s4|s4;{rcases le_or_gt t (0) with s5|s5;{linarith only[h2,h18,h20,h23,h24,h29,h33,v0,g0,g2,g7,s0,s1,s2,s3,s4,s5]};{linarith only[h0,h2,h13,h14,h18,h20,h23,h24,v0,g1,g2,g7,s0,s1,s2,s4,s5]}};{linarith only[h0,h2,h8,h11,h13,h18,h22,h24,h30,h33,v0,g1,g2,g7,s0,s4]}};{linarith only[h2,h8,h14,h18,h20,h24,h28,h30,v0,g1,g2,g4,g5,s0,s1,s2,s3]}}}}}};{rcases le_or_gt q (0) with s0|s0;{rcases le_or_gt n (15) with s1|s1;{rcases le_or_gt w (0) with s2|s2;{linarith only[h0,h2,h9,h11,h13,h17,h18,h32,h33,v0,b0,b1,b3,s1,s2]};{rcases le_or_gt k (0) with s3|s3;{linarith only[h2,h3,h9,h11,h13,h17,h18,h21,h33,b0,b1,b3,s0,s2,s3]};{linarith only[h0,h2,h7,h9,h11,h13,h17,h18,h21,h33,v0,b0,b1,s0,s3]}}};{rcases le_or_gt z (1) with s2|s2;{rcases le_or_gt g (0) with s3|s3;{linarith only[h0,h2,h7,h11,h12,h13,h17,h21,h27,h31,v0,b1,s0,s1,s2,s3]};{linarith only[h0,h2,h7,h11,h13,h14,h17,h18,h21,h33,v0,b0,b1,s0,s3]}};{linarith only[h0,h2,h7,h9,h11,h12,h13,h17,h18,h21,h26,h33,v0,b1,s0,s2]}}};{linarith only[h0,h2,h7,h9,h11,h12,h17,h18,h20,h29,h33,v0,b1,b4,b5,s0]}};{rcases le_or_gt q (2) with s0|s0;{rcases le_or_gt r (25) with s1|s1;{linarith only[h3,h4,h9,h11,h12,h17,h18,h21,h29,b0,b1,b3,b4,b6,s0,s1]};{rcases le_or_gt k (19) with s2|s2;{rcases le_or_gt q (1) with s3|s3;{linarith only[h1,h3,h4,h9,h11,h21,b0,b5,b6,s3]};{rcases le_or_gt m (-1) with s4|s4;{linarith only[h2,h8,h11,h12,h14,h17,h18,h21,h23,h29,v0,b1,b4,b6,s0,s1,s4]};{linarith only[h2,h3,h11,h17,h18,h20,h22,h29,b0,b1,b3,b4,b6,s1,s2,s3,s4]}}};{linarith only[h0,h2,h12,h14,h17,h18,h21,h29,v0,b0,b1,b3,b4,b6,s0,s2]}}};{rcases le_or_gt l (0) with s1|s1;{rcases le_or_gt r (21) with s2|s2;{linarith only[h2,h3,h9,h12,h17,h18,h20,h29,b0,b1,b3,b4,b6,b8,s0,s2]};{rcases le_or_gt g (0) with s3|s3;{linarith only[h0,h2,h14,h17,h19,h20,h25,h29,v0,b1,b3,b4,b7,s0,s1,s2,s3]};{rcases le_or_gt f (0) with s4|s4;{linarith only[h2,h14,h17,h18,h20,h25,h29,v0,b1,b3,b4,b7,s0,s1,s2,s3,s4]};{rcases le_or_gt w (43) with s5|s5;{linarith only[h0,h2,h17,h18,h20,h29,v0,b0,b1,b3,b4,b6,s0,s3,s4,s5]};{rcases le_or_gt d (10) with s6|s6;{rcases le_or_gt n (4) with s7|s7;{rcases le_or_gt f (4) with s8|s8;{linarith only[h2,h17,h18,h20,h29,h32,v0,b1,b3,b4,b6,b9,s0,s3,s5,s7,s8]};{linarith only[h0,h2,h17,h18,h20,h25,h29,v0,b1,b3,b4,b6,b9,s0,s1,s5,s8]}};{rcases le_or_gt f (2) with s8|s8;{linarith only[h2,h17,h18,h20,h29,h31,v0,b1,b3,b6,b9,s0,s3,s5,s6,s7,s8]};{linarith only[h0,h2,h17,h18,h20,h25,h29,h31,v0,b1,b3,b6,b9,s0,s1,s6,s7,s8]}}};{rcases le_or_gt g (1) with s7|s7;{linarith only[h0,h2,h14,h17,h20,h25,h28,v0,b1,b3,b4,b7,s0,s1,s4,s6,s7]};{rcases le_or_gt f (1) with s8|s8;{linarith only[h2,h14,h17,h18,h20,h25,h29,v0,b1,b3,b4,b6,b9,s0,s1,s7,s8]};{rcases le_or_gt g (2) with s9|s9;{linarith only[h0,h2,h14,h17,h20,h25,h28,v0,b1,b3,b4,b7,s0,s1,s6,s8,s9]};{rcases le_or_gt m (1) with s10|s10;{rcases le_or_gt r (24) with s11|s11;{linarith only[h3,h4,h18,b0,b3,b6,b9,s9,s11]};{linarith only[h0,h2,h14,h17,h18,h20,h23,h25,h29,v0,b1,b4,b7,b9,s0,s1,s10,s11]}};{linarith only[h0,h2,h17,h18,h20,h22,h25,h29,v0,b1,b3,b4,b6,b9,s0,s1,s6,s10]}}}}}}}}}};{rcases le_or_gt q (8) with s2|s2;{rcases le_or_gt z (2) with s3|s3;{linarith only[h0,h2,h3,h11,h12,h14,h18,h24,h27,h29,b1,b3,b4,b6,b8,s1,s3]};{rcases le_or_gt n (15) with s4|s4;{linarith only[h0,h2,h3,h11,h17,h18,h21,h26,h29,h32,b1,b3,b4,b6,b8,s2,s3,s4]};{linarith only[h0,h2,h11,h12,h17,h18,h21,h26,h31,v0,b1,b3,b6,b8,s2,s3,s4]}}};{linarith only[h0,h2,h11,h12,h14,h17,h18,h20,h29,b1,b3,b4,b6,b8,b9,s2]}}}}};{rcases br with ⟨⟨g0,g1,g2,g3,g4,g5,g6,g7⟩,hw,hv,hz⟩|⟨b0,b1,b2,b3,b4,b5⟩|⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9⟩;{rcases hv with h|⟨e0,e1,e2⟩;{omega};{rcases hz with h|b0|b0;{omega};{rcases le_or_gt l (-1) with s0|s0;{linarith only[h17,h25,g0,s0]};{rcases le_or_gt g (0) with s1|s1;{linarith only[h0,h2,h11,h12,h24,h30,v1,g1,g2,e0,e1,e2,s0,s1]};{linarith only[h18,v3,s1]}}};{rcases le_or_gt l (-1) with s0|s0;{linarith only[h17,h25,g0,s0]};{rcases le_or_gt g (0) with s1|s1;{linarith only[h0,h2,h11,h12,h24,h30,v1,g1,g2,e0,e1,e2,s0,s1]};{linarith only[h18,v3,s1]}}}}};{rcases le_or_gt g (0) with s0|s0;{rcases le_or_gt q (0) with s1|s1;{linarith only[h0,h2,h11,h13,h17,h21,h33,v1,v2,v5,b0,b1,b3,s0,s1]};{rcases le_or_gt z (1) with s2|s2;{linarith only[h0,h2,h12,h17,h20,h27,h29,h33,v1,v2,b1,b3,b4,b5,s0,s1,s2]};{linarith only[h0,h2,h11,h12,h17,h26,h29,h33,v1,v2,b1,b3,b4,b5,s0,s2]}}};{linarith only[h18,v3,s0]}};{rcases le_or_gt g (0) with s0|s0;{rcases le_or_gt m (-1) with s1|s1;{linarith only[h4,h8,h14,h23,v0,v2,s1]};{rcases le_or_gt q (2) with s2|s2;{linarith only[h0,h2,h11,h17,h21,h22,h29,v0,v2,b0,b1,b3,b4,b6,s0,s1,s2]};{rcases le_or_gt l (0) with s3|s3;{linarith only[h0,h2,h17,h20,h22,h25,h29,v0,v3,b1,b3,b4,b7,b8,s0,s1,s2,s3]};{linarith only[h0,h2,h11,h17,h22,h24,h29,v0,v2,b1,b3,b4,b6,b8,s0,s1,s3]}}}};{linarith only[h18,v3,s0]}}}
lemma EvenLine74.point {i b v k g e w a c j G f t:ℤ}(d:EvenLine74) {h:Bool}(l:d.eligible h)(p:PointEven74 i b v k g e w a c j G f)(h0:h=true -> (a-w-g)%2=0 /\ (g-f)%4=0 /\ t=a%2)(h1:h=false -> 0<=t /\ t%2=0 /\ a+G-w-f<=t+1 /\ (G=0 \/ (g-f)/2-(g-f)/2%2<=t)):
 0<=d.val i b v k g e w c j G f t (a/2):=by unfold eligible at l;cases h;{rw[if_neg (by decide)] at l;rcases l.2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl;{simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut0 (h1 rfl)};{simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut1 (h1 rfl)};{simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut2 (h1 rfl)};{simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut3 (h1 rfl)};{simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut4 (h1 rfl)};{simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut5 (h1 rfl)};{simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg];linarith only[p.ez0 (h1 rfl)]};{simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg];linarith only[p.ez1 (h1 rfl)]};{simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg];linarith only[p.fst.1]};{simp only[val,neg_mul,sub_eq_add_neg];linarith only[cutR2200001 (p.uAA1 (h1 rfl))]}};rw[if_pos rfl] at l;subst d;simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg];linarith only[flatPrice76 (p.uCN5 (h0 rfl))]
lemma easy76 {H i b v k r e w a c j G f t:ℤ}(d:H=64\/H=128 \/ H=256 \/ H=512)(p:PointEven76 H i b v k r e w a c j G f)(h:0<=t /\ t%2=0 /\ a+G-w-f<=t+1 /\ (G=0 \/ (r-f)/2-(r-f)/2%2<=t)):
 0<=2*i+r-G+f+t-2*(a/2):=by
 obtain ⟨B,_,O,F,C⟩:=p;have g:G%2=0:=by rcases d with rfl|rfl|rfl|rfl <;> omega
 clear O;rcases C with C|⟨_,_,_,C|C⟩
 .omega
 .omega
 .omega
lemma flat76 {H i b v k r e w a c j G f t:ℤ}(d:H=64\/H=128 \/ H=256 \/ H=512)(p:PointEven76 H i b v k r e w a c j G f)(h:(a-w-r)%2=0 /\ (r-f)%4=0 /\ t=a%2):
 0<=4*i-4*b+k+r-w+c-2*t:=by obtain ⟨B,V,O,F,C⟩:=p;rcases d with rfl|rfl|rfl|rfl <;> rcases C with C|⟨_,_,_,C|C⟩ <;> omega
def EvenLine74.eligible76 (d:EvenLine74)(_H:ℤ)(a:Bool):Prop:=
 (a=false -> 0<=d.t) /\
 (if a then d=⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩
  else d=⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩)
lemma EvenLine74.point76 {H i b v k g e w a c j G f t:ℤ}(d:EvenLine74) {h:Bool}(l:H=64 \/ H=128 \/ H=256 \/ H=512)(n:d.eligible76 H h)(p:PointEven76 H i b v k g e w a c j G f)(h0:h=true -> (a-w-g)%2=0 /\ (g-f)%4=0 /\ t=a%2)(h1:h=false -> 0<=t /\ t%2=0 /\ a+G-w-f<=t+1 /\ (G=0 \/ (g-f)/2-(g-f)/2%2<=t)):
 0<=d.val i b v k g e w c j G f t (a/2):=by have m:=n.2;cases h;{change d=⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ at m;subst d;simp only[val,zero_mul,add_zero];linarith only[easy76 l p (h1 rfl)]};{change d=⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ at m;subst d;simp only[val,zero_mul,add_zero];linarith only[flat76 l p (h0 rfl)]}
lemma EvenLine74.finish {R₀ z k l U y o i b v a j c f t m n:ℤ}(d:EvenLine74)(s:2*k=l)(q:i<=o)(p:2*a=m)(x:d.t*(2*t)<=d.t*n)(h:0<=d.val i b v k U y (524288+z-R₀) c j (524288+z) f t a):
 0<=d.total R₀ z l U y o b v m j c f n:=by
 have ok:0<=200000000*o+2*d.b*b+2*d.v*v+d.k*l+2*d.r*U+2*d.e*y+2*d.w*(524288+z-R₀)+
  2*d.c*c+2*d.j*j+2*d.g*(524288+z)+2*d.f*f+d.t*n+d.h*m:=by
  rw[<-s,<-p];unfold val at h;linarith only[h,x,q]
 unfold total;exact_mod_cast ok
def uAn3 (R₀ z h U y l b v a k f e i g j c:ℚ):Prop:=
 ∃ flat:Bool,∀ d:EvenLine74,d.eligible flat ->
  0<=d.total R₀ z h U y l b v a j c f (if flat then 2*k else i-g+2*e-2*z-2)
def uAYk32 (P:ℤ)(db dt back δ R₀ z K₀ U y low b v a z₀ f D₀ P₀ g:ℚ):Prop:=
 P=32 -> ∃ j c:ℚ,ubf.Band53 P z y j c 0 /\
  uAn3 R₀ z K₀ U y low b v a z₀ f D₀ P₀ g j c /\
  ∀ d:ubf.Line53,ubf.ub6 .even P d ->
   0<=d.total P db dt back δ R₀ z K₀ U y low b v a j c 0 0
def uAn76 (P:ℤ)(R₀ z h U y l b v a k f e i g j c:ℚ):Prop:=
 ∃ flat:Bool,∀ d:EvenLine74,d.eligible76 P flat ->
  0<=d.total R₀ z h U y l b v a j c f (if flat then 2*k else i-g+2*e-2*z-2)
def uAYk76 (P:ℤ)(db dt back δ R₀ z K₀ U y low b v a z₀ f D₀ P₀ g:ℚ):Prop:=
 (P=64 \/ P=128 \/ P=256 \/ P=512) -> ∃ j c:ℚ,ubf.Band53 P z y j c 0 /\
  uAn76 P R₀ z K₀ U y low b v a z₀ f D₀ P₀ g j c /\
  ∀ d:ubf.Line53,ubf.ub6 .even P d ->
   0<=d.total P db dt back δ R₀ z K₀ U y low b v a j c 0 0
def uAYk (P:ℤ)(db dt back δ R₀ z K₀ U y low b v a z₀ f D₀ P₀ g:ℚ):Prop:=
 uAYk32 P db dt back δ R₀ z K₀ U y low b v a z₀ f D₀ P₀ g /\
 uAYk76 P db dt back δ R₀ z K₀ U y low b v a z₀ f D₀ P₀ g
lemma fees74 (data:A.TerminalData B r)(h:NativeInputs A r)(J e:K[X])(Jn:J≠0)(en:e≠0)(af:A.secondG B=J^(2^5))(ae:B.den=e^(2^5))(ai:uADC data 5)(dr:rationalDerivative (rho data)=0)(a:Finset L)(sg:terminalSupport (ext (planeMap (A.secondG B))) ⊆ a)(sr:terminalSupport (ext R) ⊆ a)(sk:terminalSupport (ext A.terminalK) ⊆ a)(sd:terminalSupport (ext (A.terminalD B)) ⊆ a)(sy:terminalSupport (ext (A.terminalY B)) ⊆ a)(sv:uil D ⊆ a)(sb:ui8 D ⊆ a)(sf:terminalSupport (ext A.layer.next) ⊆ a)(st:terminalSupport (ur9 A) ⊆ a)(aj:(∑x∈a,ord x (ext (planeMap (D.gj 2))))=((D.gj 2).natDegree:ℤ))(ah:(∑x∈a,ord x (ext (planeMap (D.gj 2)))%2)=
   ((uby.denominator (D.gj 2)).natDegree:ℤ)):
 let s:ℤ:=(uby.denominator (D.gj 2)).natDegree;let o:=alphaY (C A.eta) B.num B.den
 uAn3 (spatialDegree R) B.den.natDegree (spatialDegree (udG p q r))
  (spatialDegree A.P+spatialDegree B.next+(o.natDegree:ℤ):ℤ) o.natDegree
  ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (((D.gj 2).natDegree:ℤ)-s:ℤ) s
  (spatialDegree A.layer.next) A.layer.den.natDegree (spatialDegree A.P) (spatialDegree B.next)
  (ucG.Mass (A.secondG B) o a) (∑ x∈a,uf0 5 J x:ℤ):=by
 intro s o;let g:=ext (planeMap (A.secondG B));let rv:=ext R;let k:=ext A.terminalK;let dd:=ext (A.terminalD B);let y:=ext (A.terminalY B);let f:=ext A.layer.next;let aa:=ext (planeMap (D.gj 2));let l:Bool:=decide (ur9 A=0);let wt (x:L):ℤ:=if l then ord x aa%2 else ord x (ur9 A)
 let tt:ℤ:=if l then 2*s else spatialDegree A.P-spatialDegree B.next+
   2*(A.layer.den.natDegree:ℤ)-2*B.den.natDegree-2
 refine ⟨l,?_⟩;intro d ok
 have ha:2*(∑x∈a,ord x aa/2)=((D.gj 2).natDegree:ℤ)-s:=by
  unfold s aa;rw[<-aj,<-ah,Finset.mul_sum,<-Finset.sum_sub_distrib];exact Finset.sum_congr rfl (fun x _=>by omega)
 have ht:d.t*(2*(∑x∈a,wt x))<=d.t*tt:=by
  unfold wt tt
  by_cases i:l=true
  .simp only[i,ite_true,aa,ah,s,le_refl]
  have w:ur9 A≠0:=by simpa [l] using i
  unfold EvenLine74.eligible at ok;rw[if_neg i] at ok;simp only[if_neg i];exact mul_le_mul_of_nonneg_left (uD1M data h J e af ae a st w) ok.1
 have point (x:L) (_:x∈a):
  0<=d.val (ucY D x) (uem D x) (udQ D x)
   (ord x k) (2*ord x dd+ord x y) (ord x y) (ord x g-ord x rv)
   (uf0 5 J x) (if 0<ord x g then ord x y else 0)
   (ord x g) (ord x f) (wt x) (ord x aa/2):=by
  obtain ⟨kind,atSite⟩:=ujT D h.cap x
  obtain ⟨m,pr⟩:=data.point_rows h.p0 h.bn h.qn h.p2 h.q2 h.r2
   h.Tn h.norm h.width h.cap h.primitive x atSite
  have pl:=uC7P data h J e Jn en af ae ai x atSite pr;have ab:=uD1J data h.qn J e af ae dr x pr;let n:=data.pointNumbers x m;change TerminalPointRows kind n at pr;refine d.point (t:=wt x) ok pl ?_ ?_
  .intro i
   have w:ur9 A=0:=by simpa [l] using i
   exact ⟨(ab.1 w).1,(ab.1 w).2,by simp only[wt,i,ite_true]⟩
  intro i;have w:ur9 A≠0:=by simpa [l] using i
  obtain ⟨pos,ev,lb,cb⟩:=ab.2 w;simp only[wt,i,Bool.false_eq_true,ite_false];refine ⟨pos,ev,lb,?_⟩
  by_cases ag:n.secondNumerator=0
  .exact .inl ag
  have pg:0<n.secondNumerator:=lt_of_le_of_ne pr.second_numerator_nonneg (Ne.symm ag)
  have cf:(2*n.terminalDenominator+n.finalSource-n.firstCoefficient)/2=n.crossPolynomial:=by
   have sf:=pr.second_factor;have de:=pr.D_eq;omega
  right
  change (2*ord x dd+ord x y-ord x f)/2=n.crossPolynomial at cf;rw[cf];exact cb pg
 have ac:=Finset.sum_nonneg point;obtain ⟨hg,hk,hy,hr,hd⟩:=utx data h.bn h.qn h.q2 h.width;have hf:spatialDegree f=spatialDegree A.layer.next:=uec _ _ A.layer.next_ne;have ak:=umP D a
 have ad:=d.finish (R₀:=spatialDegree R) (z:=(B.den.natDegree:ℤ))
  (U:=spatialDegree A.P+spatialDegree B.next+(o.natDegree:ℤ)) (y:=(o.natDegree:ℤ))
  (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ)) (c:=∑ x∈a,uf0 5 J x)
  (j:=ucG.Mass (A.secondG B) o a) (f:=spatialDegree A.layer.next)
  hk ak ha ht (by
   simp only[EvenLine74.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW g a sg,ucW rv a sr,ucW k a sk,
    ucW dd a sd,ucW y a sy,uo9 D h.cap a sv,
    urE D a sb,ucW f a sf,hf] at ac ⊢
   rw[hg,hy,hr,hd] at ac;exact ac)
 unfold tt at ad
 push_cast at ad ⊢
 exact ad
lemma fees76 (data:A.TerminalData B r)(h:NativeInputs A r)(j:ℕ)(aj:5<=j)(ak:((2^j:ℕ):ℤ)=64 \/ ((2^j:ℕ):ℤ)=128 \/ ((2^j:ℕ):ℤ)=256 \/ ((2^j:ℕ):ℤ)=512)(J e:K[X])(Jn:J≠0)(en:e≠0)(ag:A.secondG B=J^(2^j))(af:B.den=e^(2^j))(ai:uADC data j)(dr:rationalDerivative (rho data)=0)(a:Finset L)(sg:terminalSupport (ext (planeMap (A.secondG B))) ⊆ a)(sr:terminalSupport (ext R) ⊆ a)(sk:terminalSupport (ext A.terminalK) ⊆ a)(sd:terminalSupport (ext (A.terminalD B)) ⊆ a)(sy:terminalSupport (ext (A.terminalY B)) ⊆ a)(sv:uil D ⊆ a)(sb:ui8 D ⊆ a)(sf:terminalSupport (ext A.layer.next) ⊆ a)(st:terminalSupport (ur9 A) ⊆ a)(am:(∑x∈a,ord x (ext (planeMap (D.gj 2))))=((D.gj 2).natDegree:ℤ))(ah:(∑x∈a,ord x (ext (planeMap (D.gj 2)))%2)=
   ((uby.denominator (D.gj 2)).natDegree:ℤ)):
 let s:ℤ:=(uby.denominator (D.gj 2)).natDegree;let o:=alphaY (C A.eta) B.num B.den
 uAn76 ((2^j:ℕ):ℤ) (spatialDegree R) B.den.natDegree (spatialDegree (udG p q r))
  (spatialDegree A.P+spatialDegree B.next+(o.natDegree:ℤ):ℤ) o.natDegree
  ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (((D.gj 2).natDegree:ℤ)-s:ℤ) s
  (spatialDegree A.layer.next) A.layer.den.natDegree (spatialDegree A.P) (spatialDegree B.next)
  (ucG.Mass (A.secondG B) o a) (∑ x∈a,uf0 j J x:ℤ):=by
 intro s o;let g:=ext (planeMap (A.secondG B));let rv:=ext R;let k:=ext A.terminalK;let dd:=ext (A.terminalD B);let y:=ext (A.terminalY B);let f:=ext A.layer.next;let aa:=ext (planeMap (D.gj 2));let l:Bool:=decide (ur9 A=0);let wt (x:L):ℤ:=if l then ord x aa%2 else ord x (ur9 A)
 let tt:ℤ:=if l then 2*s else spatialDegree A.P-spatialDegree B.next+
   2*(A.layer.den.natDegree:ℤ)-2*B.den.natDegree-2
 refine ⟨l,?_⟩;intro d ok
 have h32 : ∃ J₁ e₁:K[X],A.secondG B=J₁^(2^5) /\ B.den=e₁^(2^5):=by
   have hj:j-5+5=j:=by omega
   refine ⟨J^(2^(j-5)),e^(2^(j-5)),?_⟩;rw[ag,af,<- pow_mul,<- pow_mul,<- pow_add,hj];exact ⟨rfl,rfl⟩
 obtain ⟨J₁,e₁,gPow32,dPow32⟩:=h32
 have ha:2*(∑x∈a,ord x aa/2)=((D.gj 2).natDegree:ℤ)-s:=by
  unfold s aa;rw[<-am,<-ah,Finset.mul_sum,<-Finset.sum_sub_distrib];exact Finset.sum_congr rfl (fun x _=>by omega)
 have ht:d.t*(2*(∑x∈a,wt x))<=d.t*tt:=by
  unfold wt tt
  by_cases i:l=true
  .simp only[i,ite_true,aa,ah,s,le_refl]
  have w:ur9 A≠0:=by simpa [l] using i
  simp only[if_neg i];exact mul_le_mul_of_nonneg_left (uD1M data h J₁ e₁ gPow32 dPow32 a st w) (ok.1 (by simpa using i))
 have al (x:L) (_:x∈a):
  0<=d.val (ucY D x) (uem D x) (udQ D x)
   (ord x k) (2*ord x dd+ord x y) (ord x y) (ord x g-ord x rv)
   (uf0 j J x) (if 0<ord x g then ord x y else 0)
   (ord x g) (ord x f) (wt x) (ord x aa/2):=by
  obtain ⟨kind,atSite⟩:=ujT D h.cap x
  obtain ⟨m,pr⟩:=data.point_rows h.p0 h.bn h.qn h.p2 h.q2 h.r2
   h.Tn h.norm h.width h.cap h.primitive x atSite
  have pl:=uC7P76 data h j aj J e Jn en ag af ai x atSite pr;have ab:=uD1J data h.qn J₁ e₁ gPow32 dPow32 dr x pr;let n:=data.pointNumbers x m;change TerminalPointRows kind n at pr;refine d.point76 (t:=wt x) ak ok pl ?_ ?_
  .intro i
   have w:ur9 A=0:=by simpa [l] using i
   exact ⟨(ab.1 w).1,(ab.1 w).2,by simp only[wt,i,ite_true]⟩
  intro i;have w:ur9 A≠0:=by simpa [l] using i
  obtain ⟨pos,ev,lb,cb⟩:=ab.2 w;simp only[wt,i,Bool.false_eq_true,ite_false];refine ⟨pos,ev,lb,?_⟩
  by_cases ae:n.secondNumerator=0
  .exact .inl ae
  have pg:0<n.secondNumerator:=lt_of_le_of_ne pr.second_numerator_nonneg (Ne.symm ae)
  have cf:(2*n.terminalDenominator+n.finalSource-n.firstCoefficient)/2=n.crossPolynomial:=by
   have sf:=pr.second_factor;have de:=pr.D_eq;omega
  right
  change (2*ord x dd+ord x y-ord x f)/2=n.crossPolynomial at cf;rw[cf];exact cb pg
 have ac:=Finset.sum_nonneg al;obtain ⟨hg,hk,hy,hr,hd⟩:=utx data h.bn h.qn h.q2 h.width;have hf:spatialDegree f=spatialDegree A.layer.next:=uec _ _ A.layer.next_ne;have an:=umP D a
 have ad:=d.finish (R₀:=spatialDegree R) (z:=(B.den.natDegree:ℤ))
  (U:=spatialDegree A.P+spatialDegree B.next+(o.natDegree:ℤ)) (y:=(o.natDegree:ℤ))
  (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ)) (c:=∑ x∈a,uf0 j J x)
  (j:=ucG.Mass (A.secondG B) o a) (f:=spatialDegree A.layer.next)
  hk an ha ht (by
   simp only[EvenLine74.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,<- Finset.mul_sum,
    ucW g a sg,ucW rv a sr,ucW k a sk,
    ucW dd a sd,ucW y a sy,uo9 D h.cap a sv,
    urE D a sb,ucW f a sf,hf] at ac ⊢
   rw[hg,hy,hr,hd] at ac;exact ac)
 unfold tt at ad
 push_cast at ad ⊢
 exact ad
end
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
lemma uBTM {H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}(f:ucG.Joint53 H z y j)(extra:H=32->y=2048->z=0->j<=1800\/c<=0)(zn:0<=z)(w:4*z+2*H<=y)(l:4*c<=4*z+y)(xx:4*x<=8*z+y)(o:H∣z)(dy:2*H∣y)(m:2*H∣c)(n:H∣x)(r:2*k=K)(q:i<=low)(t:p<=back)(s:L<= -H\/Mode53.even=.even)(fee:Fee53 .even z y (8*(z:ℚ)+2*K-4*U-4*R) S)(g:∀(P:ℤ)(d:Line53),ubJ P H -> ub6 .even P d ->
   0<=d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j):
  Band53 (min H 2048) z y j c x /\ Fee53 .even z y (8*(z:ℚ)+2*K-4*U-4*R) S /\
  ∀ d:Line53,ub6 .even (min H 2048) d ->
   0<=d.total (min H 2048) db dt back δ R z K U y low b v a j c x S:=by
 refine ⟨band53 f extra zn w l xx o dy m n,fee,?_⟩;have e:ubJ (min H 2048) H:=by unfold ubJ;split<;>omega
 intro d eligible;refine uAh1 r q t ?_ e d eligible (g _ d e eligible);exact s.imp_left (fun h=>le_trans h (neg_le_neg (min_le_left _ _)))
