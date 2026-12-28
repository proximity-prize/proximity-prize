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

def EvenLine74.val (d:EvenLine74) (i b v k r e w c j G f t h:ℤ):ℤ:=
 100000000*i+d.b*b+d.v*v+d.k*k+d.r*r+d.e*e+d.w*w+d.c*c+d.j*j+d.g*G+d.f*f+d.t*t+d.h*h

def EvenLine74.total (d:EvenLine74) (R₀ z K₀ U y low b v a j c f t₂:ℚ):ℚ:=
 200000000*low+2*d.b*b+2*d.v*v+d.k*K₀+2*d.r*U+2*d.e*y+2*d.w*(524288+z-R₀)+
 2*d.c*c+2*d.j*j+2*d.g*(524288+z)+2*d.f*f+d.t*t₂+d.h*a

def EvenLine74.eligible (d:EvenLine74) (flat:Bool):Prop:=
 if flat then d=⟨-96000000,0,22000000,26000000,0,-26000000,4000000,0,0,0,-48000000,0⟩ else
  0≤d.t ∧ (
  d=⟨-41852423,-73778485,30609576,18914689,-9897803,-22842762,6800069,0,-10492696,10590105,10590105,-13776892⟩ ∨
  d=⟨-54475607,-88502303,32246323,18460210,6443582,-19576194,6786479,0,-18236899,18306049,18306049,-24351248⟩ ∨
  d=⟨-56564734,100000000,44693814,26816288,-24520084,-34081441,7161387,-1245188,-10197310,10404842,10404842,-20809684⟩ ∨
  d=⟨-48680213,-51524029,28583737,16544327,-5464633,-20516770,6511679,0,-10506138,10572848,10572848,-11700076⟩ ∨
  d=⟨-49922026,-65455925,30137944,17252157,-8740360,-22102794,6493428,0,-9592586,9649489,9649489,-11859514⟩ ∨
  d=⟨-51768206,-64728014,29585629,17102110,-7497531,-21547848,6517487,0,-10079672,10099577,10099577,-10653042⟩ ∨
  d=⟨-69018393,-44923180,12344199,10117405,-20912516,-8568324,6701436,20912519,-8519910,8519916,8519918,-10068987⟩ ∨
  d=⟨-88854999,-25572708,7840745,5078427,-12579181,-4738443,5035925,19793090,-5439642,5439648,5439650,-5779622⟩ ∨
  d=⟨0,0,0,0,0,0,0,0,0,100000000,0,0⟩)


private theorem flatPrice76 {i b v k r e w a c j G f t q aa gg ff d tt u z:ℤ}
 (p:HullFlat74 i b v k r e w a c j G f t q aa gg ff d tt u z):
 0 ≤ 50*i-48*b+11*k+13*r-13*w+2*c-24*t:=by
 obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,
  h22,h23,h24,h25,h26,h27,h28,h29,h30,h31,h32,h33,h34,h35,hvt,hbr⟩:=p
 have cn:0≤c:=by omega
 have an:0≤aa:=by omega
 have dn:0≤d:=by omega
 have tn:0≤tt:=by omega
 have gn:0≤gg:=by omega
 have zn:0≤z:=by omega
 have t0:0≤t:=by omega
 have t1:t≤1:=by omega
 rcases hbr with zz|ll|hh
 ·obtain ⟨⟨a0,a1,a2,a3,a4,a5,a6,a7⟩,_,_,_⟩:=zz
  have cz:c≤0:=by omega
  have ez:gg≤0:=by omega
  have gz:z≤0:=by omega
  rcases (show (q) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (q) by omega) with s0|s0
  ·rcases (show (r-w) ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ (r-w) by omega) with s1|s1
   ·linarith only[h3,h4,h6,h11,h21,cn,t1,s0,s1]
   ·rcases (show (q) ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ (q) by omega) with s2|s2
    ·linarith only[h2,h3,h4,h5,h21,cn,t1,s2]
    ·rcases (show (u) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (u) by omega) with s3|s3
     ·rcases (show (k+w) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (k+w) by omega) with s4|s4
      ·linarith only[h2,h10,h20,h31,h35,cn,an,s1,s2,s3,s4]
      ·rcases (show (i) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (i) by omega) with s5|s5
       ·rcases (show (r-w) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (r-w) by omega) with s6|s6
        ·linarith only[h1,h3,h11,h21,s0,s4,s5,s6]
        ·linarith only[h0,h2,h20,cn,t1,s2,s6]
       ·rcases (show (aa) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (aa) by omega) with s6|s6
        ·rcases (show (u) ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ (u) by omega) with s7|s7
         ·rcases (show (w) ≤ (1 : ℤ) ∨ (2 : ℤ) ≤ (w) by omega) with s8|s8
          ·linarith only[h2,h20,h31,h35,cn,an,s2,s5,s7,s8]
          ·linarith only[h3,h4,h19,a4,s6,s8]
         ·linarith only[h2,h19,h21,h30,h35,cn,s0,s4,s5,s6,s7]
        ·rcases (show (k+w) ≤ (1 : ℤ) ∨ (2 : ℤ) ≤ (k+w) by omega) with s7|s7
         ·linarith only[h2,h20,h31,h35,cn,s1,s2,s3,s5,s6,s7]
         ·rcases (show (aa) ≤ (1 : ℤ) ∨ (2 : ℤ) ≤ (aa) by omega) with s8|s8
          ·rcases (show (u) ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ (u) by omega) with s9|s9
           ·rcases (show (w) ≤ (2 : ℤ) ∨ (3 : ℤ) ≤ (w) by omega) with s10|s10
            ·linarith only[h2,h20,h31,h35,cn,s2,s5,s6,s9,s10]
            ·linarith only[h3,h4,h19,a4,s8,s10]
           ·linarith only[h2,h19,h21,h30,h35,cn,s0,s5,s7,s8,s9]
          ·rcases (show (r-w) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (r-w) by omega) with s9|s9
           ·linarith only[h3,h4,h11,h21,h31,h35,cn,s0,s3,s8,s9]
           ·linarith only[h2,h20,cn,t1,s2,s5,s9]
     ·rcases (show (aa) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (aa) by omega) with s4|s4
      ·linarith only[h0,h2,h6,h20,h30,h34,cn,t1,s2,s3,s4]
      ·rcases (show (k+w) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (k+w) by omega) with s5|s5
       ·linarith only[h2,h3,h4,h14,h20,h28,h30,h35,cn,dn,s2,s3,s4,s5]
       ·rcases (show (aa) ≤ (1 : ℤ) ∨ (2 : ℤ) ≤ (aa) by omega) with s6|s6
        ·linarith only[h2,h14,h21,h28,h30,h34,cn,dn,t1,s0,s3,s5,s6]
        ·rcases (show (ff) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (ff) by omega) with s7|s7
         ·linarith only[h8,h14,h18,h23,a5,s6,s7]
         ·rcases (show (aa) ≤ (2 : ℤ) ∨ (3 : ℤ) ≤ (aa) by omega) with s8|s8
          ·linarith only[h2,h7,h14,h20,h22,h28,h30,h34,cn,dn,t1,s2,s3,s7,s8]
          ·rcases (show (r-w) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (r-w) by omega) with s9|s9
           ·linarith only[h3,h4,h11,h14,h21,h28,h35,cn,dn,s0,s8,s9]
           ·linarith only[h2,h3,h11,h13,h14,h20,h35,cn,t1,s2,s8,s9]
  ·linarith only[h2,h3,h4,h20,cn,t1,a6,s0]
 ·obtain ⟨a0,a1,a2,a3,a4⟩:=ll
  rcases (show (q) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (q) by omega) with s0|s0
  ·rcases (show (r-w) ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ (r-w) by omega) with s1|s1
   ·linarith only[h3,h4,h6,h11,h17,h21,t1,a0,s0,s1]
   ·rcases (show (q) ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ (q) by omega) with s2|s2
    ·linarith only[h2,h3,h4,h5,h17,h21,t1,a0,s2]
    ·rcases (show (ff) ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ (ff) by omega) with s3|s3
     ·linarith only[h2,h3,h4,h8,h14,h17,h20,h23,h35,an,a0,s1,s2,s3]
     ·rcases (show (u) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (u) by omega) with s4|s4
      ·rcases (show (k+w) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (k+w) by omega) with s5|s5
       ·linarith only[h2,h3,h11,h17,h20,h22,h28,h31,h35,an,dn,a0,a3,s2,s3,s4,s5]
       ·rcases (show (i) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (i) by omega) with s6|s6
        ·rcases (show (r-w) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (r-w) by omega) with s7|s7
         ·linarith only[h1,h3,h11,h21,s0,s5,s6,s7]
         ·linarith only[h0,h2,h17,h20,t1,a0,s2,s7]
        ·rcases (show (u) ≤ (-1 : ℤ) ∨ (0 : ℤ) ≤ (u) by omega) with s7|s7
         ·rcases (show (k+w) ≤ (1 : ℤ) ∨ (2 : ℤ) ≤ (k+w) by omega) with s8|s8
          ·linarith only[h2,h17,h20,h31,h35,an,a0,s1,s2,s6,s7,s8]
          ·rcases (show (ff) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (ff) by omega) with s9|s9
           ·rcases (show (tt) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (tt) by omega) with s10|s10
            ·linarith only[h8,h21,h23,h33,s0,s8,s9,s10]
            ·linarith only[h2,h3,h4,h11,h17,h21,h22,h32,t1,a0,a3,s0,s3,s10]
           ·rcases (show (r-w) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (r-w) by omega) with s10|s10
            ·linarith only[h3,h4,h11,h17,h21,h22,h28,dn,t1,a0,a3,s0,s9,s10]
            ·linarith only[h2,h17,h20,t1,a0,s2,s6,s10]
         ·rcases (show (aa) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (aa) by omega) with s8|s8
          ·linarith only[h2,h3,h17,h19,h20,h22,h28,h30,h35,dn,a0,a3,s2,s3,s6,s7,s8]
          ·rcases (show (tt) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (tt) by omega) with s9|s9
           ·rcases (show (ff) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (ff) by omega) with s10|s10
            ·linarith only[h2,h8,h17,h23,h31,h33,h35,a0,s1,s4,s5,s6,s8,s9,s10]
            ·rcases (show (r-w) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (r-w) by omega) with s11|s11
             ·linarith only[h3,h4,h11,h17,h21,h22,h28,dn,t1,a0,a3,s0,s10,s11]
             ·linarith only[h2,h17,h20,t1,a0,s2,s6,s11]
           ·linarith only[h2,h3,h4,h14,h17,h20,h30,h32,t1,a0,s2,s7,s9]
      ·rcases (show (aa) ≤ (1 : ℤ) ∨ (2 : ℤ) ≤ (aa) by omega) with s5|s5
       ·rcases (show (r-w) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (r-w) by omega) with s6|s6
        ·linarith only[h3,h13,h14,h19,h22,h30,a3,s3,s4,s5,s6]
        ·linarith only[h2,h14,h17,h20,h28,h30,dn,t1,a0,s2,s4,s6]
       ·rcases (show (ff) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (ff) by omega) with s6|s6
        ·linarith only[h2,h3,h4,h8,h14,h17,h20,h23,h28,h30,h35,dn,a0,s2,s4,s5,s6]
        ·rcases (show (r-w) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (r-w) by omega) with s7|s7
         ·linarith only[h3,h4,h11,h17,h21,h22,h28,dn,t1,a0,a3,s0,s6,s7]
         ·linarith only[h0,h2,h17,h20,t1,a0,s2,s7]
  ·linarith only[h2,h3,h4,h17,h20,t1,a0,a4,s0]
 ·obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8⟩:=hh
  rcases (show (q) ≤ (2 : ℤ) ∨ (3 : ℤ) ≤ (q) by omega) with s0|s0
  ·linarith only[h2,h3,h4,h11,h17,h21,h35,an,t1,a0,a5,s0]
  ·rcases (show (gg) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (gg) by omega) with s1|s1
   ·rcases (show (r-w) ≤ (-23 : ℤ) ∨ (-22 : ℤ) ≤ (r-w) by omega) with s2|s2
    ·linarith only[h3,h4,h17,h25,a3,a7,a8,s1,s2]
    ·rcases (show (r) ≤ (21 : ℤ) ∨ (22 : ℤ) ≤ (r) by omega) with s3|s3
     ·linarith only[h2,h3,h20,h35,cn,an,a0,a5,a7,s0,s2,s3]
     ·rcases (show (aa) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (aa) by omega) with s4|s4
      ·linarith only[h0,h2,h17,h20,h25,h34,t1,a6,s0,s1,s3,s4]
      ·rcases (show (r) ≤ (22 : ℤ) ∨ (23 : ℤ) ≤ (r) by omega) with s5|s5
       ·linarith only[h2,h3,h20,h35,cn,a0,a3,a5,a8,s0,s2,s4,s5]
       ·rcases (show (aa) ≤ (1 : ℤ) ∨ (2 : ℤ) ≤ (aa) by omega) with s6|s6
        ·linarith only[h0,h2,h17,h20,h25,h34,t1,a6,s0,s1,s5,s6]
        ·rcases (show (r-w) ≤ (-22 : ℤ) ∨ (-21 : ℤ) ≤ (r-w) by omega) with s7|s7
         ·linarith only[h2,h3,h8,h17,h20,h25,h35,a3,a5,a8,s0,s1,s6,s7]
         ·linarith only[h0,h2,h20,cn,t1,s0,s7]
   ·rcases (show (q) ≤ (8 : ℤ) ∨ (9 : ℤ) ≤ (q) by omega) with s2|s2
    ·rcases (show (z) ≤ (2 : ℤ) ∨ (3 : ℤ) ≤ (z) by omega) with s3|s3
     ·linarith only[h2,h3,h4,h11,h24,h27,h35,an,t1,a3,a5,a8,s1,s3]
     ·rcases (show (r-w) ≤ (-65 : ℤ) ∨ (-64 : ℤ) ≤ (r-w) by omega) with s4|s4
      ·linarith only[h3,h4,h11,h17,h21,h26,h35,an,a5,s2,s3,s4]
      ·rcases (show (q) ≤ (7 : ℤ) ∨ (8 : ℤ) ≤ (q) by omega) with s5|s5
       ·linarith only[h2,h3,h4,h11,h17,h21,h26,h35,an,t1,a5,s3,s5]
       ·rcases (show (k+w) ≤ (192 : ℤ) ∨ (193 : ℤ) ≤ (k+w) by omega) with s6|s6
        ·linarith only[h2,h3,h11,h17,h20,h26,h35,an,a5,s3,s4,s5,s6]
        ·rcases (show (i) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (i) by omega) with s7|s7
         ·rcases (show (r-w) ≤ (-64 : ℤ) ∨ (-63 : ℤ) ≤ (r-w) by omega) with s8|s8
          ·linarith only[h1,h3,h11,h21,s2,s6,s7,s8]
          ·linarith only[h0,h2,h17,h20,h26,t1,s3,s5,s8]
         ·rcases (show (aa) ≤ (0 : ℤ) ∨ (1 : ℤ) ≤ (aa) by omega) with s8|s8
          ·rcases (show (gg) ≤ (1 : ℤ) ∨ (2 : ℤ) ≤ (gg) by omega) with s9|s9
           ·linarith only[h2,h17,h19,h21,h25,h35,a6,s2,s6,s7,s8,s9]
           ·linarith only[h2,h3,h4,h11,h16,h19,h21,h24,h35,an,a5,s2,s9]
          ·rcases (show (k+w) ≤ (193 : ℤ) ∨ (194 : ℤ) ≤ (k+w) by omega) with s9|s9
           ·linarith only[h2,h17,h20,h26,h35,a5,s3,s4,s5,s7,s8,s9]
           ·rcases (show (aa) ≤ (1 : ℤ) ∨ (2 : ℤ) ≤ (aa) by omega) with s10|s10
            ·rcases (show (gg) ≤ (1 : ℤ) ∨ (2 : ℤ) ≤ (gg) by omega) with s11|s11
             ·linarith only[h2,h17,h19,h21,h25,h35,a6,s2,s7,s9,s10,s11]
             ·linarith only[h2,h3,h4,h11,h16,h19,h21,h24,h35,a5,s2,s8,s11]
            ·rcases (show (r-w) ≤ (-64 : ℤ) ∨ (-63 : ℤ) ≤ (r-w) by omega) with s11|s11
             ·linarith only[h3,h4,h11,h17,h21,h26,h35,a5,s2,s3,s10,s11]
             ·linarith only[h2,h17,h20,h26,t1,s3,s5,s7,s11]
    ·rcases (show (gg) ≤ (1 : ℤ) ∨ (2 : ℤ) ≤ (gg) by omega) with s3|s3
     ·linarith only[h2,h3,h4,h17,h20,h25,h35,an,t1,a3,a5,a8,s2,s3]
     ·linarith only[h2,h3,h4,h11,h17,h24,h35,an,t1,a3,a5,a8,s3]

theorem EvenLine74.point {i b v k r₀ e w a c j G f t:ℤ} (d:EvenLine74) {flat:Bool}
 (ok:d.eligible flat) (p:PointEven74 i b v k r₀ e w a c j G f)
 (h0:flat=true → (a-w-r₀)%2=0 ∧ (r₀-f)%4=0 ∧ t=a%2)
 (h1:flat=false → 0≤t ∧ t%2=0 ∧ a+G-w-f≤t+1 ∧ (G=0 ∨ (r₀-f)/2-(r₀-f)/2%2≤t)):
 0≤d.val i b v k r₀ e w c j G f t (a/2):=by
 unfold eligible at ok
 cases flat
 ·rw[if_neg (by decide)] at ok
  rcases ok.2 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  ·simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut0 (h1 rfl)
  ·simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut1 (h1 rfl)
  ·simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut2 (h1 rfl)
  ·simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut3 (h1 rfl)
  ·simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut4 (h1 rfl)
  ·simpa only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using p.cut5 (h1 rfl)
  ·simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg];linarith only[p.ez0 (h1 rfl)]
  ·simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg];linarith only[p.ez1 (h1 rfl)]
  ·simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg];linarith only[p.fst.1]

 rw[if_pos rfl] at ok
 subst d
 simp only[val,zero_mul,add_zero,neg_mul,sub_eq_add_neg]
 linarith only[flatPrice76 (p.uCN5 (h0 rfl))]

theorem easy76 {H i b v k r e w a c j G f t:ℤ} (hH:H=64∨H=128) (p:PointEven76 H i b v k r e w a c j G f)
 (h:0≤t ∧ t%2=0 ∧ a+G-w-f≤t+1 ∧ (G=0 ∨ (r-f)/2-(r-f)/2%2≤t)):
 0≤2*i+r-G+f+t-2*(a/2):=by
 obtain ⟨B,_,O,F,C⟩:=p
 have ev:G%2=0:=by rcases hH with rfl|rfl <;> omega
 clear O
 rcases C with C|⟨_,_,_,C|C⟩
 ·omega
 ·omega
 ·omega

theorem flat76 {H i b v k r e w a c j G f t:ℤ} (hH:H=64∨H=128) (p:PointEven76 H i b v k r e w a c j G f)
 (h:(a-w-r)%2=0 ∧ (r-f)%4=0 ∧ t=a%2):
 0≤4*i-4*b+k+r-w+c-2*t:=by
 obtain ⟨B,V,O,F,C⟩:=p
 rcases hH with rfl|rfl <;> rcases C with C|⟨_,_,_,C|C⟩ <;> omega

def EvenLine74.eligible76 (d:EvenLine74) (_H:ℤ) (flat:Bool):Prop:=
 (flat=false → 0≤d.t) ∧
 (if flat then d=⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩
  else d=⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩)

theorem EvenLine74.point76 {H i b v k r₀ e w a c j G f t:ℤ} (d:EvenLine74) {flat:Bool}
 (level:H=64 ∨ H=128) (ok:d.eligible76 H flat) (p:PointEven76 H i b v k r₀ e w a c j G f)
 (h0:flat=true → (a-w-r₀)%2=0 ∧ (r₀-f)%4=0 ∧ t=a%2)
 (h1:flat=false → 0≤t ∧ t%2=0 ∧ a+G-w-f≤t+1 ∧ (G=0 ∨ (r₀-f)/2-(r₀-f)/2%2≤t)):
 0≤d.val i b v k r₀ e w c j G f t (a/2):=by
 have hd:=ok.2
 cases flat
 ·change d=⟨0,0,0,50000000,0,0,0,0,-50000000,50000000,50000000,-100000000⟩ at hd
  subst d
  simp only [val,zero_mul,add_zero]
  linarith only [easy76 level p (h1 rfl)]
 ·change d=⟨-100000000,0,25000000,25000000,0,-25000000,25000000,0,0,0,-50000000,0⟩ at hd
  subst d
  simp only [val,zero_mul,add_zero]
  linarith only [flat76 level p (h0 rfl)]

theorem EvenLine74.finish {R₀ z k K₀ U y low i b v a j c f t a₂ t₂:ℤ} (d:EvenLine74)
 (hk:2*k=K₀) (hi:i≤low) (ha:2*a=a₂) (ht:d.t*(2*t)≤d.t*t₂)
 (h:0≤d.val i b v k U y (524288+z-R₀) c j (524288+z) f t a):
 0≤d.total R₀ z K₀ U y low b v a₂ j c f t₂:=by
 have ok:0≤200000000*low+2*d.b*b+2*d.v*v+d.k*K₀+2*d.r*U+2*d.e*y+2*d.w*(524288+z-R₀)+
  2*d.c*c+2*d.j*j+2*d.g*(524288+z)+2*d.f*f+d.t*t₂+d.h*a₂:=by
  rw[←hk,←ha]
  unfold val at h
  linarith only[h,ht,hi]
 unfold total
 exact_mod_cast ok

def uAn3 (R₀ z K₀ U y low b v a z₀ f D₀ P₀ g j c:ℚ):Prop:=
 ∃ flat:Bool,∀ d:EvenLine74,d.eligible flat →
  0≤d.total R₀ z K₀ U y low b v a j c f (if flat then 2*z₀ else P₀-g+2*D₀-2*z-2)

def uAYk32 (P:ℤ) (db dt back δ R₀ z K₀ U y low b v a z₀ f D₀ P₀ g:ℚ):Prop:=
 P=32 → ∃ j c:ℚ, ubf.Band53 P z y j c 0 ∧
  uAn3 R₀ z K₀ U y low b v a z₀ f D₀ P₀ g j c ∧
  ∀ d:ubf.Line53,ubf.ub6 .even P d →
   0≤d.total P db dt back δ R₀ z K₀ U y low b v a j c 0 0

def uAn76 (P:ℤ) (R₀ z K₀ U y low b v a z₀ f D₀ P₀ g j c:ℚ):Prop:=
 ∃ flat:Bool,∀ d:EvenLine74,d.eligible76 P flat →
  0≤d.total R₀ z K₀ U y low b v a j c f (if flat then 2*z₀ else P₀-g+2*D₀-2*z-2)

def uAYk76 (P:ℤ) (db dt back δ R₀ z K₀ U y low b v a z₀ f D₀ P₀ g:ℚ):Prop:=
 (P=64 ∨ P=128) → ∃ j c:ℚ, ubf.Band53 P z y j c 0 ∧
  uAn76 P R₀ z K₀ U y low b v a z₀ f D₀ P₀ g j c ∧
  ∀ d:ubf.Line53,ubf.ub6 .even P d →
   0≤d.total P db dt back δ R₀ z K₀ U y low b v a j c 0 0

def uAYk (P:ℤ) (db dt back δ R₀ z K₀ U y low b v a z₀ f D₀ P₀ g:ℚ):Prop:=
 uAYk32 P db dt back δ R₀ z K₀ U y low b v a z₀ f D₀ P₀ g ∧
 uAYk76 P db dt back δ R₀ z K₀ U y low b v a z₀ f D₀ P₀ g

theorem fees74 (data:A.TerminalData B r) (input:NativeInputs A r) (J e:K[X])
 (Jn:J≠0) (en:e≠0) (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
 (hpower:uADC data 5) (dr:rationalDerivative (rho data)=0)
 (sites:Finset L)
 (sg:terminalSupport (ext (planeMap (A.secondG B))) ⊆ sites)
 (sr:terminalSupport (ext R) ⊆ sites)
 (sk:terminalSupport (ext A.terminalK) ⊆ sites)
 (sd:terminalSupport (ext (A.terminalD B)) ⊆ sites)
 (sy:terminalSupport (ext (A.terminalY B)) ⊆ sites)
 (sv:uil D ⊆ sites)
 (sb:ui8 D ⊆ sites)
 (sf:terminalSupport (ext A.layer.next) ⊆ sites)
 (st:terminalSupport (ur9 A) ⊆ sites)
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
 refine ⟨flat,?_⟩
 intro d ok
 have ha:2*(∑x∈sites,ord x lead/2)=((D.gj 2).natDegree:ℤ)-z₀:=by
  unfold z₀ lead
  rw[←asum,←osum,Finset.mul_sum,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun x _=>by omega)
 have ht:d.t*(2*(∑x∈sites,wt x))≤d.t*tt:=by
  unfold wt tt
  by_cases eq:flat=true
  ·simp only[eq,ite_true,lead,osum,z₀,le_refl]
  have nz:ur9 A≠0:=by simpa [flat] using eq
  unfold EvenLine74.eligible at ok
  rw[if_neg eq] at ok
  simp only[if_neg eq]
  exact mul_le_mul_of_nonneg_left (uD1M data input J e gPow dPow sites st nz) ok.1
 have point (x:L) (_:x∈sites):
  0≤d.val (ucY D x) (uem D x) (udQ D x)
   (ord x k) (2*ord x dd+ord x y) (ord x y) (ord x g-ord x rv)
   (uf0 5 J x) (if 0<ord x g then ord x y else 0)
   (ord x g) (ord x f) (wt x) (ord x lead/2):=by
  obtain ⟨kind,atSite⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  have pl:=uC7P data input J e Jn en gPow dPow hpower x atSite pr
  have localwt:=uD1J data input.qn J e gPow dPow dr x pr
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  refine d.point (t:=wt x) ok pl ?_ ?_
  ·intro eq
   have nz:ur9 A=0:=by simpa [flat] using eq
   exact ⟨(localwt.1 nz).1,(localwt.1 nz).2,by simp only[wt,eq,ite_true]⟩
  intro eq
  have nz:ur9 A≠0:=by simpa [flat] using eq
  obtain ⟨pos,ev,lb,cb⟩:=localwt.2 nz
  simp only[wt,eq,Bool.false_eq_true,ite_false]
  refine ⟨pos,ev,lb,?_⟩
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
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 have hf:spatialDegree f=spatialDegree A.layer.next:=uec _ _ A.layer.next_ne
 have low:=umP D sites
 have valid:=d.finish (R₀:=spatialDegree R) (z:=(B.den.natDegree:ℤ))
  (U:=spatialDegree A.P+spatialDegree B.next+(y₀.natDegree:ℤ)) (y:=(y₀.natDegree:ℤ))
  (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ)) (c:=∑ x∈sites,uf0 5 J x)
  (j:=ucG.Mass (A.secondG B) y₀ sites) (f:=spatialDegree A.layer.next)
  hk low ha ht (by
   simp only[EvenLine74.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ucW g sites sg,ucW rv sites sr,ucW k sites sk,
    ucW dd sites sd,ucW y sites sy,uo9 D input.cap sites sv,
    urE D sites sb,ucW f sites sf,hf] at total ⊢
   rw[hg,hy,hr,hd] at total
   exact total)
 unfold tt at valid
 push_cast at valid ⊢
 exact valid

theorem fees76 (data:A.TerminalData B r) (input:NativeInputs A r)
 (j:ℕ) (large:5≤j) (level:((2^j:ℕ):ℤ)=64 ∨ ((2^j:ℕ):ℤ)=128) (J e:K[X])
 (Jn:J≠0) (en:e≠0) (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
 (hpower:uADC data j) (dr:rationalDerivative (rho data)=0)
 (sites:Finset L)
 (sg:terminalSupport (ext (planeMap (A.secondG B))) ⊆ sites)
 (sr:terminalSupport (ext R) ⊆ sites)
 (sk:terminalSupport (ext A.terminalK) ⊆ sites)
 (sd:terminalSupport (ext (A.terminalD B)) ⊆ sites)
 (sy:terminalSupport (ext (A.terminalY B)) ⊆ sites)
 (sv:uil D ⊆ sites)
 (sb:ui8 D ⊆ sites)
 (sf:terminalSupport (ext A.layer.next) ⊆ sites)
 (st:terminalSupport (ur9 A) ⊆ sites)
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
 refine ⟨flat,?_⟩
 intro d ok
 have h32 : ∃ J₁ e₁:K[X], A.secondG B=J₁^(2^5) ∧ B.den=e₁^(2^5) := by
   have hj : j-5+5=j := by omega
   refine ⟨J^(2^(j-5)),e^(2^(j-5)),?_⟩
   rw [gPow,dPow,← pow_mul,← pow_mul,← pow_add,hj]
   exact ⟨rfl,rfl⟩
 obtain ⟨J₁,e₁,gPow32,dPow32⟩:=h32
 have ha:2*(∑x∈sites,ord x lead/2)=((D.gj 2).natDegree:ℤ)-z₀:=by
  unfold z₀ lead
  rw[←asum,←osum,Finset.mul_sum,←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun x _=>by omega)
 have ht:d.t*(2*(∑x∈sites,wt x))≤d.t*tt:=by
  unfold wt tt
  by_cases eq:flat=true
  ·simp only[eq,ite_true,lead,osum,z₀,le_refl]
  have nz:ur9 A≠0:=by simpa [flat] using eq
  simp only[if_neg eq]
  exact mul_le_mul_of_nonneg_left (uD1M data input J₁ e₁ gPow32 dPow32 sites st nz) (ok.1 (by simpa using eq))
 have point (x:L) (_:x∈sites):
  0≤d.val (ucY D x) (uem D x) (udQ D x)
   (ord x k) (2*ord x dd+ord x y) (ord x y) (ord x g-ord x rv)
   (uf0 j J x) (if 0<ord x g then ord x y else 0)
   (ord x g) (ord x f) (wt x) (ord x lead/2):=by
  obtain ⟨kind,atSite⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  have pl:=uC7P76 data input j large J e Jn en gPow dPow hpower x atSite pr
  have localwt:=uD1J data input.qn J₁ e₁ gPow32 dPow32 dr x pr
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  refine d.point76 (t:=wt x) level ok pl ?_ ?_
  ·intro eq
   have nz:ur9 A=0:=by simpa [flat] using eq
   exact ⟨(localwt.1 nz).1,(localwt.1 nz).2,by simp only[wt,eq,ite_true]⟩
  intro eq
  have nz:ur9 A≠0:=by simpa [flat] using eq
  obtain ⟨pos,ev,lb,cb⟩:=localwt.2 nz
  simp only[wt,eq,Bool.false_eq_true,ite_false]
  refine ⟨pos,ev,lb,?_⟩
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
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 have hf:spatialDegree f=spatialDegree A.layer.next:=uec _ _ A.layer.next_ne
 have low:=umP D sites
 have valid:=d.finish (R₀:=spatialDegree R) (z:=(B.den.natDegree:ℤ))
  (U:=spatialDegree A.P+spatialDegree B.next+(y₀.natDegree:ℤ)) (y:=(y₀.natDegree:ℤ))
  (b:=(D.n1:ℤ)) (v:=(D.n3:ℤ)) (c:=∑ x∈sites,uf0 j J x)
  (j:=ucG.Mass (A.secondG B) y₀ sites) (f:=spatialDegree A.layer.next)
  hk low ha ht (by
   simp only[EvenLine74.val,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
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
theorem uBTM {H db dt back δ R z K U y low b v a j c x S k i p L:ℤ}
  (caps:ucG.Joint53 H z y j) (extra:H=32→y=2048→z=0→j≤1800∨c≤0) (zn:0≤z) (mn:4*z+2*H≤y)
  (cc:4*c≤4*z+y) (xx:4*x≤8*z+y) (dz:H∣z) (dy:2*H∣y) (dc:2*H∣c) (dx:H∣x)
  (hk:2*k=K) (hi:i≤low) (hp:p≤back) (hl:L≤ -H∨Mode53.even=.even)
  (fee:Fee53 .even z y (8*(z:ℚ)+2*K-4*U-4*R) S)
  (sum:∀(P:ℤ) (d:Line53),ubJ P H → ub6 .even P d →
   0≤d.val (k-2*db-dt) (U-db-dt-δ) y (524288+z-R+db-δ) (a-d.offset*dt) (524288+z)
    c b v i p (2*δ) z L x S j):
  Band53 (min H 2048) z y j c x ∧ Fee53 .even z y (8*(z:ℚ)+2*K-4*U-4*R) S ∧
  ∀ d:Line53,ub6 .even (min H 2048) d →
   0≤d.total (min H 2048) db dt back δ R z K U y low b v a j c x S:=by
 refine ⟨band53 caps extra zn mn cc xx dz dy dc dx,fee,?_⟩
 have lev:ubJ (min H 2048) H:=by unfold ubJ;split<;>omega
 intro d eligible
 refine uAh1 hk hi hp ?_ lev d eligible (sum _ d lev eligible)
 exact hl.imp_left (fun h=>le_trans h (neg_le_neg (min_le_left _ _)))
end ProximityPrize.SubmissionBinaryLower.ube.ubf
