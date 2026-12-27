import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.TZH4New66
set_option Elab.async false

set_option linter.all false
set_option autoImplicit false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
set_option maxHeartbeats 45000000
set_option maxRecDepth 12000
variable {i b v k r e w g a z u n D y:ℤ} {j:ℕ}
structure Once71 (b k r w g a M:ℤ):Prop where
  get:b=1 → k=6 → r=7 → w=13 → g=8 → a=4 → 1≤M
structure Five72 (i b v e k r w g a Fm:ℤ):Prop where
  get:i=0 → b=0 → v=0 → e=1 → k=7 → r=7 → w=12 → g=8 → a=3 → 1≤Fm
structure Out72 (i b v e k r w g a U:ℤ):Prop where
  get:i=0 → b=0 → v=0 → e=0 → k=7 → r=6 → w=11 → g=8 → a=1 → 1≤U
private theorem thinFan73 {i b v k r e w g a z u n D:ℤ} {M Fm U:ℤ} (atThree:v=1 → a=1) (ii69:0<g → i≤e) (ww69:g=8 → 8≤r → w≤r+4+i) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 ≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤y) (mpos:0≤M) (spot:Once71 b k r w g a M) (fn:0≤Fm) (nu72:0≤U) (five:Five72 i b v e k r w g a Fm) (out:Out72 i b v e k r w g a U) :
  (0 ≤ 67*k+31*r-9*e-48*w-11*g+142*i-16*b-119*v+11*(4*D)+1*(a-a%2)+16*(g-g%16)+25*y+16*M+29*Fm+5*U) ∧
  (0 ≤ 29*k+15*r-4*e-19*w-7*g+48*i-53*v+7*(4*D)+4*(a-a%2)+5*(g-g%16)) ∧
  (0 ≤ 10*k+3*r-1*e-8*w+18*i+1*b+3*v+9*(a-a%2)+3*(g-g%16)+10*y) ∧
  (0 ≤ 48*k+18*r-5*e-36*w-4*g+103*i-20*b-71*v+4*(4*D)+6*(a-a%2)+12*(g-g%16)+31*y) ∧
  (0 ≤ 10*k+3*r-1*e-8*w+26*i-10*b-10*v+1*(a-a%2)+3*(g-g%16)+10*y+8*M) ∧
  (0 ≤ 17*k+10*r-3*e-12*w-4*g+31*i-34*v+4*(4*D)+1*(a-a%2)+3*(g-g%16)+2*M+6*Fm+1*U) ∧
  (0 ≤ 9*k+4*r-2*e-8*w+17*i-1*b-2*v+5*(a-a%2)+3*(g-g%16)+9*y+2*M+1*U) ∧
  (0 ≤ 431*k+200*r-52*e-309*w-71*g+911*i-103*b-764*v+71*(4*D)+6*(a-a%2)+94*(g-g%16)+155*y+103*M+28*Fm+34*U) := by
 obtain ⟨st,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=st
 norm_num at ord cs gd zd
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have row0 : 0≤ i := by clear * - ii;omega
  have row1 : 0≤ b := by clear * - bn;omega
  have row2 : 0≤ 1-i-v := by clear * - iv;omega
  have row3 : 0≤ e := by clear * - en;omega
  have row4 : 0≤ 1-e := by clear * - eu;omega
  have row5 : 0≤ r := by clear * - rn;omega
  have row6 : 0≤ k+i := by clear * - ki;omega
  have row7 : 0≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have row8 : 0≤ a := by clear * - an;omega
  have row9 : 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g := by omega
  have row10 : 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a := by omega
  have row11 : 0≤ 4*(u-z/4)-k+r-w ∧ 0≤ -(4*(u-z/4)-k+r-w) := by omega
  have row12 : 0≤ D+1 := by omega
  have row13 : 0≤ 2*k-w-4*v+3*i-b+r+i-w+b-e := by clear * - so er bi bn iv eu ii en vn wi;omega
  have row14 : 0≤ g ∧ 0≤ -(g) := by omega
  have row15 : 0≤ r+i-w := by omega
  have row16 : 0≤ -v ∨ 0≤ r-2 ∧ 0≤ -w := by omega
  have row17 : 0≤ 4*D+k-r+w ∨ 0≤ 4*D-k+r-w := by omega
  have row18 : 0≤ y := yn
  have row19 : 0≤ M := by omega
  have row20 : 0≤ Fm := fn
  have row21 : 0≤ U := nu72
  have row22 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have row23 : 0≤ v := by clear * - vn;omega
  have row24 : 0≤ i-b := by clear * - bi;omega
  have row25 : 0 ≤ k-r+w-1 ∨ 0 ≤ -1-k+r-w ∨ 0 ≤ D := by omega
  have row26 : 0≤ D+(u-z/4)-2*((u-z/4)/2) := by omega
  have row27 : 0≤ (u-z/4)-2*((u-z/4)/2) ∧ 0≤ 1-(u-z/4)+2*((u-z/4)/2) := by omega
  have row28 : 0≤ w ∨ 0≤ w+k := by omega
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  ·by_contra! bad64
   have bad : 0 ≤ -1-((67)*k+(31)*r+(-9)*e+(-48)*w+(-11)*g+(142)*i+(-16)*b+(-119)*v+(11)*(4*D)+(1)*(2*(a/2))+(16)*(16*(g/16))+(25)*y+16*M+29*Fm+5*U) := by clear * - bad64 yn mpos fn nu72;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row10.2,hh0]
   ·rcases lt_or_ge (g/16) (0) with hh1|hh1
    ·exfalso;linarith only[row9.2,row14.1,hh1]
    ·rcases lt_or_ge (u-z/4) (0) with hh2|hh2
     ·exfalso;linarith only[bad,row20,row0,row11.1,row12,row1,row14.2,row18,row4,row5,row6,row7,hh0,hh1,hh2,row19,row21]
     ·rcases row17 with row17|row17
      ·rcases row16 with row16|row16
       ·exfalso;linarith only[bad,row20,row0,row14.2,row15,row16,row17,row18,row3,row5,row7,hh0,hh1,row13,row19,row21]
       ·exfalso;linarith only[bad,row20,row0,row1,row14.2,row16.1,row16.2,row17,row18,row2,row4,row7,hh0,hh1,row19,row21]
      ·exfalso;linarith only[bad,row20,row0,row11.2,row1,row14.2,row17,row18,row5,row6,row7,hh0,hh1,hh2,row13,row19,row21]
  ·by_contra! bad64
   have bad : 0 ≤ -1-((29)*k+(15)*r+(-4)*e+(-19)*w+(-7)*g+(48)*i+(-53)*v+(7)*(4*D)+(4)*(2*(a/2))+(5)*(16*(g/16))) := by clear * - bad64 yn;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row10.2,hh0]
   ·rcases lt_or_ge (g/16) (0) with hh1|hh1
    ·exfalso;linarith only[row9.2,row14.1,hh1]
    ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
     ·exfalso;linarith only[row22.2,row4,row5,hh2]
     ·rcases lt_or_ge (u-z/4) (1) with hh3|hh3
      ·rcases row17 with row17|row17
       ·exfalso;linarith only[bad,row22.1,row11.1,row1,row14.2,row15,row17,row5,row7,hh0,hh1,hh2,hh3]
       ·rcases row16 with row16|row16
        ·exfalso;linarith only[bad,row22.1,row1,row14.2,row16,row17,row5,row6,row7,hh0,hh1,hh2]
        ·exfalso;linarith only[bad,row12,row1,row14.2,row16.1,row17,row4,row6,row7,hh0,hh1]
      ·exfalso;linarith only[bad,row0,row11.2,row12,row1,row14.2,row15,row2,row4,row7,hh0,hh1,hh3]
  ·by_contra! bad64
   have bad : 0 ≤ -1-((10)*k+(3)*r+(-1)*e+(-8)*w+(18)*i+(1)*b+(3)*v+(9)*(2*(a/2))+(3)*(16*(g/16))+(10)*y) := by clear * - bad64 yn;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row10.2,hh0]
   ·rcases lt_or_ge (g/16) (0) with hh1|hh1
    ·exfalso;linarith only[row9.2,row14.1,hh1]
    ·exfalso;linarith only[bad,row1,row18,row23,row3,row7,hh0,hh1,row13]
  ·by_contra! bad64
   have bad : 0 ≤ -1-((48)*k+(18)*r+(-5)*e+(-36)*w+(-4)*g+(103)*i+(-20)*b+(-71)*v+(4)*(4*D)+(6)*(2*(a/2))+(12)*(16*(g/16))+(31)*y) := by clear * - bad64 yn;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row10.2,hh0]
   ·rcases lt_or_ge (g/16) (0) with hh1|hh1
    ·exfalso;linarith only[row9.2,row14.1,hh1]
    ·rcases lt_or_ge ((r-e)/2) (0) with hh2|hh2
     ·exfalso;linarith only[row22.2,row4,row5,hh2]
     ·rcases row17 with row17|row17
      ·rcases row25 with row25|row25|row25
       ·exfalso;linarith only[bad,row0,row24,row14.2,row15,row17,row25,row18,row23,row4,row7,hh0,hh1]
       ·exfalso;linarith only[bad,row0,row24,row14.2,row17,row25,row18,row23,row4,row6,row7,hh0,hh1]
       ·exfalso;linarith only[bad,row0,row22.1,row1,row14.2,row15,row17,row25,row18,row23,row7,hh0,hh1,hh2]
      ·exfalso;linarith only[bad,row0,row22.1,row1,row14.2,row15,row17,row18,row23,row6,row7,hh0,hh1,hh2]
  ·by_contra! bad73
   have bad : 0≤ -1-((10)*k+(3)*r+(-1)*e+(-8)*w+(26)*i+(-10)*b+(-10)*v+(1)*(2*(a/2))+(3)*(16*(g/16))+(10)*y+8*M+0*Fm+0*U) := by clear * - bad73;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row10.2,hh0]
   ·rcases lt_or_ge (g/16) (0) with hh1|hh1
    ·exfalso;linarith only[row9.2,row14.1,hh1]
    ·exfalso;linarith only[bad,row0,row24,row15,row23,row7,hh0,hh1,row13,row19,row18]
  ·by_contra! bad73
   have bad : 0≤ -1-((17)*k+(10)*r+(-3)*e+(-12)*w+(-4)*g+(31)*i+(-34)*v+(4)*(4*D)+(1)*(2*(a/2))+(3)*(16*(g/16))+2*M+6*Fm+1*U) := by clear * - bad73;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row10.2,hh0]
   ·rcases lt_or_ge (g/16) (0) with hh1|hh1
    ·exfalso;linarith only[row9.2,row14.1,hh1]
    ·rcases row28 with row28|row28
     ·rcases lt_or_ge (u-z/4) (1) with hh3|hh3
      ·rcases lt_or_ge ((u-z/4)/2) (0) with hh4|hh4
       ·exfalso;linarith only[bad,row20,row11.1,row27.2,row12,row14.2,row1,row28,row2,row4,row6,row7,hh0,hh1,hh4,row19,row21]
       ·exfalso;linarith only[bad,row20,row26,row14.2,row1,row28,row3,row5,row7,hh0,hh1,hh3,hh4,row13,row19,row21]
      ·exfalso;linarith only[bad,row20,row0,row11.2,row12,row14.2,row15,row2,row4,hh0,hh1,hh3,row13,row19,row21]
     ·rcases row17 with row17|row17
      ·rcases row16 with row16|row16
       ·exfalso;linarith only[bad,row20,row0,row14.2,row15,row16,row17,row3,row5,hh0,hh1,row13,row19,row21]
       ·exfalso;linarith only[bad,row20,row0,row14.2,row1,row16.1,row16.2,row17,row2,row4,row7,hh0,hh1,row19,row21]
      ·exfalso;linarith only[bad,row20,row0,row14.2,row1,row28,row17,row3,row5,row7,hh0,hh1,row13,row19,row21]
  ·by_contra! bad73
   have bad : 0≤ -1-((9)*k+(4)*r+(-2)*e+(-8)*w+(17)*i+(-1)*b+(-2)*v+(5)*(2*(a/2))+(3)*(16*(g/16))+(9)*y+2*M+0*Fm+1*U) := by clear * - bad73;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row10.2,hh0]
   ·rcases lt_or_ge (g/16) (0) with hh1|hh1
    ·exfalso;linarith only[row9.2,row14.1,hh1]
    ·exfalso;linarith only[bad,row15,row23,row3,row6,row7,hh0,hh1,row13,row19,row21,row18]
  ·by_contra! bad73
   have bad : 0≤ -1-((431)*k+(200)*r+(-52)*e+(-309)*w+(-71)*g+(911)*i+(-103)*b+(-764)*v+(71)*(4*D)+(6)*(2*(a/2))+(94)*(16*(g/16))+(155)*y+103*M+28*Fm+34*U) := by clear * - bad73;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row10.2,hh0]
   ·rcases lt_or_ge (g/16) (0) with hh1|hh1
    ·exfalso;linarith only[row9.2,row14.1,hh1]
    ·rcases lt_or_ge (u-z/4) (0) with hh2|hh2
     ·exfalso;linarith only[bad,row20,row0,row11.1,row12,row14.2,row1,row4,row5,row6,row7,hh0,hh1,hh2,row19,row21,row18]
     ·rcases row17 with row17|row17
      ·rcases row16 with row16|row16
       ·exfalso;linarith only[bad,row20,row0,row14.2,row15,row16,row17,row3,row5,row7,hh0,hh1,row13,row19,row21,row18]
       ·exfalso;linarith only[bad,row20,row0,row14.2,row1,row16.1,row16.2,row17,row2,row4,row7,hh0,hh1,row19,row21,row18]
      ·exfalso;linarith only[bad,row20,row0,row11.2,row14.2,row1,row17,row5,row6,row7,hh0,hh1,hh2,row13,row19,row21,row18]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·have row0 : 0≤ i := by clear * - ii;omega
  have row1 : 0≤ i-b := by clear * - bi;omega
  have row2 : 0≤ b := by clear * - bn;omega
  have row3 : 0≤ v := by clear * - vn;omega
  have row4 : 0≤ 1-i-v := by clear * - iv;omega
  have row5 : 0≤ e := by clear * - en;omega
  have row6 : 0≤ 1-e := by clear * - eu;omega
  have row7 : 0≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have row8 : 0≤ a := by clear * - an;omega
  have row9 : 0≤ z := by omega
  have row10 : 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have row11 : 0 ≤ g-8*(g/8) ∧ 0 ≤ -(g-8*(g/8)) := by omega
  have row12 : 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g := by omega
  have row13 : 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a := by omega
  have row14 : 0≤ 4*u-z-k+r-w ∧ 0≤ -(4*u-z-k+r-w) := by omega
  have row15 : 0≤ D+u-2*(u/2) := by omega
  have row16 : 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2) := by omega
  have row17 : 0≤ D+1 := by omega
  have row18 : 0≤ w-r-i-1 ∨ 0≤ 2*k-w-4*v+3*i+r+i-w-e := by clear * - so er bi bn iv eu ii en vn;omega
  have row19 : 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by clear * - atThree iv ii;omega
  have row20 : 0≤ g-8 := by omega
  have row21 : 0≤ z ∧ 0≤ -(z) := by omega
  have row22 : 0≤ e-i := by clear * - ii69 ge;omega
  have row23 : 0≤ g-16 ∨ 0≤ 7-r ∨ 0≤ r+4+i-w := by clear * - ww69 ge gd;omega
  have row24 : 0≤ r-g := by omega
  have row25 : 0≤ r+i-w ∨ 0≤ w-2*g-a+r ∧ 0≤ -w+2*g+a-r := by omega
  have row26 : 0≤ 2*r+i-w := by omega
  have row27 : 0≤ y := yn
  have row28 : 0≤ -e ∨ 0≤ -a ∨ 0≤ i-1 ∨ 0≤ v-1 ∨ 0≤ y-1 := by clear * - ex ge eu ii vn;omega
  have row29 : 0≤ M := by omega
  have row30 : 0≤ Fm := fn
  have row31 : 0≤ U := nu72
  have row32 : 0≤ 8-g+16*(g/16) := by omega
  have row33 : 0≤ 8-g ∨ 0≤ g-16 := by omega
  have row34 : 0≤ r+i-w ∨ 0≤ 2*r+2*i-w+e-a+2*(a/2) := by clear * - wf wc er ii en;omega
  have row35 : 0≤ 8-g ∨ 0≤ g-3*(g-16*(g/16)) := by omega
  have row36 : 0≤ -i ∨ 0≤ i-1 := by omega
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  ·by_contra! bad64
   have bad : 0 ≤ -1-((67)*k+(31)*r+(-9)*e+(-48)*w+(-11)*g+(142)*i+(-16)*b+(-119)*v+(11)*(4*D)+(1)*(2*(a/2))+(16)*(16*(g/16))+(25)*y+16*M+29*Fm+5*U) := by clear * - bad64 yn mpos fn nu72;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row13.2,hh0]
   ·rcases lt_or_ge (g/16) (0) with hh1|hh1
    ·exfalso;linarith only[row12.2,row20,hh1]
    ·rcases row25 with row25|row25
     ·rcases row18 with row18|row18
      ·exfalso;linarith only[row25,row18]
      ·exfalso;linarith only[bad,row30,row0,row2,row17,row20,row24,row3,row27,row5,row7,hh0,hh1,row18,row29,row31]
     ·rcases row18 with row18|row18
      ·rcases lt_or_ge ((r-e)/2) (4) with hh4|hh4
       ·exfalso;linarith only[row10.2,row20,row24,row6,hh4]
       ·rcases lt_or_ge u (2) with hh5|hh5
        ·exfalso;linarith only[row9,row14.1,row2,row20,row24,row3,row7,hh5,row18]
        ·rcases lt_or_ge (u/2) (1) with hh6|hh6
         ·exfalso;linarith only[row16.2,hh5,hh6]
         ·rcases lt_or_ge a (3) with hh7|hh7
          ·exfalso;linarith only[bad,row30,row0,row13.2,row14.2,row15,row2,row21.2,row24,row25.2,row27,row4,row6,row7,hh1,hh6,hh7,row29,row31]
          ·rcases lt_or_ge k (6) with hh8|hh8
           ·exfalso;linarith only[bad,row30,row10.1,row13.2,row14.2,row15,row2,row21.2,row24,row3,row25.2,row27,row4,row7,hh1,hh4,hh6,hh8,row29,row22,row31]
           ·rcases lt_or_ge u (3) with hh9|hh9
            ·exfalso;linarith only[bad,row30,row0,row9,row10.1,row13.2,row14.1,row15,row2,row25.1,row27,row6,row7,hh1,hh4,hh6,hh7,hh8,hh9,row29,row31]
            ·rcases row23 with row23|row23|row23
             ·rcases lt_or_ge (g/16) (1) with hh12|hh12
              ·exfalso;linarith only[row12.2,hh12,row23]
              ·rcases lt_or_ge (g/8) (4) with hh13|hh13
               ·exfalso;linarith only[bad,row30,row0,row11.2,row13.2,row2,row17,row24,row3,row25.2,row26,row27,row6,row7,hh12,hh13,row29,row31]
               ·rcases lt_or_ge (g/16) (2) with hh15|hh15
                ·exfalso;linarith only[row11.1,row12.2,hh13,hh15]
                ·exfalso;linarith only[bad,row30,row0,row12.2,row13.2,row2,row17,row24,row3,row25.2,row26,row27,row6,row7,hh15,row29,row31]
             ·exfalso;linarith only[row20,row24,row23]
             ·rcases lt_or_ge (a/2) (5) with hh12|hh12
              ·rcases row19 with row19|row19
               ·rcases lt_or_ge r (11) with hh14|hh14
                ·exfalso;linarith only[bad,row30,row0,row1,row13.2,row14.2,row17,row21.2,row24,row25.2,row27,row6,hh1,hh14,hh9,row29,row23,row19,row31]
                ·rcases lt_or_ge w (15) with hh15|hh15
                 ·exfalso;linarith only[bad,row30,row0,row1,row13.2,row14.2,row17,row21.2,row24,row25.2,row27,row6,hh1,hh14,hh15,hh9,row29,row19,row31]
                 ·rcases lt_or_ge (g/8) (2) with hh16|hh16
                  ·exfalso;linarith only[row11.2,row13.2,row25.2,hh12,hh14,hh15,hh16]
                  ·rcases row28 with row28|row28|row28|row28|row28
                   ·exfalso;linarith only[bad,row30,row0,row11.1,row12.2,row13.2,row2,row17,row24,row3,row25.2,row27,row28,row7,hh16,row29,row23,row31]
                   ·exfalso;linarith only[row28,hh7]
                   ·exfalso;linarith only[bad,row30,row11.1,row12.2,row13.2,row2,row17,row24,row3,row25.2,row27,row28,row6,row7,hh16,row29,row23,row31]
                   ·exfalso;linarith only[row28,row19]
                   ·exfalso;linarith only[bad,row30,row0,row11.1,row12.2,row13.2,row2,row17,row24,row3,row25.2,row28,row6,row7,hh16,row29,row23,row31]
               ·exfalso;linarith only[hh7,row19.2]
              ·rcases row28 with row28|row28|row28|row28|row28
               ·exfalso;linarith only[bad,row30,row0,row13.1,row14.2,row2,row17,row20,row21.2,row25.1,row27,row28,row7,hh1,hh12,hh9,row29,row23,row31]
               ·exfalso;linarith only[row13.1,row28,hh12]
               ·exfalso;linarith only[bad,row30,row13.1,row14.2,row2,row17,row21.2,row25.1,row27,row28,row4,row6,row7,hh1,hh12,hh9,row29,row23,row31]
               ·exfalso;linarith only[bad,row30,row0,row13.1,row2,row17,row20,row25.1,row27,row28,row6,row7,hh1,hh12,row29,row23,row31]
               ·exfalso;linarith only[bad,row30,row0,row13.1,row14.2,row2,row17,row20,row21.2,row25.1,row28,row6,row7,hh1,hh12,hh9,row29,row23,row31]
      ·exfalso;linarith only[bad,row30,row0,row8,row17,row20,row24,row3,row25.1,row27,row5,row7,hh0,hh1,row18,row29,row31]
  ·by_contra! bad64
   have bad : 0 ≤ -1-((29)*k+(15)*r+(-4)*e+(-19)*w+(-7)*g+(48)*i+(-53)*v+(7)*(4*D)+(4)*(2*(a/2))+(5)*(16*(g/16))) := by clear * - bad64 yn;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row13.2,hh0]
   ·rcases lt_or_ge (g/16) (0) with hh1|hh1
    ·exfalso;linarith only[row12.2,row20,hh1]
    ·rcases row25 with row25|row25
     ·rcases lt_or_ge ((r-e)/2) (4) with hh3|hh3
      ·exfalso;linarith only[row10.2,row20,row24,row6,hh3]
      ·exfalso;linarith only[bad,row10.1,row2,row17,row24,row3,row25,row6,row7,hh0,hh1,hh3]
     ·rcases row23 with row23|row23|row23
      ·exfalso;linarith only[bad,row0,row12.2,row13.2,row2,row17,row24,row3,row25.2,row26,row6,row7,row23]
      ·exfalso;linarith only[row20,row24,row23]
      ·rcases lt_or_ge ((r-e)/2) (4) with hh4|hh4
       ·exfalso;linarith only[row10.2,row20,row24,row6,hh4]
       ·rcases lt_or_ge w (9) with hh5|hh5
        ·exfalso;linarith only[bad,row0,row10.1,row2,row17,row20,row24,row3,row7,hh0,hh1,hh4,hh5]
        ·rcases lt_or_ge u (2) with hh6|hh6
         ·exfalso;linarith only[bad,row9,row10.1,row14.1,row2,row17,row24,row3,row7,hh0,hh1,hh4,hh5,hh6,row22]
         ·rcases row19 with row19|row19
          ·rcases lt_or_ge (u/2) (1) with hh8|hh8
           ·exfalso;linarith only[row16.2,hh6,hh8]
           ·exfalso;linarith only[bad,row0,row13.2,row14.2,row15,row2,row21.2,row24,row25.2,row6,row7,hh1,hh8,row23,row19]
          ·exfalso;linarith only[bad,row0,row10.1,row13.2,row14.2,row2,row17,row21.2,row24,row25.2,row6,row7,hh1,hh4,hh6,row19.2]
  ·by_contra! bad64
   have bad : 0 ≤ -1-((10)*k+(3)*r+(-1)*e+(-8)*w+(18)*i+(1)*b+(3)*v+(9)*(2*(a/2))+(3)*(16*(g/16))+(10)*y) := by clear * - bad64 yn;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row13.2,hh0]
   ·rcases lt_or_ge (g/16) (0) with hh1|hh1
    ·exfalso;linarith only[row12.2,row20,hh1]
    ·rcases lt_or_ge ((r-e)/2) (4) with hh2|hh2
     ·exfalso;linarith only[row10.2,row20,row24,row6,hh2]
     ·rcases row25 with row25|row25
      ·rcases row18 with row18|row18
       ·exfalso;linarith only[row25,row18]
       ·exfalso;linarith only[bad,row2,row3,row27,row5,row7,hh0,hh1,row18]
      ·rcases row18 with row18|row18
       ·rcases lt_or_ge u (2) with hh5|hh5
        ·exfalso;linarith only[row9,row14.1,row2,row20,row24,row3,row7,hh5,row18]
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·exfalso;linarith only[bad,row0,row10.1,row11.2,row13.2,row14.2,row2,row21.2,row24,row3,row25.2,row27,row7,hh1,hh2,hh5,hh7]
         ·rcases row28 with row28|row28|row28|row28|row28
          ·exfalso;linarith only[bad,row0,row11.1,row12.2,row13.2,row2,row24,row3,row25.2,row27,row28,row7,hh0,hh7]
          ·exfalso;linarith only[row0,row24,row25.2,row28,row18]
          ·exfalso;linarith only[bad,row11.1,row12.2,row13.2,row2,row24,row3,row25.2,row27,row28,row6,row7,hh7,row18]
          ·exfalso;linarith only[bad,row0,row11.1,row12.2,row13.2,row2,row24,row25.2,row27,row28,row6,row7,hh0,hh7]
          ·exfalso;linarith only[bad,row0,row11.1,row12.2,row13.2,row2,row24,row3,row25.2,row28,row6,row7,hh0,hh7]
       ·exfalso;linarith only[bad,row2,row3,row27,row5,row7,hh0,hh1,row18]
  ·by_contra! bad64
   have bad : 0 ≤ -1-((48)*k+(18)*r+(-5)*e+(-36)*w+(-4)*g+(103)*i+(-20)*b+(-71)*v+(4)*(4*D)+(6)*(2*(a/2))+(12)*(16*(g/16))+(31)*y) := by clear * - bad64 yn;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row13.2,hh0]
   ·rcases lt_or_ge (g/16) (0) with hh1|hh1
    ·exfalso;linarith only[row12.2,row20,hh1]
    ·rcases lt_or_ge ((r-e)/2) (4) with hh2|hh2
     ·exfalso;linarith only[row10.2,row20,row24,row6,hh2]
     ·rcases row25 with row25|row25
      ·rcases lt_or_ge (g/8) (2) with hh5|hh5
       ·exfalso;linarith only[bad,row0,row10.1,row11.2,row2,row17,row24,row3,row25,row27,row7,hh0,hh1,hh2,hh5]
       ·exfalso;linarith only[bad,row0,row11.1,row12.2,row2,row17,row24,row3,row25,row27,row6,row7,hh0,hh5]
      ·rcases lt_or_ge w (9) with hh4|hh4
       ·exfalso;linarith only[bad,row0,row10.1,row2,row17,row20,row24,row3,row27,row7,hh0,hh1,hh2,hh4]
       ·rcases lt_or_ge k (5) with hh5|hh5
        ·exfalso;linarith only[bad,row10.1,row2,row17,row24,row3,row27,row7,hh0,hh1,hh2,hh4,hh5,row22]
        ·rcases lt_or_ge u (2) with hh6|hh6
         ·exfalso;linarith only[bad,row0,row8,row9,row14.1,row2,row17,row3,row25.1,row27,row6,row7,hh0,hh1,hh5,hh6]
         ·rcases lt_or_ge (u/2) (1) with hh7|hh7
          ·exfalso;linarith only[row16.2,hh6,hh7]
          ·rcases lt_or_ge (a/2) (1) with hh8|hh8
           ·exfalso;linarith only[bad,row0,row13.2,row14.2,row15,row2,row21.2,row24,row3,row25.2,row27,row6,row7,hh1,hh7,hh8]
           ·rcases lt_or_ge a (3) with hh9|hh9
            ·exfalso;linarith only[bad,row0,row14.2,row15,row2,row21.2,row24,row3,row25.2,row27,row6,row7,hh1,hh7,hh8,hh9]
            ·rcases lt_or_ge k (6) with hh10|hh10
             ·exfalso;linarith only[bad,row10.1,row13.2,row14.2,row15,row2,row21.2,row24,row3,row25.2,row27,row7,hh1,hh10,hh2,hh7,hh8,row22]
             ·rcases lt_or_ge u (3) with hh11|hh11
              ·exfalso;linarith only[bad,row0,row9,row14.1,row15,row2,row3,row25.1,row27,row6,row7,hh1,hh10,hh11,hh7,hh8,hh9]
              ·rcases row23 with row23|row23|row23
               ·rcases lt_or_ge (g/16) (1) with hh13|hh13
                ·exfalso;linarith only[row12.2,hh13,row23]
                ·exfalso;linarith only[bad,row0,row12.2,row13.2,row2,row17,row24,row3,row25.2,row26,row27,row6,row7,hh13]
               ·exfalso;linarith only[row20,row24,row23]
               ·rcases lt_or_ge (g/8) (2) with hh13|hh13
                ·rcases row19 with row19|row19
                 ·exfalso;linarith only[bad,row0,row1,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row27,row6,row7,hh1,hh11,hh13,row23,row19]
                 ·exfalso;linarith only[hh9,row19.2]
                ·rcases lt_or_ge u (4) with hh14|hh14
                 ·exfalso;linarith only[bad,row0,row9,row11.1,row12.2,row14.1,row2,row17,row3,row25.1,row27,row6,row7,hh13,hh14,hh8,hh9]
                 ·exfalso;linarith only[bad,row0,row1,row11.1,row12.2,row13.2,row14.2,row17,row21.2,row24,row25.2,row27,row6,row7,hh13,hh14,row23]
  ·by_contra! bad73
   have bad : 0≤ -1-((10)*k+(3)*r+(-1)*e+(-8)*w+(26)*i+(-10)*b+(-10)*v+(1)*(2*(a/2))+(3)*(16*(g/16))+(10)*y+8*M+0*Fm+0*U) := by clear * - bad73;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row13.2,hh0]
   ·rcases lt_or_ge ((r-e)/2) (4) with hh1|hh1
    ·exfalso;linarith only[row10.2,row20,row24,row6,hh1]
    ·rcases row25 with row25|row25
     ·rcases row18 with row18|row18
      ·exfalso;linarith only[row25,row18]
      ·exfalso;linarith only[bad,row0,row1,row20,row25,row3,row7,hh0,row18,row29,row32,row27]
     ·rcases row18 with row18|row18
      ·rcases lt_or_ge u (2) with hh4|hh4
       ·exfalso;linarith only[row9,row14.1,row2,row20,row24,row3,row7,hh4,row18]
       ·rcases lt_or_ge w (11) with hh6|hh6
        ·exfalso;linarith only[bad,row0,row1,row10.1,row13.2,row14.2,row20,row21.2,row24,row25.2,row7,hh1,hh4,hh6,row29,row32,row27]
        ·rcases row33 with row33|row33
         ·rcases row36 with row36|row36
          ·rcases lt_or_ge k (6) with hh9|hh9
           ·exfalso;linarith only[row36,row2,row3,row7,hh6,hh9]
           ·rcases lt_or_ge u (3) with hh10|hh10
            ·rcases lt_or_ge (a/2) (3) with hh11|hh11
             ·rcases row19 with row19|row19
              ·exfalso;linarith only[bad,row0,row1,row9,row13.2,row14.1,row25.2,row6,hh10,hh11,hh9,row29,row33,row19,row32,row27]
              ·exfalso;linarith only[row24,row25.2,hh6,row33,row19.2]
             ·rcases row28 with row28|row28|row28|row28|row28
              ·exfalso;linarith only[bad,row28,row0,row1,row9,row13.1,row14.1,row20,row25.1,row3,row7,hh10,hh11,row29,row32,row27]
              ·exfalso;linarith only[row28,row13.1,hh11]
              ·exfalso;linarith only[row36,row28]
              ·exfalso;linarith only[bad,row28,row0,row1,row9,row13.1,row14.1,row20,row25.1,row6,row7,hh10,hh11,row29,row32,row27]
              ·exfalso;linarith only[bad,row28,row0,row1,row9,row13.1,row14.1,row20,row25.1,row3,row6,row7,hh10,hh11,row29,row32]
            ·rcases row23 with row23|row23|row23
             ·exfalso;linarith only[row33,row23]
             ·exfalso;linarith only[row20,row24,row23]
             ·rcases row28 with row28|row28|row28|row28|row28
              ·rcases lt_or_ge (a/2) (6) with hh13|hh13
               ·exfalso;linarith only[bad,row28,row0,row1,row13.2,row14.2,row20,row21.2,row25.2,row7,hh10,hh13,row29,row23,row32,row27]
               ·exfalso;linarith only[bad,row28,row0,row1,row20,row3,row7,hh13,row29,row23,row32,row27]
              ·exfalso;linarith only[row28,row24,row25.2,hh6,row33]
              ·exfalso;linarith only[row36,row28]
              ·exfalso;linarith only[bad,row28,row0,row1,row10.1,row13.2,row20,row24,row25.2,row7,hh1,row29,row23,row32,row27]
              ·exfalso;linarith only[bad,row28,row0,row1,row13.2,row14.2,row20,row21.2,row25.2,row3,row6,row7,hh10,row29,row23,row32]
          ·rcases lt_or_ge w (13) with hh9|hh9
           ·exfalso;linarith only[bad,row36,row1,row10.1,row13.2,row20,row25.2,row3,row7,hh1,hh9,row29,row22,row32,row27]
           ·rcases lt_or_ge (a/2) (3) with hh10|hh10
            ·exfalso;linarith only[row36,row10.1,row13.2,row25.2,hh1,hh10,hh9,row22,row33]
            ·rcases lt_or_ge k (6) with hh11|hh11
             ·exfalso;linarith only[bad,row10.1,row20,row3,row4,row7,hh1,hh10,hh11,hh9,row29,row22,row32,row27]
             ·rcases row23 with row23|row23|row23
              ·exfalso;linarith only[row33,row23]
              ·exfalso;linarith only[row36,row10.1,hh1,row22,row23]
              ·rcases lt_or_ge u (3) with hh13|hh13
               ·exfalso;linarith only[bad,row36,row1,row9,row13.2,row14.1,row20,row25.2,row3,row6,row7,hh11,hh13,row29,row32,row27]
               ·exfalso;linarith only[bad,row36,row1,row13.2,row14.2,row20,row21.2,row25.2,row3,row6,row7,hh13,row29,row23,row32,row27]
         ·rcases row35 with row35|row35
          ·exfalso;linarith only[row35,row33]
          ·rcases row28 with row28|row28|row28|row28|row28
           ·rcases row34 with row34|row34
            ·exfalso;linarith only[bad,row28,row0,row1,row3,row7,hh0,row29,row34,row35,row33,row27]
            ·exfalso;linarith only[bad,row28,row0,row1,row25.2,row26,row3,row7,row29,row34,row35,row27]
           ·exfalso;linarith only[bad,row28,row0,row1,row13.2,row24,row25.2,row3,row6,row7,row29,row35,row33,row27]
           ·exfalso;linarith only[bad,row28,row1,row13.2,row25.2,row26,row3,row6,row7,row29,row35,row27]
           ·exfalso;linarith only[bad,row28,row0,row1,row13.2,row25.2,row26,row6,row7,row29,row35,row27]
           ·exfalso;linarith only[bad,row28,row0,row1,row13.2,row25.2,row26,row3,row6,row7,row29,row35]
      ·exfalso;linarith only[bad,row1,row20,row3,row5,row7,hh0,row18,row29,row32,row27]
  ·by_contra! bad73
   have bad : 0≤ -1-((17)*k+(10)*r+(-3)*e+(-12)*w+(-4)*g+(31)*i+(-34)*v+(4)*(4*D)+(1)*(2*(a/2))+(3)*(16*(g/16))+2*M+6*Fm+1*U) := by clear * - bad73;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row13.2,hh0]
   ·rcases lt_or_ge (g/16) (0) with hh1|hh1
    ·exfalso;linarith only[row12.2,row20,hh1]
    ·rcases row25 with row25|row25
     ·exfalso;linarith only[bad,row30,row0,row2,row17,row20,row24,row25,row6,row7,hh0,hh1,row29,row31]
     ·rcases row18 with row18|row18
      ·rcases lt_or_ge ((r-e)/2) (4) with hh4|hh4
       ·exfalso;linarith only[row10.2,row20,row24,row6,hh4]
       ·rcases lt_or_ge u (2) with hh5|hh5
        ·exfalso;linarith only[row9,row14.1,row2,row20,row24,row3,row7,hh5,row18]
        ·rcases lt_or_ge (u/2) (1) with hh6|hh6
         ·exfalso;linarith only[row16.2,hh5,hh6]
         ·rcases lt_or_ge u (3) with hh7|hh7
          ·exfalso;linarith only[bad,row30,row0,row9,row10.1,row13.2,row14.1,row15,row2,row20,row24,row25.2,row3,row7,hh1,hh4,hh6,hh7,row29,row31]
          ·rcases row23 with row23|row23|row23
           ·rcases lt_or_ge (g/16) (1) with hh10|hh10
            ·exfalso;linarith only[row12.2,hh10,row23]
            ·exfalso;linarith only[bad,row30,row0,row13.2,row2,row17,row24,row25.2,row26,row6,row7,hh10,row29,row31]
           ·exfalso;linarith only[row20,row24,row23]
           ·rcases row19 with row19|row19
            ·exfalso;linarith only[bad,row30,row0,row13.2,row14.2,row2,row17,row21.2,row24,row25.2,row6,row7,hh1,hh7,row29,row23,row19,row31]
            ·exfalso;linarith only[bad,row30,row0,row12.2,row13.2,row14.2,row2,row17,row21.2,row24,row25.2,row4,row6,row7,hh7,row29,row19.2,row31]
      ·exfalso;linarith only[bad,row30,row8,row2,row17,row20,row25.1,row5,row7,hh0,hh1,row18,row29,row22,row31]
  ·by_contra! bad73
   have bad : 0≤ -1-((9)*k+(4)*r+(-2)*e+(-8)*w+(17)*i+(-1)*b+(-2)*v+(5)*(2*(a/2))+(3)*(16*(g/16))+(9)*y+2*M+0*Fm+1*U) := by clear * - bad73;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row13.2,hh0]
   ·rcases lt_or_ge (g/16) (0) with hh1|hh1
    ·exfalso;linarith only[row12.2,row20,hh1]
    ·rcases row25 with row25|row25
     ·exfalso;linarith only[bad,row2,row20,row24,row25,row3,row6,row7,hh0,hh1,row29,row31,row27]
     ·rcases row28 with row28|row28|row28|row28|row28
      ·exfalso;linarith only[bad,row28,row0,row13.2,row2,row20,row24,row25.2,row3,row7,hh0,hh1,row29,row31,row27]
      ·exfalso;linarith only[bad,row28,row0,row2,row20,row24,row25.2,row3,row6,row7,hh0,hh1,row29,row31,row27]
      ·exfalso;linarith only[bad,row28,row13.2,row2,row20,row24,row25.2,row3,row6,row7,hh0,hh1,row29,row31,row27]
      ·exfalso;linarith only[bad,row28,row0,row13.2,row2,row20,row24,row25.2,row6,row7,hh0,hh1,row29,row31,row27]
      ·exfalso;linarith only[bad,row28,row0,row13.2,row2,row20,row24,row25.2,row3,row6,row7,hh0,hh1,row29,row31]
  ·by_contra! bad73
   have bad : 0≤ -1-((431)*k+(200)*r+(-52)*e+(-309)*w+(-71)*g+(911)*i+(-103)*b+(-764)*v+(71)*(4*D)+(6)*(2*(a/2))+(94)*(16*(g/16))+(155)*y+103*M+28*Fm+34*U) := by clear * - bad73;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row13.2,hh0]
   ·rcases lt_or_ge ((r-e)/2) (4) with hh3|hh3
    ·exfalso;linarith only[row10.2,row20,row24,row6,hh3]
    ·rcases row25 with row25|row25
     ·exfalso;linarith only[bad,row30,row0,row10.1,row2,row17,row20,row24,row25,row3,row7,hh0,hh3,row29,row32,row31,row27]
     ·rcases row23 with row23|row23|row23
      ·rcases lt_or_ge (g/16) (1) with hh9|hh9
       ·exfalso;linarith only[hh9,row23,row32]
       ·rcases row28 with row28|row28|row28|row28|row28
        ·rcases lt_or_ge (u/2) (6) with hh11|hh11
         ·exfalso;linarith only[bad,row28,row30,row0,row9,row13.2,row14.1,row16.2,row2,row17,row24,row25.2,row26,row3,row7,hh11,hh9,row29,row31,row27]
         ·exfalso;linarith only[bad,row28,row30,row0,row13.2,row14.2,row15,row2,row17,row21.2,row25.2,row26,row3,row7,hh11,hh9,row29,row32,row31,row27]
        ·exfalso;linarith only[bad,row28,row30,row0,row13.2,row2,row17,row24,row25.2,row3,row6,row7,hh9,row29,row23,row31,row27]
        ·exfalso;linarith only[bad,row28,row30,row13.2,row2,row17,row24,row25.2,row26,row3,row6,row7,hh9,row29,row32,row31,row27]
        ·exfalso;linarith only[bad,row28,row30,row0,row13.2,row2,row17,row24,row25.2,row26,row6,row7,hh9,row29,row32,row31,row27]
        ·exfalso;linarith only[bad,row28,row30,row0,row13.2,row2,row17,row24,row25.2,row26,row3,row6,row7,hh9,row29,row32,row31]
      ·exfalso;linarith only[row20,row24,row23]
      ·rcases lt_or_ge (u/2) (1) with hh9|hh9
       ·exfalso;linarith only[bad,row30,row0,row9,row10.1,row14.1,row16.2,row2,row17,row20,row24,row3,row7,hh0,hh3,hh9,row29,row32,row31,row27]
       ·rcases lt_or_ge u (3) with hh10|hh10
        ·exfalso;linarith only[bad,row30,row0,row9,row10.1,row13.2,row14.1,row15,row2,row20,row24,row25.2,row3,row7,hh10,hh3,hh9,row29,row32,row31,row27]
        ·rcases row19 with row19|row19
         ·exfalso;linarith only[bad,row30,row0,row1,row13.2,row14.2,row17,row20,row21.2,row25.2,row6,row7,hh10,row29,row23,row19,row32,row31,row27]
         ·exfalso;linarith only[bad,row30,row0,row1,row13.2,row14.2,row17,row21.2,row24,row25.2,row4,row6,row7,hh10,row29,row19.2,row32,row31,row27]
 ·have row0 : 0≤ i := by clear * - ii;omega
  have row1 : 0≤ i-b := by clear * - bi;omega
  have row2 : 0≤ b := by clear * - bn;omega
  have row3 : 0≤ v := by clear * - vn;omega
  have row4 : 0≤ e := by clear * - en;omega
  have row5 : 0≤ 1-e := by clear * - eu;omega
  have row6 : 0≤ r := by clear * - rn;omega
  have row7 : 0≤ k+i := by clear * - ki;omega
  have row8 : 0≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have row9 : 0≤ a := by clear * - an;omega
  have row10 : 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)) := by omega
  have row11 : 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g := by omega
  have row12 : 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a := by omega
  have row13 : 0≤ w-r-i-1 ∨ 0≤ 2*k-w-4*v+3*i+r+i-w-e := by clear * - so er bi bn iv eu ii en vn;omega
  have row14 : 0≤ g-8 := by omega
  have row15 : 0≤ k-r+w ∧ 0≤ -(k-r+w) := by omega
  have row16 : 0≤ 4*n-a-2*g+w+r ∨ 0≤ 8*n-2*g+r+i := by omega
  have row17 : 0≤ D-2*(n/2) := by omega
  have row18 : 0≤ n-2*(n/2) ∧ 0≤ 1-n+2*(n/2) := by omega
  have row19 : 0≤ y := yn
  have row20 : 0≤ M := by omega
  have row21 : 0≤ Fm := fn
  have row22 : 0≤ U := nu72
  have row23 : 0≤ 1-i-v := by clear * - iv;omega
  have row24 : 0 ≤ r-e-2*((r-e)/2) ∧ 0 ≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have row25 : 0≤ e-i := by clear * - ii69 ge;omega
  have row26 : 0≤ 8-g+16*(g/16) := by omega
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  ·by_contra! bad64
   have bad : 0 ≤ -1-((67)*k+(31)*r+(-9)*e+(-48)*w+(-11)*g+(142)*i+(-16)*b+(-119)*v+(11)*(4*D)+(1)*(2*(a/2))+(16)*(16*(g/16))+(25)*y+16*M+29*Fm+5*U) := by clear * - bad64 yn mpos fn nu72;omega
   rcases row13 with row13|row13
   ·exfalso;linarith only[row15.2,row7,row13]
   ·rcases lt_or_ge (a/2) (0) with hh1|hh1
    ·exfalso;linarith only[row9,row12.2,hh1]
    ·rcases lt_or_ge (g/16) (0) with hh2|hh2
     ·exfalso;linarith only[row11.2,row14,hh2]
     ·rcases row16 with row16|row16
      ·exfalso;linarith only[bad,row21,row0,row9,row2,row14,row15.2,row3,row16,row17,row18.2,row19,row8,hh1,hh2,row13,row20,row22]
      ·rcases lt_or_ge (n/2) (1) with hh6|hh6
       ·exfalso;linarith only[bad,row21,row0,row2,row14,row15.2,row3,row16,row17,row18.2,row19,row5,row8,hh1,hh2,hh6,row20,row22]
       ·rcases lt_or_ge g (9) with hh7|hh7
        ·exfalso;linarith only[bad,row21,row0,row1,row17,row19,row4,row6,row7,row8,hh1,hh2,hh6,hh7,row13,row20,row22]
        ·rcases lt_or_ge (g/8) (2) with hh8|hh8
         ·exfalso;linarith only[row10.2,hh7,hh8]
         ·rcases lt_or_ge (n/2) (2) with hh9|hh9
          ·exfalso;linarith only[bad,row21,row0,row10.1,row11.2,row2,row15.2,row3,row16,row17,row18.2,row19,row5,row8,hh1,hh8,hh9,row20,row22]
          ·exfalso;linarith only[bad,row21,row0,row1,row10.1,row11.2,row17,row19,row4,row6,row7,row8,hh1,hh8,hh9,row13,row20,row22]
  ·by_contra! bad64
   have bad : 0 ≤ -1-((29)*k+(15)*r+(-4)*e+(-19)*w+(-7)*g+(48)*i+(-53)*v+(7)*(4*D)+(4)*(2*(a/2))+(5)*(16*(g/16))) := by clear * - bad64 yn;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row9,row12.2,hh0]
   ·rcases lt_or_ge (g/16) (0) with hh1|hh1
    ·exfalso;linarith only[row11.2,row14,hh1]
    ·rcases row16 with row16|row16
     ·exfalso;linarith only[bad,row9,row2,row14,row15.2,row3,row16,row17,row18.2,row23,row5,row7,row8,hh0,hh1]
     ·rcases lt_or_ge ((r-e)/2) (0) with hh3|hh3
      ·exfalso;linarith only[row24.2,row5,row6,hh3]
      ·rcases lt_or_ge (n/2) (1) with hh5|hh5
       ·exfalso;linarith only[bad,row2,row14,row15.2,row3,row16,row17,row18.2,row23,row5,row8,hh0,hh1,hh5]
       ·rcases lt_or_ge g (9) with hh6|hh6
        ·exfalso;linarith only[bad,row24.1,row2,row15.2,row17,row6,row7,row8,hh0,hh1,hh3,hh5,hh6]
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·exfalso;linarith only[row10.2,hh6,hh7]
         ·rcases lt_or_ge r (4) with hh8|hh8
          ·rcases lt_or_ge (n/2) (2) with hh9|hh9
           ·exfalso;linarith only[row10.1,row3,row16,row18.2,row23,hh7,hh8,hh9]
           ·rcases lt_or_ge (g/8) (3) with hh10|hh10
            ·exfalso;linarith only[bad,row24.1,row10.2,row11.2,row2,row15.2,row17,row6,row7,row8,hh0,hh10,hh3,hh9]
            ·exfalso;linarith only[bad,row24.1,row10.1,row11.2,row2,row15.2,row3,row16,row17,row18.2,row7,row8,hh0,hh10,hh3,row25]
          ·exfalso;linarith only[bad,row10.1,row11.2,row2,row15.2,row3,row16,row17,row18.2,row23,row5,row8,hh0,hh7,hh8]
  ·by_contra! bad64
   have bad : 0 ≤ -1-((10)*k+(3)*r+(-1)*e+(-8)*w+(18)*i+(1)*b+(3)*v+(9)*(2*(a/2))+(3)*(16*(g/16))+(10)*y) := by clear * - bad64 yn;omega
   rcases row13 with row13|row13
   ·exfalso;linarith only[row15.2,row7,row13]
   ·rcases lt_or_ge (a/2) (0) with hh1|hh1
    ·exfalso;linarith only[row9,row12.2,hh1]
    ·rcases lt_or_ge (g/16) (0) with hh2|hh2
     ·exfalso;linarith only[row11.2,row14,hh2]
     ·exfalso;linarith only[bad,row2,row3,row19,row4,row8,hh1,hh2,row13]
  ·by_contra! bad64
   have bad : 0 ≤ -1-((48)*k+(18)*r+(-5)*e+(-36)*w+(-4)*g+(103)*i+(-20)*b+(-71)*v+(4)*(4*D)+(6)*(2*(a/2))+(12)*(16*(g/16))+(31)*y) := by clear * - bad64 yn;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row9,row12.2,hh0]
   ·rcases lt_or_ge (g/16) (0) with hh1|hh1
    ·exfalso;linarith only[row11.2,row14,hh1]
    ·rcases row16 with row16|row16
     ·exfalso;linarith only[bad,row0,row9,row2,row14,row15.2,row3,row16,row17,row18.2,row19,row5,row7,row8,hh0,hh1]
     ·rcases lt_or_ge ((r-e)/2) (0) with hh3|hh3
      ·exfalso;linarith only[row24.2,row5,row6,hh3]
      ·rcases lt_or_ge (n/2) (1) with hh5|hh5
       ·exfalso;linarith only[bad,row0,row2,row14,row15.2,row3,row16,row17,row18.2,row19,row5,row8,hh0,hh1,hh5]
       ·rcases lt_or_ge g (9) with hh6|hh6
        ·exfalso;linarith only[bad,row0,row24.1,row2,row15.2,row3,row17,row19,row7,row8,hh0,hh1,hh3,hh5,hh6]
        ·rcases lt_or_ge (g/8) (2) with hh7|hh7
         ·exfalso;linarith only[row10.2,hh6,hh7]
         ·rcases lt_or_ge (n/2) (2) with hh8|hh8
          ·exfalso;linarith only[bad,row0,row10.1,row11.2,row2,row15.2,row3,row16,row17,row18.2,row19,row5,row8,hh0,hh7,hh8]
          ·exfalso;linarith only[bad,row0,row24.1,row10.1,row11.2,row2,row15.2,row3,row17,row19,row7,row8,hh0,hh3,hh7,hh8]
  ·by_contra! bad73
   have bad : 0≤ -1-((10)*k+(3)*r+(-1)*e+(-8)*w+(26)*i+(-10)*b+(-10)*v+(1)*(2*(a/2))+(3)*(16*(g/16))+(10)*y+8*M+0*Fm+0*U) := by clear * - bad73;omega
   rcases row13 with row13|row13
   ·exfalso;linarith only[row15.2,row7,row13]
   ·rcases lt_or_ge (a/2) (0) with hh1|hh1
    ·exfalso;linarith only[row9,row12.2,hh1]
    ·exfalso;linarith only[bad,row1,row14,row3,row4,row8,hh1,row13,row20,row26,row19]
  ·by_contra! bad73
   have bad : 0≤ -1-((17)*k+(10)*r+(-3)*e+(-12)*w+(-4)*g+(31)*i+(-34)*v+(4)*(4*D)+(1)*(2*(a/2))+(3)*(16*(g/16))+2*M+6*Fm+1*U) := by clear * - bad73;omega
   rcases row13 with row13|row13
   ·exfalso;linarith only[row15.2,row7,row13]
   ·rcases lt_or_ge (a/2) (0) with hh1|hh1
    ·exfalso;linarith only[row9,row12.2,hh1]
    ·rcases lt_or_ge (g/16) (0) with hh2|hh2
     ·exfalso;linarith only[row11.2,row14,hh2]
     ·rcases row16 with row16|row16
      ·exfalso;linarith only[bad,row21,row9,row2,row14,row15.2,row16,row17,row3,row18.2,row23,row8,hh1,hh2,row13,row20,row22]
      ·rcases lt_or_ge (n/2) (1) with hh6|hh6
       ·exfalso;linarith only[bad,row21,row2,row14,row15.2,row16,row17,row3,row18.2,row23,row5,row8,hh1,hh2,hh6,row20,row22]
       ·rcases lt_or_ge g (9) with hh7|hh7
        ·exfalso;linarith only[bad,row21,row0,row2,row17,row4,row6,row8,hh1,hh2,hh6,hh7,row13,row20,row22]
        ·rcases lt_or_ge (g/8) (2) with hh8|hh8
         ·exfalso;linarith only[row10.2,hh7,hh8]
         ·rcases lt_or_ge (n/2) (2) with hh9|hh9
          ·exfalso;linarith only[bad,row21,row10.1,row11.2,row2,row16,row17,row3,row18.2,row23,row8,hh1,hh8,hh9,row13,row20,row25,row22]
          ·rcases lt_or_ge (g/8) (3) with hh10|hh10
           ·exfalso;linarith only[bad,row21,row0,row10.2,row11.2,row2,row17,row4,row6,row8,hh1,hh10,hh9,row13,row20,row22]
           ·exfalso;linarith only[bad,row21,row10.1,row11.2,row2,row16,row17,row18.2,row4,row6,row8,hh1,hh10,row13,row20,row22]
  ·by_contra! bad73
   have bad : 0≤ -1-((9)*k+(4)*r+(-2)*e+(-8)*w+(17)*i+(-1)*b+(-2)*v+(5)*(2*(a/2))+(3)*(16*(g/16))+(9)*y+2*M+0*Fm+1*U) := by clear * - bad73;omega
   rcases row13 with row13|row13
   ·exfalso;linarith only[row15.2,row7,row13]
   ·rcases lt_or_ge (a/2) (0) with hh1|hh1
    ·exfalso;linarith only[row9,row12.2,hh1]
    ·rcases lt_or_ge (g/16) (0) with hh2|hh2
     ·exfalso;linarith only[row11.2,row14,hh2]
     ·exfalso;linarith only[bad,row1,row3,row4,row7,hh1,hh2,row13,row20,row25,row22,row19]
  ·by_contra! bad73
   have bad : 0≤ -1-((431)*k+(200)*r+(-52)*e+(-309)*w+(-71)*g+(911)*i+(-103)*b+(-764)*v+(71)*(4*D)+(6)*(2*(a/2))+(94)*(16*(g/16))+(155)*y+103*M+28*Fm+34*U) := by clear * - bad73;omega
   rcases row13 with row13|row13
   ·exfalso;linarith only[row15.2,row7,row13]
   ·rcases row16 with row16|row16
    ·exfalso;linarith only[bad,row21,row0,row9,row12.2,row2,row14,row15.2,row16,row17,row3,row18.2,row4,row8,row13,row20,row26,row22,row19]
    ·rcases lt_or_ge (a/2) (0) with hh2|hh2
     ·exfalso;linarith only[row9,row12.2,hh2]
     ·rcases lt_or_ge (n/2) (1) with hh3|hh3
      ·exfalso;linarith only[bad,row21,row0,row2,row14,row15.2,row16,row17,row3,row18.2,row5,row8,hh2,hh3,row20,row26,row22,row19]
      ·exfalso;linarith only[bad,row21,row0,row1,row14,row17,row4,row6,row7,row8,hh2,hh3,row13,row20,row26,row22,row19]
 ·have row0 : 0≤ i := by clear * - ii;omega
  have row1 : 0≤ i-b := by clear * - bi;omega
  have row2 : 0≤ b := by clear * - bn;omega
  have row3 : 0≤ v := by clear * - vn;omega
  have row4 : 0≤ 1-i-v := by clear * - iv;omega
  have row5 : 0≤ e := by clear * - en;omega
  have row6 : 0≤ 1-e := by clear * - eu;omega
  have row7 : 0≤ 2*k-w-4*v+3*i-b := by clear * - so;omega
  have row8 : 0≤ a := by clear * - an;omega
  have row9 : 0≤ z := by omega
  have row10 : 0≤ r-e-2*((r-e)/2) ∧ 0≤ -(r-e-2*((r-e)/2)) := by clear * - er;omega
  have row11 : 0≤ g-8*(g/8) ∧ 0≤ -(g-8*(g/8)) := by omega
  have row12 : 0≤ g-16*(g/16) ∧ 0≤ 15+16*(g/16)-g := by omega
  have row13 : 0≤ a-2*(a/2) ∧ 0≤ 1+2*(a/2)-a := by omega
  have row14 : 0≤ 4*u-z-k+r-w ∧ 0≤ -(4*u-z-k+r-w) := by omega
  have row15 : 0≤ D+u-2*(u/2) := by omega
  have row16 : 0≤ u-2*(u/2) ∧ 0≤ 1-u+2*(u/2) := by omega
  have row17 : 0≤ D+1 := by omega
  have row18 : 0≤ w-r-i-1 ∨ 0≤ 2*k-w-4*v+3*i+r+i-w-e := by clear * - so er bi bn iv eu ii en vn;omega
  have row19 : 0≤ -v ∨ 0≤ a-1 ∧ 0≤ 1-a := by clear * - atThree iv ii;omega
  have row20 : 0≤ g-8 := by omega
  have row21 : 0≤ z ∧ 0≤ -(z) := by omega
  have row22 : 0≤ -v ∨ 0≤ e-1 := by omega
  have row23 : 0≤ e-i := by clear * - ii69 ge;omega
  have row24 : 0≤ g-16 ∨ 0≤ 7-r ∨ 0≤ r+4+i-w := by clear * - ww69 ge gd;omega
  have row25 : 0≤ w-2*g-a+r ∧ 0≤ -(w-2*g-a+r) := by omega
  have row26 : 0≤ 2*r+i-4*v-w := by omega
  have row27 : 0≤ 4*g+4*r-2*e+5*i+2-5*w := by omega
  have row28 : 0≤ y := yn
  have row29 : 0≤ -e ∨ 0≤ -a ∨ 0≤ i-1 ∨ 0≤ v-1 ∨ 0≤ y-1 := by clear * - ex ge eu ii vn;omega
  have row30 : 0≤ M := by omega
  have row31 : 0≤ Fm := fn
  have row32 : 0≤ U := nu72
  have row33 : 0≤ i-1 ∨ 0≤ -i-1 ∨ 0≤ b-1 ∨ 0≤ -b-1 ∨ 0≤ v-1 ∨ 0≤ -v-1 ∨ 0≤ -e ∨ 0≤ e-2 ∨ 0≤ 6-k ∨ 0≤ k-8 ∨ 0≤ 6-r ∨ 0≤ r-8 ∨ 0≤ 11-w ∨ 0≤ w-13 ∨ 0≤ 7-g ∨ 0≤ g-9 ∨ 0≤ 2-a ∨ 0≤ a-4 ∨ 0≤ Fm-1 := by clear * - five;have:=five.get;omega
  have row34 : 0≤ i-1 ∨ 0≤ -i-1 ∨ 0≤ b-1 ∨ 0≤ -b-1 ∨ 0≤ v-1 ∨ 0≤ -v-1 ∨ 0≤ -e-1 ∨ 0≤ e-1 ∨ 0≤ 6-k ∨ 0≤ k-8 ∨ 0≤ 5-r ∨ 0≤ r-7 ∨ 0≤ 10-w ∨ 0≤ w-12 ∨ 0≤ 7-g ∨ 0≤ g-9 ∨ 0≤ -a ∨ 0≤ a-2 ∨ 0≤ U-1 := by clear * - out;have:=out.get;omega
  have row35 : 0≤ -b ∨ 0≤ b-2 ∨ 0≤ 5-k ∨ 0≤ k-7 ∨ 0≤ 6-r ∨ 0≤ r-8 ∨ 0≤ 12-w ∨ 0≤ w-14 ∨ 0≤ 7-g ∨ 0≤ g-9 ∨ 0≤ 3-a ∨ 0≤ a-5 ∨ 0≤ M-1 := by clear * - spot;have:=spot.get;omega
  have row36 : 0≤ 8-g+16*(g/16) := by omega
  have row37 : 0≤ 8-g ∨ 0≤ g-16 := by omega
  have row38 : 0≤ 8-g ∨ 0≤ g-3*(g-16*(g/16)) := by omega
  have row39 : 0≤ -i ∨ 0≤ i-1 := by omega
  refine ⟨?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ , ?_ ⟩
  ·by_contra! bad64
   have bad : 0 ≤ -1-((67)*k+(31)*r+(-9)*e+(-48)*w+(-11)*g+(142)*i+(-16)*b+(-119)*v+(11)*(4*D)+(1)*(2*(a/2))+(16)*(16*(g/16))+(25)*y+16*M+29*Fm+5*U) := by clear * - bad64 yn mpos fn nu72;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row13.2,hh0]
   ·rcases lt_or_ge (g/16) (0) with hh1|hh1
    ·exfalso;linarith only[row12.2,row20,hh1]
    ·rcases lt_or_ge ((r-e)/2) (3) with hh2|hh2
     ·rcases lt_or_ge u (3) with hh3|hh3
      ·exfalso;linarith only[row8,row9,row10.2,row14.1,row2,row20,row25.1,row3,row4,row6,row7,hh2,hh3]
      ·exfalso;linarith only[bad,row31,row1,row8,row10.2,row14.2,row17,row20,row21.2,row25.1,row26,row3,row28,row6,hh0,hh1,hh2,hh3,row30,row32]
     ·rcases row18 with row18|row18
      ·rcases lt_or_ge w (9) with hh4|hh4
       ·exfalso;linarith only[row0,row8,row20,row25.1,hh4,row18]
       ·rcases lt_or_ge (u/2) (1) with hh5|hh5
        ·exfalso;linarith only[row9,row14.1,row16.2,row2,row3,row4,row7,hh4,hh5,row18]
        ·rcases row19 with row19|row19
         ·rcases lt_or_ge w (10) with hh7|hh7
          ·exfalso;linarith only[bad,row31,row0,row1,row8,row10.1,row14.2,row15,row16.1,row20,row21.2,row25.1,row28,hh0,hh1,hh2,hh5,hh7,row30,row19,row32]
          ·rcases lt_or_ge ((r-e)/2) (4) with hh8|hh8
           ·rcases lt_or_ge (g/8) (2) with hh9|hh9
            ·rcases lt_or_ge k (5) with hh10|hh10
             ·exfalso;linarith only[bad,row31,row10.1,row11.2,row13.2,row14.2,row15,row16.1,row2,row21.2,row25.2,row3,row28,row7,hh1,hh10,hh2,hh5,hh9,row30,row23,row32]
             ·rcases lt_or_ge i (1) with hh11|hh11
              ·rcases lt_or_ge k (8) with hh12|hh12
               ·rcases lt_or_ge u (3) with hh13|hh13
                ·rcases row29 with row29|row29|row29|row29|row29
                 ·exfalso;linarith only[row9,row10.2,row14.1,row29,hh10,hh13,hh7,hh8]
                 ·exfalso;linarith only[row9,row11.2,row14.1,row25.2,row29,hh10,hh13,hh7,hh9]
                 ·exfalso;linarith only[row29,hh11]
                 ·exfalso;linarith only[row29,row19]
                 ·exfalso;linarith only[bad,row31,row0,row9,row10.1,row11.2,row14.1,row15,row2,row29,row7,hh0,hh1,hh10,hh13,hh2,hh5,hh7,hh9,row30,row32]
                ·rcases lt_or_ge k (7) with hh14|hh14
                 ·exfalso;linarith only[row10.1,row11.2,row14.2,row21.2,row27,hh11,hh13,hh14,hh2,hh9,row23]
                 ·rcases row34 with row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34
                  ·exfalso;linarith only[hh11,row34]
                  ·exfalso;linarith only[row0,row34]
                  ·exfalso;linarith only[row1,hh11,row34]
                  ·exfalso;linarith only[row2,row34]
                  ·exfalso;linarith only[row34,row19]
                  ·exfalso;linarith only[row3,row34]
                  ·exfalso;linarith only[row5,row34]
                  ·rcases row33 with row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33
                   ·exfalso;linarith only[hh11,row33]
                   ·exfalso;linarith only[row0,row33]
                   ·exfalso;linarith only[row1,hh11,row33]
                   ·exfalso;linarith only[row2,row33]
                   ·exfalso;linarith only[row33,row19]
                   ·exfalso;linarith only[row3,row33]
                   ·exfalso;linarith only[row34,row33]
                   ·exfalso;linarith only[row6,row33]
                   ·exfalso;linarith only[hh14,row33]
                   ·exfalso;linarith only[hh12,row33]
                   ·exfalso;linarith only[row10.1,hh2,row34,row33]
                   ·exfalso;linarith only[row10.2,row6,hh8,row33]
                   ·exfalso;linarith only[row10.1,row14.2,row21.2,hh12,hh13,hh2,row34,row33]
                   ·exfalso;linarith only[row10.2,row11.2,row27,row6,hh11,hh8,hh9,row33]
                   ·exfalso;linarith only[row20,row33]
                   ·exfalso;linarith only[row11.2,hh9,row33]
                   ·exfalso;linarith only[row10.1,row11.2,row14.2,row21.2,row25.2,hh12,hh13,hh2,hh9,row34,row33]
                   ·exfalso;linarith only[row10.2,row20,row25.1,row27,row6,hh11,hh8,row33]
                   ·exfalso;linarith only[bad,row0,row1,row10.2,row11.2,row13.2,row17,row25.2,row27,row28,hh1,hh14,hh8,hh9,row30,row34,row33,row19,row32]
                  ·exfalso;linarith only[hh14,row34]
                  ·exfalso;linarith only[hh12,row34]
                  ·exfalso;linarith only[row10.1,row5,hh2,row34]
                  ·rcases row33 with row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33
                   ·exfalso;linarith only[hh11,row33]
                   ·exfalso;linarith only[row0,row33]
                   ·exfalso;linarith only[row1,hh11,row33]
                   ·exfalso;linarith only[row2,row33]
                   ·exfalso;linarith only[row33,row19]
                   ·exfalso;linarith only[row3,row33]
                   ·exfalso;linarith only[row10.2,hh8,row34,row33]
                   ·exfalso;linarith only[row6,row33]
                   ·exfalso;linarith only[hh14,row33]
                   ·exfalso;linarith only[hh12,row33]
                   ·exfalso;linarith only[row34,row33]
                   ·exfalso;linarith only[row10.2,row6,hh8,row33]
                   ·exfalso;linarith only[row14.2,row21.2,hh12,hh13,row34,row33]
                   ·exfalso;linarith only[row10.2,row11.2,row27,row6,hh11,hh8,hh9,row33]
                   ·exfalso;linarith only[row20,row33]
                   ·exfalso;linarith only[row11.2,hh9,row33]
                   ·exfalso;linarith only[row11.2,row14.2,row21.2,row25.2,hh12,hh13,hh9,row34,row33]
                   ·exfalso;linarith only[row10.2,row20,row25.1,row27,row6,hh11,hh8,row33]
                   ·exfalso;linarith only[bad,row0,row1,row10.2,row11.2,row13.2,row17,row25.2,row27,row28,hh1,hh14,hh8,hh9,row30,row34,row33,row19,row32]
                  ·exfalso;linarith only[row10.1,row14.2,row21.2,row5,hh12,hh13,hh2,row34]
                  ·rcases row33 with row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33
                   ·exfalso;linarith only[hh11,row33]
                   ·exfalso;linarith only[row0,row33]
                   ·exfalso;linarith only[row1,hh11,row33]
                   ·exfalso;linarith only[row2,row33]
                   ·exfalso;linarith only[row33,row19]
                   ·exfalso;linarith only[row3,row33]
                   ·exfalso;linarith only[row10.2,row11.2,row27,hh11,hh8,hh9,row34,row33]
                   ·exfalso;linarith only[row6,row33]
                   ·exfalso;linarith only[hh14,row33]
                   ·exfalso;linarith only[hh12,row33]
                   ·exfalso;linarith only[row11.2,row27,hh11,hh9,row23,row34,row33]
                   ·exfalso;linarith only[row10.2,row6,hh8,row33]
                   ·exfalso;linarith only[row34,row33]
                   ·exfalso;linarith only[row10.2,row11.2,row27,row6,hh11,hh8,hh9,row33]
                   ·exfalso;linarith only[row20,row33]
                   ·exfalso;linarith only[row11.2,hh9,row33]
                   ·exfalso;linarith only[row10.2,row11.2,row25.2,row27,hh11,hh8,hh9,row34,row33]
                   ·exfalso;linarith only[row10.2,row20,row25.1,row27,row6,hh11,hh8,row33]
                   ·exfalso;linarith only[bad,row0,row1,row10.2,row11.2,row13.2,row17,row25.2,row27,row28,hh1,hh14,hh8,hh9,row30,row34,row33,row19,row32]
                  ·exfalso;linarith only[row20,row34]
                  ·exfalso;linarith only[row11.2,hh9,row34]
                  ·exfalso;linarith only[row10.1,row11.2,row14.2,row21.2,row25.2,row5,hh12,hh13,hh2,hh9,row34]
                  ·rcases row29 with row29|row29|row29|row29|row29
                   ·exfalso;linarith only[row10.2,row20,row25.1,row27,row29,hh11,hh8,row34]
                   ·exfalso;linarith only[row29,row34]
                   ·exfalso;linarith only[row29,hh11]
                   ·exfalso;linarith only[row29,row19]
                   ·rcases lt_or_ge (a/2) (1) with hh18|hh18
                    ·exfalso;linarith only[row13.2,hh18,row34]
                    ·rcases lt_or_ge r (7) with hh19|hh19
                     ·exfalso;linarith only[row20,row25.1,row27,hh11,hh19,row23,row34]
                     ·rcases row33 with row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33
                      ·exfalso;linarith only[hh11,row33]
                      ·exfalso;linarith only[row0,row33]
                      ·exfalso;linarith only[row1,hh11,row33]
                      ·exfalso;linarith only[row2,row33]
                      ·exfalso;linarith only[row33,row19]
                      ·exfalso;linarith only[row3,row33]
                      ·exfalso;linarith only[row10.2,hh19,hh8,row33]
                      ·exfalso;linarith only[row6,row33]
                      ·exfalso;linarith only[hh14,row33]
                      ·exfalso;linarith only[hh12,row33]
                      ·exfalso;linarith only[hh19,row33]
                      ·exfalso;linarith only[row10.2,row6,hh8,row33]
                      ·exfalso;linarith only[row14.2,row21.2,hh12,hh13,hh19,row33]
                      ·exfalso;linarith only[row10.2,row11.2,row27,row6,hh11,hh8,hh9,row33]
                      ·exfalso;linarith only[row20,row33]
                      ·exfalso;linarith only[row11.2,hh9,row33]
                      ·exfalso;linarith only[row11.2,row14.2,row21.2,row25.2,hh12,hh13,hh19,hh9,row33]
                      ·exfalso;linarith only[row10.2,row20,row25.1,row27,row6,hh11,hh8,row33]
                      ·exfalso;linarith only[bad,row0,row1,row10.2,row11.2,row17,row27,row29,hh1,hh14,hh18,hh19,hh8,hh9,row30,row33,row19,row32]
                  ·rcases lt_or_ge u (4) with hh17|hh17
                   ·rcases row29 with row29|row29|row29|row29|row29
                    ·exfalso;linarith only[bad,row31,row0,row1,row9,row10.2,row11.2,row14.1,row17,row28,row29,hh0,hh1,hh14,hh17,hh8,hh9,row30,row34,row19]
                    ·exfalso;linarith only[row10.1,row11.2,row14.2,row21.2,row25.2,row29,row5,hh12,hh13,hh2,hh9]
                    ·exfalso;linarith only[row29,hh11]
                    ·exfalso;linarith only[row29,row19]
                    ·exfalso;linarith only[bad,row31,row0,row1,row9,row10.2,row11.2,row13.2,row14.1,row17,row25.2,row27,row29,hh1,hh14,hh17,hh8,hh9,row30,row34,row19]
                   ·exfalso;linarith only[row11.2,row14.2,row21.2,row26,row3,row27,hh11,hh12,hh17,hh9,row23]
               ·exfalso;linarith only[bad,row31,row0,row1,row10.2,row11.2,row13.2,row17,row25.2,row27,row28,row5,hh1,hh12,hh8,hh9,row30,row19,row32]
              ·rcases lt_or_ge u (3) with hh12|hh12
               ·exfalso;linarith only[bad,row31,row1,row9,row10.2,row11.2,row14.1,row15,row28,row6,hh0,hh1,hh10,hh11,hh12,hh5,hh8,hh9,row30,row19,row32]
               ·rcases lt_or_ge k (7) with hh13|hh13
                ·rcases lt_or_ge (a/2) (2) with hh14|hh14
                 ·exfalso;linarith only[row10.1,row11.2,row13.2,row14.2,row21.2,row25.2,hh11,hh12,hh13,hh14,hh2,hh9,row23]
                 ·rcases row35 with row35|row35|row35|row35|row35|row35|row35|row35|row35|row35|row35|row35|row35
                  ·exfalso;linarith only[bad,row31,row10.2,row11.2,row13.1,row14.2,row17,row21.2,row25.1,row27,row28,row4,hh1,hh12,hh14,hh8,hh9,row30,row35,row19,row32]
                  ·exfalso;linarith only[row1,row3,row4,row35]
                  ·exfalso;linarith only[row11.2,row13.1,row14.2,row21.2,row25.1,row3,row27,row4,hh12,hh14,hh9,row23,row35]
                  ·exfalso;linarith only[hh13,row35]
                  ·exfalso;linarith only[row10.1,row13.1,row20,row25.1,row27,hh14,hh2,row23,row35]
                  ·exfalso;linarith only[row10.2,row6,hh8,row35]
                  ·exfalso;linarith only[row13.1,row14.2,row20,row21.2,row25.1,hh12,hh13,hh14,row35]
                  ·exfalso;linarith only[row10.2,row11.2,row3,row27,row4,row6,hh8,hh9,row35]
                  ·exfalso;linarith only[row20,row35]
                  ·exfalso;linarith only[row11.2,hh9,row35]
                  ·exfalso;linarith only[row13.1,hh14,row35]
                  ·exfalso;linarith only[row10.2,row20,row25.1,row3,row27,row4,row6,hh8,row35]
                  ·exfalso;linarith only[bad,row31,row1,row10.2,row11.2,row13.1,row14.2,row17,row21.2,row25.1,row27,row28,row4,hh1,hh12,hh14,hh8,hh9,row35,row19,row32]
                ·exfalso;linarith only[bad,row31,row1,row10.2,row11.2,row13.2,row17,row25.2,row27,row28,hh1,hh11,hh13,hh8,hh9,row30,row23,row19,row32]
            ·exfalso;linarith only[row8,row10.2,row11.1,row25.1,row3,row27,row4,row6,hh8,hh9]
           ·rcases lt_or_ge w (11) with hh9|hh9
            ·exfalso;linarith only[bad,row31,row0,row1,row8,row10.1,row14.2,row15,row16.1,row21.2,row25.1,row28,row5,hh0,hh1,hh5,hh8,hh9,row30,row19,row32]
            ·rcases lt_or_ge k (6) with hh10|hh10
             ·rcases lt_or_ge (g/8) (2) with hh11|hh11
              ·exfalso;linarith only[bad,row31,row10.1,row11.2,row13.2,row14.2,row15,row2,row21.2,row25.2,row3,row28,row7,hh1,hh10,hh11,hh5,hh8,hh9,row30,row23,row32]
              ·exfalso;linarith only[bad,row31,row8,row11.1,row12.2,row14.2,row15,row2,row21.2,row25.1,row3,row28,row4,row6,row7,hh0,hh10,hh11,hh5,row30,row32]
             ·rcases lt_or_ge u (3) with hh11|hh11
              ·exfalso;linarith only[bad,row31,row0,row8,row9,row14.1,row15,row2,row25.1,row28,row6,row7,hh0,hh1,hh10,hh11,hh5,row30,row19,row32]
              ·rcases row24 with row24|row24|row24
               ·rcases lt_or_ge (g/16) (1) with hh13|hh13
                ·exfalso;linarith only[row12.2,hh13,row24]
                ·rcases lt_or_ge w (29) with hh14|hh14
                 ·exfalso;linarith only[bad,row31,row0,row8,row2,row17,row25.1,row3,row27,row28,row6,row7,hh0,hh13,hh14,row30,row32]
                 ·rcases lt_or_ge k (15) with hh15|hh15
                  ·exfalso;linarith only[bad,row31,row8,row2,row17,row25.1,row26,row3,row28,row6,row7,hh0,hh13,hh14,hh15,row30,row32]
                  ·rcases lt_or_ge g (23) with hh16|hh16
                   ·exfalso;linarith only[bad,row31,row0,row2,row17,row26,row27,row28,row7,hh0,hh13,hh15,hh16,row30,row19,row32]
                   ·rcases lt_or_ge w (31) with hh17|hh17
                    ·exfalso;linarith only[bad,row31,row0,row8,row2,row17,row25.1,row3,row28,row6,row7,hh0,hh13,hh16,hh17,row30,row32]
                    ·rcases lt_or_ge r (16) with hh18|hh18
                     ·exfalso;linarith only[bad,row31,row1,row8,row17,row25.1,row26,row3,row28,row6,hh0,hh13,hh15,hh17,hh18,row30,row32]
                     ·rcases lt_or_ge u (8) with hh19|hh19
                      ·exfalso;linarith only[bad,row31,row0,row8,row9,row14.1,row2,row17,row25.1,row3,row28,row6,row7,hh0,hh13,hh17,hh19,row30,row32]
                      ·rcases lt_or_ge (u/2) (4) with hh20|hh20
                       ·exfalso;linarith only[row16.2,hh19,hh20]
                       ·rcases lt_or_ge g (25) with hh21|hh21
                        ·exfalso;linarith only[bad,row31,row0,row14.2,row15,row2,row21.2,row26,row3,row27,row28,row7,hh0,hh13,hh18,hh20,hh21,row30,row32]
                        ·rcases lt_or_ge (g/8) (4) with hh23|hh23
                         ·exfalso;linarith only[row11.2,hh21,hh23]
                         ·rcases lt_or_ge (g/16) (2) with hh26|hh26
                          ·exfalso;linarith only[row11.1,row12.2,hh23,hh26]
                          ·exfalso;linarith only[bad,row31,row0,row8,row12.2,row2,row17,row25.1,row26,row3,row27,row28,row7,hh0,hh26,row30,row32]
               ·exfalso;linarith only[row10.1,row5,hh8,row24]
               ·rcases lt_or_ge (g/8) (2) with hh14|hh14
                ·exfalso;linarith only[bad,row31,row0,row1,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row28,row6,row7,hh1,hh11,hh14,row30,row24,row19,row32]
                ·rcases lt_or_ge (g/16) (1) with hh15|hh15
                 ·exfalso;linarith only[row11.1,row12.2,hh14,hh15]
                 ·exfalso;linarith only[bad,row31,row0,row8,row11.1,row2,row17,row25.1,row3,row28,row6,row7,hh0,hh14,hh15,row30,row24,row32]
         ·rcases lt_or_ge w (10) with hh7|hh7
          ·exfalso;linarith only[bad,row31,row0,row14.2,row15,row2,row20,row21.2,row25.1,row28,row4,row6,row7,hh0,hh1,hh5,hh7,row30,row19.1,row32]
          ·rcases row22 with row22|row22
           ·rcases lt_or_ge ((r-e)/2) (4) with hh9|hh9
            ·rcases lt_or_ge k (8) with hh10|hh10
             ·rcases lt_or_ge w (11) with hh11|hh11
              ·rcases row29 with row29|row29|row29|row29|row29
               ·exfalso;linarith only[row10.2,row20,row25.1,row29,hh11,hh9,row19.1]
               ·exfalso;linarith only[row29,row19.1]
               ·exfalso;linarith only[bad,row31,row10.1,row13.2,row14.2,row15,row16.1,row21.2,row22,row25.1,row28,row29,row7,hh1,hh11,hh2,hh5,row30,row23,row19.1,row32]
               ·exfalso;linarith only[row22,row29]
               ·exfalso;linarith only[bad,row31,row0,row10.1,row14.2,row15,row2,row20,row21.2,row22,row25.1,row29,row7,hh0,hh1,hh11,hh2,hh5,row30,row19.1,row32]
              ·rcases lt_or_ge r (7) with hh12|hh12
               ·rcases lt_or_ge k (6) with hh13|hh13
                ·exfalso;linarith only[row10.1,row2,row3,row7,hh11,hh12,hh13,hh2,row23]
                ·rcases lt_or_ge u (3) with hh14|hh14
                 ·exfalso;linarith only[row9,row14.1,hh11,hh12,hh13,hh14]
                 ·rcases lt_or_ge g (9) with hh15|hh15
                  ·rcases row34 with row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34
                   ·exfalso;linarith only[row10.1,hh12,hh2,row23,row34]
                   ·exfalso;linarith only[row0,row34]
                   ·exfalso;linarith only[row1,row10.1,hh12,hh2,row23,row34]
                   ·exfalso;linarith only[row2,row34]
                   ·exfalso;linarith only[row22,row34]
                   ·exfalso;linarith only[row3,row34]
                   ·exfalso;linarith only[row5,row34]
                   ·exfalso;linarith only[row10.1,hh12,hh2,row34]
                   ·exfalso;linarith only[row10.1,row14.2,row21.2,row25.2,row5,hh14,hh15,hh2,row34,row19.2]
                   ·exfalso;linarith only[hh10,row34]
                   ·exfalso;linarith only[row10.1,row20,row25.1,row27,hh2,row23,row34,row19.1]
                   ·exfalso;linarith only[hh12,row34]
                   ·exfalso;linarith only[hh11,row34]
                   ·exfalso;linarith only[row10.1,row25.2,row27,hh15,hh2,row23,row34,row19.2]
                   ·exfalso;linarith only[row20,row34]
                   ·exfalso;linarith only[hh15,row34]
                   ·exfalso;linarith only[row34,row19.1]
                   ·exfalso;linarith only[row34,row19.2]
                   ·exfalso;linarith only[bad,row31,row0,row1,row10.1,row13.2,row14.2,row17,row21.2,row22,row25.2,row28,row5,hh1,hh14,hh15,hh2,row30,row34,row19.2]
                  ·exfalso;linarith only[row10.1,row25.1,row27,hh12,hh15,hh2,row23,row19.1]
               ·rcases lt_or_ge (g/8) (2) with hh13|hh13
                ·exfalso;linarith only[row11.2,row25.2,hh11,hh12,hh13,row19.2]
                ·exfalso;linarith only[row10.2,row11.1,row25.1,row3,row27,row4,row6,hh13,hh9,row19.1]
             ·rcases lt_or_ge (u/2) (2) with hh11|hh11
              ·exfalso;linarith only[bad,row31,row0,row1,row9,row10.2,row13.2,row14.1,row16.2,row17,row22,row25.1,row28,row6,hh1,hh10,hh11,hh9,row30,row19.1,row32]
              ·exfalso;linarith only[bad,row31,row1,row10.2,row13.2,row14.2,row15,row16.1,row21.2,row22,row25.1,row27,row28,row6,hh1,hh10,hh11,hh9,row30,row19.1,row32]
            ·rcases lt_or_ge g (9) with hh10|hh10
             ·exfalso;linarith only[row10.1,row25.2,row5,hh10,hh7,hh9,row19.2]
             ·rcases lt_or_ge (g/8) (2) with hh11|hh11
              ·exfalso;linarith only[row11.2,hh10,hh11]
              ·rcases lt_or_ge (g/16) (1) with hh12|hh12
               ·exfalso;linarith only[row11.1,row12.2,hh11,hh12]
               ·rcases lt_or_ge r (16) with hh13|hh13
                ·exfalso;linarith only[bad,row31,row0,row13.2,row2,row17,row25.1,row3,row27,row28,row5,row7,hh12,hh13,row30,row19.1,row32]
                ·rcases lt_or_ge ((r-e)/2) (8) with hh14|hh14
                 ·exfalso;linarith only[row10.2,row6,hh13,hh14]
                 ·rcases lt_or_ge k (16) with hh15|hh15
                  ·exfalso;linarith only[bad,row31,row10.1,row13.2,row2,row17,row25.1,row3,row28,row4,row7,hh12,hh14,hh15,row30,row23,row19.1,row32]
                  ·rcases lt_or_ge g (24) with hh16|hh16
                   ·exfalso;linarith only[bad,row31,row0,row1,row10.1,row13.2,row17,row22,row25.2,row28,hh12,hh13,hh14,hh15,hh16,row30,row19.2,row32]
                   ·rcases lt_or_ge r (17) with hh17|hh17
                    ·exfalso;linarith only[row10.1,row25.1,row27,hh14,hh16,hh17,row23,row19.1]
                    ·rcases lt_or_ge w (33) with hh18|hh18
                     ·exfalso;linarith only[bad,row31,row0,row13.2,row2,row17,row25.1,row3,row28,row6,row7,hh12,hh17,hh18,row30,row19.1,row32]
                     ·rcases lt_or_ge g (25) with hh19|hh19
                      ·exfalso;linarith only[row25.2,hh17,hh18,hh19,row19.2]
                      ·rcases lt_or_ge (g/8) (4) with hh20|hh20
                       ·exfalso;linarith only[row11.2,hh19,hh20]
                       ·rcases lt_or_ge (g/16) (2) with hh23|hh23
                        ·exfalso;linarith only[row11.1,row12.2,hh20,hh23]
                        ·exfalso;linarith only[bad,row31,row0,row12.2,row13.2,row2,row17,row25.1,row3,row27,row28,row5,row7,hh23,row30,row19.1,row32]
           ·rcases lt_or_ge ((r-e)/2) (4) with hh9|hh9
            ·rcases lt_or_ge i (1) with hh10|hh10
             ·rcases row29 with row29|row29|row29|row29|row29
              ·exfalso;linarith only[row22,row29]
              ·exfalso;linarith only[row29,row19.1]
              ·exfalso;linarith only[row29,hh10]
              ·rcases lt_or_ge u (3) with hh12|hh12
               ·exfalso;linarith only[row9,row10.2,row14.1,row2,row29,row6,row7,hh10,hh12,hh7,hh9]
               ·exfalso;linarith only[bad,row31,row0,row1,row10.2,row13.2,row14.2,row17,row21.2,row25.1,row26,row28,row29,row6,hh1,hh12,hh9,row30,row19.1,row32]
              ·rcases lt_or_ge (g/8) (2) with hh12|hh12
               ·rcases lt_or_ge u (3) with hh13|hh13
                ·exfalso;linarith only[bad,row31,row0,row9,row10.1,row13.2,row14.1,row15,row2,row22,row25.1,row3,row29,row7,hh1,hh13,hh2,hh5,row30,row19.1,row32]
                ·exfalso;linarith only[bad,row31,row0,row1,row10.1,row11.2,row13.2,row14.2,row17,row21.2,row22,row25.2,row26,row29,hh1,hh12,hh13,hh2,row30,row19.2,row32]
               ·exfalso;linarith only[row10.2,row11.1,row25.1,row27,row6,hh10,hh12,hh9,row19.1]
             ·rcases lt_or_ge (g/8) (2) with hh11|hh11
              ·exfalso;linarith only[bad,row31,row10.1,row11.2,row13.2,row14.2,row15,row16.1,row21.2,row22,row25.2,row28,row4,row7,hh1,hh10,hh11,hh2,hh5,row30,row19.2,row32]
              ·exfalso;linarith only[row10.2,row11.1,row25.1,row27,row6,hh11,hh9,row23,row19.1]
            ·rcases lt_or_ge (g/8) (2) with hh10|hh10
             ·exfalso;linarith only[row10.1,row11.2,row22,row25.2,hh10,hh7,hh9,row19.2]
             ·rcases lt_or_ge (g/16) (1) with hh11|hh11
              ·exfalso;linarith only[row11.1,row12.2,hh10,hh11]
              ·rcases lt_or_ge g (23) with hh12|hh12
               ·exfalso;linarith only[bad,row31,row0,row13.2,row2,row17,row22,row25.1,row3,row27,row28,row7,hh11,hh12,row30,row19.1,row32]
               ·rcases lt_or_ge (g/8) (3) with hh13|hh13
                ·exfalso;linarith only[row11.2,hh12,hh13]
                ·rcases lt_or_ge w (33) with hh14|hh14
                 ·exfalso;linarith only[bad,row31,row0,row11.1,row13.2,row2,row17,row25.1,row3,row28,row6,row7,hh11,hh13,hh14,row30,row19.1,row32]
                 ·rcases lt_or_ge (u/2) (4) with hh15|hh15
                  ·exfalso;linarith only[bad,row31,row0,row9,row13.2,row14.1,row16.2,row2,row17,row25.1,row3,row28,row6,row7,hh11,hh14,hh15,row30,row19.1,row32]
                  ·rcases lt_or_ge u (9) with hh16|hh16
                   ·exfalso;linarith only[bad,row31,row0,row9,row13.2,row14.1,row15,row2,row25.1,row3,row28,row6,row7,hh11,hh14,hh15,hh16,row30,row19.1,row32]
                   ·rcases lt_or_ge w (36) with hh17|hh17
                    ·exfalso;linarith only[bad,row31,row0,row1,row13.2,row14.2,row17,row21.2,row22,row25.1,row26,row27,row28,hh11,hh16,hh17,row30,row19.1,row32]
                    ·rcases lt_or_ge g (27) with hh18|hh18
                     ·exfalso;linarith only[row25.2,row3,row27,row4,hh17,hh18,row23,row19.2]
                     ·rcases lt_or_ge (g/8) (4) with hh19|hh19
                      ·exfalso;linarith only[row11.2,hh18,hh19]
                      ·rcases lt_or_ge (g/16) (2) with hh23|hh23
                       ·exfalso;linarith only[row11.1,row12.2,hh19,hh23]
                       ·exfalso;linarith only[bad,row31,row0,row12.2,row13.2,row2,row17,row22,row25.1,row3,row27,row28,row7,hh23,row30,row19.1,row32]
      ·exfalso;linarith only[bad,row31,row0,row1,row8,row17,row20,row25.1,row3,row28,row5,row7,hh0,hh1,row18,row30,row32]
  ·by_contra! bad64
   have bad : 0 ≤ -1-((29)*k+(15)*r+(-4)*e+(-19)*w+(-7)*g+(48)*i+(-53)*v+(7)*(4*D)+(4)*(2*(a/2))+(5)*(16*(g/16))) := by clear * - bad64 yn;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row13.2,hh0]
   ·rcases lt_or_ge (g/16) (0) with hh1|hh1
    ·exfalso;linarith only[row12.2,row20,hh1]
    ·rcases lt_or_ge ((r-e)/2) (3) with hh2|hh2
     ·rcases lt_or_ge u (3) with hh3|hh3
      ·exfalso;linarith only[row8,row9,row10.2,row14.1,row2,row20,row25.1,row3,row4,row6,row7,hh2,hh3]
      ·exfalso;linarith only[bad,row8,row10.2,row14.2,row17,row21.2,row25.1,row26,row3,row4,row6,hh0,hh1,hh2,hh3]
     ·rcases lt_or_ge r (8) with hh3|hh3
      ·rcases row19 with row19|row19
       ·rcases lt_or_ge (g/8) (2) with hh6|hh6
        ·rcases lt_or_ge (u/2) (1) with hh7|hh7
         ·exfalso;linarith only[row8,row9,row14.1,row16.2,row2,row20,row25.1,row3,row4,row7,hh3,hh7]
         ·rcases lt_or_ge u (3) with hh8|hh8
          ·rcases lt_or_ge r (7) with hh9|hh9
           ·exfalso;linarith only[row8,row9,row10.1,row14.1,row2,row20,row25.1,row3,row7,hh2,hh8,hh9,row23]
           ·exfalso;linarith only[bad,row9,row11.2,row14.1,row15,row2,row3,row6,row7,hh0,hh1,hh6,hh7,hh8,hh9]
          ·rcases lt_or_ge w (12) with hh9|hh9
           ·exfalso;linarith only[bad,row0,row10.1,row11.2,row14.2,row17,row21.2,row5,hh0,hh1,hh2,hh6,hh8,hh9,row19]
           ·rcases lt_or_ge r (7) with hh10|hh10
            ·exfalso;linarith only[row10.1,row11.2,row27,hh10,hh2,hh6,hh9,row23]
            ·rcases lt_or_ge ((r-e)/2) (4) with hh11|hh11
             ·exfalso;linarith only[bad,row0,row10.2,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row27,hh1,hh10,hh11,hh6,hh8,row19]
             ·exfalso;linarith only[row10.1,row5,hh11,hh3]
        ·exfalso;linarith only[row8,row11.1,row25.1,row27,row3,row4,hh3,hh6,row23]
       ·rcases lt_or_ge (u/2) (1) with hh6|hh6
        ·exfalso;linarith only[row9,row14.1,row16.2,row2,row20,row25.1,row3,row4,row7,hh3,hh6,row19.1]
        ·rcases row22 with row22|row22
         ·rcases lt_or_ge w (11) with hh10|hh10
          ·exfalso;linarith only[bad,row0,row10.1,row14.2,row15,row2,row20,row21.2,row22,row25.1,row7,hh0,hh1,hh10,hh2,hh6,row19.1]
          ·rcases lt_or_ge k (6) with hh11|hh11
           ·rcases lt_or_ge i (1) with hh12|hh12
            ·exfalso;linarith only[row2,row3,row7,hh10,hh11,hh12]
            ·rcases lt_or_ge (g/8) (2) with hh13|hh13
             ·exfalso;linarith only[row10.1,row11.2,row25.2,hh10,hh12,hh13,hh2,row23,row19.2]
             ·exfalso;linarith only[row11.1,row25.1,row27,row3,row4,hh13,hh3,row23,row19.1]
           ·rcases lt_or_ge u (3) with hh12|hh12
            ·exfalso;linarith only[row9,row14.1,hh10,hh11,hh12,hh3]
            ·rcases lt_or_ge (g/8) (2) with hh13|hh13
             ·exfalso;linarith only[bad,row0,row10.1,row11.2,row13.2,row14.2,row17,row21.2,row22,row25.2,row5,hh1,hh12,hh13,hh2,row19.2]
             ·exfalso;linarith only[row11.1,row25.1,row27,row3,row4,hh13,hh3,row23,row19.1]
         ·rcases lt_or_ge (g/8) (2) with hh10|hh10
          ·rcases lt_or_ge u (3) with hh11|hh11
           ·exfalso;linarith only[bad,row9,row10.1,row11.2,row14.1,row15,row2,row22,row3,row7,hh0,hh1,hh10,hh11,hh2,hh6]
           ·exfalso;linarith only[bad,row0,row10.1,row11.2,row13.2,row14.2,row17,row21.2,row22,row25.2,row26,hh1,hh10,hh11,hh2,row19.2]
          ·exfalso;linarith only[row11.1,row25.1,row27,row3,row4,hh10,hh3,row23,row19.1]
      ·rcases lt_or_ge w (9) with hh4|hh4
       ·rcases lt_or_ge ((r-e)/2) (4) with hh5|hh5
        ·exfalso;linarith only[row10.2,row6,hh3,hh5]
        ·exfalso;linarith only[bad,row0,row8,row10.1,row2,row17,row25.1,row3,row7,hh0,hh1,hh3,hh4,hh5]
       ·rcases lt_or_ge u (2) with hh5|hh5
        ·rcases lt_or_ge ((r-e)/2) (4) with hh6|hh6
         ·exfalso;linarith only[row10.2,row6,hh3,hh6]
         ·rcases lt_or_ge k (4) with hh7|hh7
          ·exfalso;linarith only[bad,row8,row10.1,row2,row17,row25.1,row3,row4,row7,hh0,hh1,hh6,hh7,row23]
          ·exfalso;linarith only[bad,row8,row9,row10.1,row14.1,row2,row17,row25.1,row3,row7,hh0,hh1,hh4,hh5,hh6,hh7]
        ·rcases lt_or_ge (u/2) (1) with hh6|hh6
         ·exfalso;linarith only[row16.2,hh5,hh6]
         ·rcases lt_or_ge u (3) with hh7|hh7
          ·exfalso;linarith only[bad,row8,row9,row14.1,row15,row2,row25.1,row3,row4,row6,row7,hh0,hh1,hh3,hh6,hh7]
          ·rcases row24 with row24|row24|row24
           ·rcases lt_or_ge (g/16) (1) with hh9|hh9
            ·exfalso;linarith only[row12.2,hh9,row24]
            ·rcases lt_or_ge r (11) with hh10|hh10
             ·exfalso;linarith only[row8,row25.1,row26,row3,row4,hh10,row24]
             ·rcases lt_or_ge g (17) with hh11|hh11
              ·exfalso;linarith only[bad,row2,row17,row27,row3,row6,row7,hh0,hh10,hh11,hh9]
              ·rcases lt_or_ge (g/8) (3) with hh13|hh13
               ·exfalso;linarith only[row11.2,hh11,hh13]
               ·rcases lt_or_ge ((r-e)/2) (8) with hh14|hh14
                ·exfalso;linarith only[row8,row10.2,row11.1,row25.1,row26,row3,row4,row6,hh13,hh14]
                ·rcases lt_or_ge k (15) with hh15|hh15
                 ·exfalso;linarith only[bad,row8,row10.1,row2,row17,row25.1,row3,row4,row7,hh0,hh14,hh15,hh9,row23]
                 ·rcases lt_or_ge u (8) with hh16|hh16
                  ·exfalso;linarith only[bad,row8,row9,row11.1,row14.1,row2,row17,row25.1,row3,row6,row7,hh0,hh13,hh15,hh16,hh9]
                  ·rcases lt_or_ge (u/2) (4) with hh17|hh17
                   ·exfalso;linarith only[row16.2,hh16,hh17]
                   ·rcases lt_or_ge g (25) with hh18|hh18
                    ·exfalso;linarith only[bad,row10.1,row14.2,row15,row2,row21.2,row26,row27,row3,row7,hh0,hh14,hh17,hh18,hh9]
                    ·rcases lt_or_ge (g/8) (4) with hh19|hh19
                     ·exfalso;linarith only[row11.2,hh18,hh19]
                     ·rcases lt_or_ge (g/16) (2) with hh20|hh20
                      ·exfalso;linarith only[row11.1,row12.2,hh19,hh20]
                      ·rcases lt_or_ge g (43) with hh21|hh21
                       ·exfalso;linarith only[bad,row8,row2,row17,row25.1,row26,row3,row4,row6,row7,hh0,hh20,hh21]
                       ·rcases lt_or_ge (g/8) (6) with hh22|hh22
                        ·exfalso;linarith only[row11.2,hh21,hh22]
                        ·rcases lt_or_ge (g/16) (3) with hh23|hh23
                         ·exfalso;linarith only[row11.1,row12.2,hh22,hh23]
                         ·exfalso;linarith only[bad,row8,row12.2,row2,row17,row25.1,row26,row3,row4,row6,row7,hh0,hh23]
           ·exfalso;linarith only[hh3,row24]
           ·rcases row19 with row19|row19
            ·rcases lt_or_ge w (15) with hh10|hh10
             ·exfalso;linarith only[bad,row0,row8,row14.2,row17,row21.2,row25.1,row6,hh0,hh1,hh10,hh7,row24,row19]
             ·rcases lt_or_ge ((r-e)/2) (5) with hh11|hh11
              ·exfalso;linarith only[row10.2,row3,row4,row6,hh10,hh11,row24]
              ·rcases lt_or_ge r (11) with hh12|hh12
               ·exfalso;linarith only[row10.1,hh10,hh11,hh12,row23,row24]
               ·rcases lt_or_ge (g/8) (2) with hh13|hh13
                ·exfalso;linarith only[bad,row0,row11.2,row13.2,row2,row17,row25.2,row3,row6,row7,hh1,hh12,hh13,row24]
                ·rcases lt_or_ge (g/16) (1) with hh14|hh14
                 ·exfalso;linarith only[row11.1,row12.2,hh13,hh14]
                 ·exfalso;linarith only[bad,row8,row2,row17,row25.1,row3,row4,row6,row7,hh0,hh12,hh14,row24]
            ·rcases lt_or_ge g (10) with hh10|hh10
             ·exfalso;linarith only[bad,row0,row13.2,row14.2,row17,row21.2,row25.2,row4,row6,hh1,hh10,hh3,hh7,row19.2]
             ·rcases lt_or_ge (g/8) (2) with hh11|hh11
              ·exfalso;linarith only[row11.2,hh10,hh11]
              ·rcases lt_or_ge ((r-e)/2) (7) with hh12|hh12
               ·exfalso;linarith only[row10.2,row11.1,row25.1,row3,row4,row6,hh11,hh12,row24,row19.1]
               ·rcases lt_or_ge u (4) with hh13|hh13
                ·exfalso;linarith only[bad,row9,row10.1,row11.1,row12.2,row14.1,row2,row17,row25.1,row3,row7,hh0,hh11,hh12,hh13,row23,row19.1]
                ·exfalso;linarith only[bad,row0,row10.1,row12.2,row14.2,row2,row17,row21.2,row25.1,row4,row7,hh0,hh12,hh13,row24,row19.1]
  ·by_contra! bad64
   have bad : 0 ≤ -1-((10)*k+(3)*r+(-1)*e+(-8)*w+(18)*i+(1)*b+(3)*v+(9)*(2*(a/2))+(3)*(16*(g/16))+(10)*y) := by clear * - bad64 yn;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row13.2,hh0]
   ·rcases lt_or_ge (g/16) (0) with hh1|hh1
    ·exfalso;linarith only[row12.2,row20,hh1]
    ·rcases row18 with row18|row18
     ·rcases lt_or_ge w (9) with hh3|hh3
      ·exfalso;linarith only[row0,row8,row20,row25.1,hh3,row18]
      ·rcases lt_or_ge (u/2) (1) with hh4|hh4
       ·exfalso;linarith only[row9,row14.1,row16.2,row2,row3,row4,row7,hh3,hh4,row18]
       ·rcases lt_or_ge w (10) with hh5|hh5
        ·exfalso;linarith only[bad,row0,row8,row14.2,row16.1,row2,row20,row21.2,row25.1,row3,row28,row6,hh0,hh1,hh4,hh5]
        ·rcases lt_or_ge ((r-e)/2) (3) with hh6|hh6
         ·rcases lt_or_ge u (3) with hh7|hh7
          ·exfalso;linarith only[row8,row9,row10.2,row14.1,row2,row20,row25.1,row3,row4,row6,row7,hh6,hh7]
          ·exfalso;linarith only[bad,row10.2,row14.2,row2,row21.2,row26,row3,row28,row6,hh0,hh1,hh6,hh7]
         ·rcases lt_or_ge k (5) with hh7|hh7
          ·rcases lt_or_ge (g/8) (2) with hh8|hh8
           ·rcases lt_or_ge (a/2) (1) with hh9|hh9
            ·exfalso;linarith only[row10.1,row11.2,row13.2,row14.2,row16.1,row2,row21.2,row25.2,row3,row7,hh4,hh6,hh7,hh8,hh9,row23]
            ·exfalso;linarith only[bad,row10.1,row2,row3,row28,row4,row7,hh1,hh6,hh7,hh9,row23]
           ·exfalso;linarith only[row8,row11.1,row2,row25.1,row3,row4,row7,hh7,hh8,row18]
          ·rcases lt_or_ge u (3) with hh8|hh8
           ·rcases lt_or_ge (g/8) (2) with hh9|hh9
            ·rcases row29 with row29|row29|row29|row29|row29
             ·rcases lt_or_ge ((r-e)/2) (4) with hh11|hh11
              ·exfalso;linarith only[row9,row10.2,row14.1,row29,hh11,hh5,hh7,hh8]
              ·exfalso;linarith only[bad,row0,row10.1,row11.2,row13.2,row14.2,row16.1,row2,row21.2,row25.2,row3,row28,row5,row7,hh1,hh11,hh4,hh9]
             ·exfalso;linarith only[row9,row11.2,row14.1,row25.2,row29,hh5,hh7,hh8,hh9]
             ·exfalso;linarith only[bad,row9,row11.2,row13.2,row14.1,row2,row25.2,row3,row28,row29,row6,hh0,hh1,hh7,hh8,hh9]
             ·exfalso;linarith only[bad,row9,row14.1,row2,row28,row29,row4,row6,row7,hh0,hh1,hh5,hh8]
             ·exfalso;linarith only[bad,row9,row10.1,row14.1,row2,row3,row29,row7,hh0,hh1,hh6,hh8]
            ·exfalso;linarith only[row8,row9,row11.1,row14.1,row2,row25.1,row3,row4,row7,hh8,hh9,row18]
           ·rcases lt_or_ge (u/2) (2) with hh9|hh9
            ·rcases lt_or_ge (g/8) (2) with hh10|hh10
             ·rcases lt_or_ge k (7) with hh11|hh11
              ·exfalso;linarith only[bad,row10.1,row11.2,row13.2,row14.2,row2,row21.2,row25.2,row3,row27,row28,hh1,hh10,hh11,hh6,hh8,row23]
              ·exfalso;linarith only[bad,row0,row9,row10.1,row11.2,row13.2,row14.1,row16.2,row2,row25.2,row3,row28,hh0,hh1,hh10,hh11,hh6,hh9]
             ·rcases lt_or_ge (g/16) (1) with hh11|hh11
              ·exfalso;linarith only[row11.1,row12.2,hh10,hh11]
              ·exfalso;linarith only[bad,row8,row9,row11.1,row14.1,row16.2,row2,row25.1,row3,row28,row4,row6,row7,hh0,hh10,hh11,hh9]
            ·rcases lt_or_ge (g/8) (2) with hh10|hh10
             ·exfalso;linarith only[bad,row0,row11.2,row13.2,row14.2,row16.1,row2,row21.2,row25.2,row3,row27,row28,row5,hh0,hh1,hh10,hh9]
             ·rcases lt_or_ge (g/16) (1) with hh11|hh11
              ·exfalso;linarith only[row11.1,row12.2,hh10,hh11]
              ·rcases lt_or_ge g (25) with hh12|hh12
               ·rcases lt_or_ge ((r-e)/2) (8) with hh13|hh13
                ·exfalso;linarith only[bad,row10.2,row2,row26,row3,row28,row6,row7,hh0,hh11,hh13]
                ·rcases lt_or_ge r (17) with hh14|hh14
                 ·exfalso;linarith only[bad,row10.1,row2,row26,row3,row28,row7,hh0,hh11,hh13,hh14]
                 ·exfalso;linarith only[bad,row0,row13.2,row2,row25.2,row3,row28,row6,row7,hh0,hh11,hh12,hh14]
               ·rcases lt_or_ge (g/8) (4) with hh13|hh13
                ·exfalso;linarith only[row11.2,hh12,hh13]
                ·rcases lt_or_ge (g/16) (2) with hh15|hh15
                 ·exfalso;linarith only[row11.1,row12.2,hh13,hh15]
                 ·exfalso;linarith only[bad,row12.2,row2,row26,row3,row27,row28,row7,hh0,hh15]
     ·exfalso;linarith only[bad,row2,row3,row28,row5,row7,hh0,hh1,row18]
  ·by_contra! bad64
   have bad : 0 ≤ -1-((48)*k+(18)*r+(-5)*e+(-36)*w+(-4)*g+(103)*i+(-20)*b+(-71)*v+(4)*(4*D)+(6)*(2*(a/2))+(12)*(16*(g/16))+(31)*y) := by clear * - bad64 yn;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row13.2,hh0]
   ·rcases lt_or_ge (g/16) (0) with hh1|hh1
    ·exfalso;linarith only[row12.2,row20,hh1]
    ·rcases lt_or_ge ((r-e)/2) (3) with hh2|hh2
     ·rcases lt_or_ge u (3) with hh3|hh3
      ·exfalso;linarith only[row8,row9,row10.2,row14.1,row2,row20,row25.1,row3,row4,row6,row7,hh2,hh3]
      ·exfalso;linarith only[bad,row1,row8,row10.2,row14.2,row17,row21.2,row25.1,row26,row3,row28,row4,row6,hh0,hh1,hh2,hh3]
     ·rcases lt_or_ge r (8) with hh3|hh3
      ·rcases lt_or_ge u (2) with hh4|hh4
       ·exfalso;linarith only[row8,row9,row14.1,row2,row20,row25.1,row3,row4,row7,hh3,hh4]
       ·rcases lt_or_ge (u/2) (1) with hh5|hh5
        ·exfalso;linarith only[row16.2,hh4,hh5]
        ·rcases lt_or_ge ((r-e)/2) (4) with hh6|hh6
         ·rcases lt_or_ge w (10) with hh7|hh7
          ·exfalso;linarith only[bad,row0,row1,row8,row10.1,row14.2,row15,row20,row21.2,row25.1,row28,row7,hh0,hh1,hh2,hh4,hh5,hh7]
          ·rcases lt_or_ge (g/8) (2) with hh8|hh8
           ·rcases lt_or_ge k (5) with hh9|hh9
            ·rcases lt_or_ge (a/2) (1) with hh10|hh10
             ·exfalso;linarith only[row10.1,row11.2,row13.2,row14.2,row2,row21.2,row25.2,row3,row7,hh10,hh2,hh4,hh8,hh9,row23]
             ·exfalso;linarith only[bad,row10.1,row13.1,row14.2,row15,row2,row21.2,row25.1,row3,row28,row4,row7,hh1,hh10,hh2,hh5,hh9,row23]
            ·rcases row19 with row19|row19
             ·rcases lt_or_ge u (3) with hh14|hh14
              ·rcases row29 with row29|row29|row29|row29|row29
               ·exfalso;linarith only[row9,row10.2,row14.1,row29,hh14,hh6,hh7,hh9]
               ·exfalso;linarith only[row9,row11.2,row14.1,row25.2,row29,hh14,hh7,hh8,hh9]
               ·exfalso;linarith only[bad,row1,row9,row11.2,row14.1,row15,row28,row29,row6,hh0,hh1,hh14,hh3,hh5,hh8,hh9,row19]
               ·exfalso;linarith only[row29,row19]
               ·exfalso;linarith only[bad,row0,row9,row10.1,row11.2,row14.1,row15,row2,row3,row29,row7,hh0,hh1,hh14,hh2,hh5,hh8,hh9]
              ·rcases lt_or_ge w (12) with hh15|hh15
               ·exfalso;linarith only[bad,row0,row1,row10.1,row11.2,row14.2,row17,row21.2,row28,row5,hh0,hh1,hh14,hh15,hh2,hh8,row19]
               ·rcases lt_or_ge r (7) with hh16|hh16
                ·exfalso;linarith only[row10.1,row11.2,row27,hh15,hh16,hh2,hh8,row23]
                ·rcases row29 with row29|row29|row29|row29|row29
                 ·exfalso;linarith only[row10.2,row29,hh16,hh6]
                 ·exfalso;linarith only[row11.2,row25.2,row29,hh15,hh16,hh8]
                 ·rcases lt_or_ge (a/2) (2) with hh18|hh18
                  ·exfalso;linarith only[bad,row1,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row28,row29,row6,hh1,hh14,hh16,hh18,hh8,row19]
                  ·exfalso;linarith only[bad,row1,row13.1,row14.2,row17,row21.2,row25.1,row27,row28,row4,hh1,hh14,hh18,hh3,row23,row19]
                 ·exfalso;linarith only[row29,row19]
                 ·exfalso;linarith only[bad,row0,row1,row10.2,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row27,row29,hh1,hh14,hh16,hh6,hh8,row19]
             ·rcases lt_or_ge i (1) with hh11|hh11
              ·rcases lt_or_ge k (6) with hh12|hh12
               ·rcases row29 with row29|row29|row29|row29|row29
                ·exfalso;linarith only[row10.2,row2,row20,row25.1,row3,row29,row7,hh11,hh12,hh6,row19.1]
                ·exfalso;linarith only[row29,row19.1]
                ·exfalso;linarith only[row29,hh11]
                ·exfalso;linarith only[row2,row29,row7,hh11,hh12,hh7]
                ·exfalso;linarith only[bad,row10.1,row14.2,row15,row2,row20,row21.2,row25.1,row3,row29,row7,hh0,hh1,hh11,hh12,hh2,hh5,row19.1]
               ·rcases lt_or_ge u (3) with hh13|hh13
                ·exfalso;linarith only[row9,row14.1,hh12,hh13,hh3,hh7]
                ·rcases row22 with row22|row22
                 ·exfalso;linarith only[bad,row0,row1,row10.1,row11.2,row13.2,row14.2,row17,row21.2,row22,row25.2,row28,row5,hh1,hh13,hh2,hh8,row19.2]
                 ·exfalso;linarith only[bad,row0,row1,row10.1,row11.2,row13.2,row14.2,row17,row21.2,row22,row25.2,row26,row28,hh1,hh13,hh2,hh8,row19.2]
              ·exfalso;linarith only[bad,row1,row10.1,row11.2,row13.2,row14.2,row15,row21.2,row25.2,row28,row4,hh1,hh11,hh2,hh5,hh8,hh9,row23,row19.2]
           ·exfalso;linarith only[row8,row11.1,row25.1,row27,row3,row4,hh3,hh8,row23]
         ·exfalso;linarith only[row10.1,row5,hh3,hh6]
      ·rcases lt_or_ge ((r-e)/2) (4) with hh4|hh4
       ·exfalso;linarith only[row10.2,row6,hh3,hh4]
       ·rcases lt_or_ge k (5) with hh5|hh5
        ·exfalso;linarith only[bad,row8,row10.1,row2,row17,row25.1,row3,row28,row7,hh0,hh1,hh4,hh5,row23]
        ·rcases lt_or_ge u (2) with hh6|hh6
         ·exfalso;linarith only[bad,row0,row8,row9,row14.1,row2,row17,row25.1,row3,row28,row6,row7,hh0,hh1,hh5,hh6]
         ·rcases lt_or_ge (u/2) (1) with hh7|hh7
          ·exfalso;linarith only[row16.2,hh6,hh7]
          ·rcases lt_or_ge w (11) with hh8|hh8
           ·exfalso;linarith only[bad,row0,row1,row8,row10.1,row14.2,row15,row21.2,row25.1,row28,row7,hh0,hh1,hh3,hh4,hh6,hh7,hh8]
           ·rcases lt_or_ge k (6) with hh9|hh9
            ·rcases lt_or_ge (g/8) (2) with hh10|hh10
             ·exfalso;linarith only[bad,row10.1,row11.2,row13.2,row14.2,row15,row2,row21.2,row25.2,row3,row28,row7,hh1,hh10,hh4,hh6,hh7,hh9,row23]
             ·exfalso;linarith only[bad,row8,row11.1,row12.2,row14.2,row15,row2,row21.2,row25.1,row3,row28,row4,row6,row7,hh0,hh10,hh7,hh9]
            ·rcases lt_or_ge g (10) with hh10|hh10
             ·rcases lt_or_ge (g/8) (2) with hh11|hh11
              ·rcases lt_or_ge u (3) with hh12|hh12
               ·exfalso;linarith only[bad,row0,row1,row9,row10.1,row11.2,row13.2,row14.1,row15,row25.2,row28,row7,hh1,hh11,hh12,hh4,hh7,hh8,hh9]
               ·rcases row24 with row24|row24|row24
                ·exfalso;linarith only[hh10,row24]
                ·exfalso;linarith only[hh3,row24]
                ·rcases row19 with row19|row19
                 ·exfalso;linarith only[bad,row0,row1,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row28,row6,row7,hh1,hh11,hh12,row24,row19]
                 ·exfalso;linarith only[row11.2,row25.2,hh11,hh3,hh8,row19.2]
              ·exfalso;linarith only[row11.1,hh10,hh11]
             ·rcases lt_or_ge (g/8) (2) with hh11|hh11
              ·exfalso;linarith only[row11.2,hh10,hh11]
              ·rcases lt_or_ge (g/16) (1) with hh12|hh12
               ·exfalso;linarith only[row11.1,row12.2,hh11,hh12]
               ·rcases lt_or_ge k (15) with hh13|hh13
                ·exfalso;linarith only[bad,row8,row2,row17,row25.1,row26,row27,row3,row28,row7,hh0,hh12,hh13]
                ·rcases lt_or_ge w (30) with hh14|hh14
                 ·exfalso;linarith only[bad,row0,row1,row8,row17,row25.1,row26,row28,row6,row7,hh0,hh12,hh13,hh14]
                 ·rcases lt_or_ge (g/8) (3) with hh15|hh15
                  ·exfalso;linarith only[bad,row0,row1,row11.2,row13.2,row17,row25.2,row27,row28,row5,row7,hh12,hh13,hh14,hh15]
                  ·rcases lt_or_ge ((r-e)/2) (8) with hh16|hh16
                   ·exfalso;linarith only[bad,row1,row8,row10.2,row11.1,row17,row25.1,row26,row3,row28,row6,hh0,hh12,hh13,hh15,hh16]
                   ·rcases lt_or_ge (u/2) (4) with hh17|hh17
                    ·exfalso;linarith only[bad,row0,row8,row9,row10.1,row11.1,row14.1,row16.2,row2,row17,row25.1,row3,row28,row7,hh0,hh12,hh15,hh16,hh17]
                    ·rcases lt_or_ge w (33) with hh18|hh18
                     ·exfalso;linarith only[bad,row0,row8,row10.1,row14.2,row15,row2,row21.2,row25.1,row26,row3,row28,row7,hh0,hh12,hh16,hh17,hh18]
                     ·rcases lt_or_ge u (9) with hh20|hh20
                      ·exfalso;linarith only[bad,row0,row8,row9,row14.1,row15,row2,row25.1,row3,row28,row6,row7,hh0,hh12,hh17,hh18,hh20]
                      ·rcases lt_or_ge r (18) with hh21|hh21
                       ·exfalso;linarith only[bad,row1,row8,row14.2,row17,row21.2,row25.1,row26,row3,row28,row4,row6,hh0,hh12,hh20,hh21]
                       ·rcases lt_or_ge w (36) with hh22|hh22
                        ·exfalso;linarith only[bad,row0,row1,row8,row14.2,row17,row21.2,row25.1,row26,row28,row6,hh0,hh12,hh20,hh21,hh22]
                        ·rcases lt_or_ge (g/8) (4) with hh23|hh23
                         ·exfalso;linarith only[bad,row0,row1,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row27,row28,row5,row7,hh12,hh20,hh22,hh23]
                         ·rcases lt_or_ge (g/16) (2) with hh24|hh24
                          ·exfalso;linarith only[row11.1,row12.2,hh23,hh24]
                          ·rcases lt_or_ge k (31) with hh25|hh25
                           ·exfalso;linarith only[bad,row8,row2,row17,row25.1,row26,row27,row3,row28,row7,hh0,hh24,hh25]
                           ·rcases lt_or_ge (u/2) (8) with hh26|hh26
                            ·exfalso;linarith only[bad,row0,row1,row9,row12.2,row13.2,row14.1,row16.2,row17,row25.2,row28,row6,row7,hh0,hh24,hh25,hh26]
                            ·exfalso;linarith only[bad,row0,row8,row12.2,row14.2,row15,row2,row17,row21.2,row25.1,row26,row27,row3,row28,row7,hh0,hh26]
  ·by_contra! bad73
   have bad : 0≤ -1-((10)*k+(3)*r+(-1)*e+(-8)*w+(26)*i+(-10)*b+(-10)*v+(1)*(2*(a/2))+(3)*(16*(g/16))+(10)*y+8*M+0*Fm+0*U) := by clear * - bad73;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row13.2,hh0]
   ·rcases row18 with row18|row18
    ·rcases lt_or_ge w (9) with hh2|hh2
     ·exfalso;linarith only[row0,row8,row20,row25.1,hh2,row18]
     ·rcases row22 with row22|row22
      ·rcases lt_or_ge (u/2) (1) with hh4|hh4
       ·exfalso;linarith only[bad,row9,row14.1,row16.2,row2,row20,row3,row6,row7,hh0,hh2,hh4,row18,row30,row36,row28]
       ·rcases lt_or_ge w (10) with hh5|hh5
        ·exfalso;linarith only[bad,row0,row1,row8,row14.2,row16.1,row20,row21.2,row22,row25.1,row6,hh0,hh4,hh5,row30,row36,row28]
        ·rcases lt_or_ge ((r-e)/2) (4) with hh6|hh6
         ·rcases lt_or_ge (g/16) (1) with hh7|hh7
          ·rcases row39 with row39|row39
           ·rcases lt_or_ge (u/2) (2) with hh9|hh9
            ·rcases row29 with row29|row29|row29|row29|row29
             ·rcases lt_or_ge u (3) with hh11|hh11
              ·exfalso;linarith only[row39,row29,row9,row10.2,row14.1,row2,row3,row7,hh11,hh5,hh6]
              ·rcases lt_or_ge k (7) with hh12|hh12
               ·exfalso;linarith only[row39,row14.2,row21.2,row26,row27,row3,hh11,hh12,hh7,row23,row36]
               ·exfalso;linarith only[bad,row29,row0,row1,row9,row10.2,row13.2,row14.1,row16.2,row20,row22,row25.2,hh12,hh6,hh9,row30,row36,row28]
             ·rcases lt_or_ge u (3) with hh11|hh11
              ·exfalso;linarith only[row39,row29,row9,row14.1,row2,row25.2,row3,row7,hh11,hh5,hh7,row36]
              ·rcases lt_or_ge k (7) with hh12|hh12
               ·exfalso;linarith only[row39,row29,row14.2,row21.2,row25.2,row26,row3,hh11,hh12,hh7,row36]
               ·exfalso;linarith only[bad,row29,row0,row1,row9,row14.1,row16.2,row22,row25.2,row6,hh0,hh12,hh7,hh9,row30,row36,row28]
             ·exfalso;linarith only[row39,row29]
             ·exfalso;linarith only[row29,row22]
             ·rcases lt_or_ge u (3) with hh11|hh11
              ·exfalso;linarith only[bad,row29,row0,row1,row9,row14.1,row20,row3,row6,row7,hh0,hh11,hh5,row30,row36]
              ·exfalso;linarith only[bad,row29,row1,row13.2,row14.2,row21.2,row22,row25.2,row26,row27,row5,hh11,hh7,row30,row23,row36]
            ·exfalso;linarith only[bad,row39,row1,row10.2,row14.2,row16.1,row21.2,row26,row27,row3,hh0,hh6,hh7,hh9,row30,row36,row28]
           ·rcases lt_or_ge k (5) with hh9|hh9
            ·rcases lt_or_ge (a/2) (1) with hh10|hh10
             ·rcases lt_or_ge k (4) with hh11|hh11
              ·exfalso;linarith only[row2,row3,row4,row7,hh11,hh5]
              ·rcases lt_or_ge u (3) with hh12|hh12
               ·rcases lt_or_ge ((r-e)/2) (3) with hh13|hh13
                ·exfalso;linarith only[row8,row9,row10.2,row14.1,row20,row25.1,row6,hh11,hh12,hh13]
                ·exfalso;linarith only[row39,row10.1,row13.2,row14.2,row16.1,row21.2,row25.2,hh10,hh13,hh4,hh7,hh9,row23,row36]
               ·exfalso;linarith only[row14.2,row2,row21.2,row26,row3,row4,row7,hh12,hh9]
             ·exfalso;linarith only[bad,row13.1,row2,row20,row25.1,row3,row4,row6,row7,hh10,hh9,row30,row36,row28]
            ·rcases lt_or_ge u (3) with hh10|hh10
             ·exfalso;linarith only[bad,row39,row1,row9,row10.2,row13.2,row14.1,row20,row22,row25.2,row6,hh10,hh6,hh9,row30,row36,row28]
             ·rcases lt_or_ge k (6) with hh11|hh11
              ·exfalso;linarith only[row14.2,row21.2,row26,row27,row3,row4,hh10,hh11,hh7,row23,row36]
              ·rcases lt_or_ge r (6) with hh12|hh12
               ·exfalso;linarith only[bad,row39,row1,row20,row26,row3,row6,hh0,hh11,hh12,row30,row36,row28]
               ·rcases lt_or_ge ((r-e)/2) (3) with hh13|hh13
                ·exfalso;linarith only[row10.2,row6,hh12,hh13]
                ·rcases row35 with row35|row35|row35|row35|row35|row35|row35|row35|row35|row35|row35|row35|row35
                 ·exfalso;linarith only[bad,row39,row10.2,row13.2,row22,row25.2,row27,hh11,hh6,hh7,row35,row30,row23,row36,row28]
                 ·exfalso;linarith only[row1,row3,row4,row35]
                 ·exfalso;linarith only[hh11,row35]
                 ·exfalso;linarith only[bad,row39,row1,row10.2,row13.2,row22,row25.2,row27,hh6,hh7,row35,row30,row23,row36,row28]
                 ·exfalso;linarith only[row39,row10.1,hh13,row35,row23]
                 ·exfalso;linarith only[row10.2,row6,hh6,row35]
                 ·exfalso;linarith only[bad,row39,row1,row10.1,row13.2,row14.2,row20,row21.2,row22,row25.2,hh10,hh13,row35,row30,row23,row36,row28]
                 ·exfalso;linarith only[row10.2,row27,row3,row4,row6,hh6,hh7,row35,row36]
                 ·exfalso;linarith only[row20,row35]
                 ·exfalso;linarith only[hh7,row35,row36]
                 ·exfalso;linarith only[bad,row39,row1,row10.1,row13.2,row14.2,row21.2,row22,row25.2,hh10,hh13,hh7,row35,row30,row23,row36,row28]
                 ·exfalso;linarith only[row10.2,row20,row25.1,row27,row3,row4,row6,hh6,row35]
                 ·exfalso;linarith only[bad,row39,row1,row10.2,row13.2,row22,row25.2,row27,hh11,hh6,hh7,row35,row23,row36,row28]
          ·exfalso;linarith only[bad,row0,row1,row8,row10.2,row25.1,row27,row3,row6,row7,hh0,hh6,hh7,row30,row28]
         ·rcases lt_or_ge w (11) with hh7|hh7
          ·exfalso;linarith only[bad,row0,row1,row10.1,row13.2,row14.2,row16.1,row20,row21.2,row22,row25.2,row5,hh4,hh6,hh7,row30,row36,row28]
          ·rcases row37 with row37|row37
           ·rcases row39 with row39|row39
            ·rcases lt_or_ge k (6) with hh10|hh10
             ·exfalso;linarith only[row39,row2,row3,row7,hh10,hh7]
             ·rcases row29 with row29|row29|row29|row29|row29
              ·rcases lt_or_ge (a/2) (3) with hh13|hh13
               ·rcases lt_or_ge r (10) with hh14|hh14
                ·rcases lt_or_ge u (3) with hh15|hh15
                 ·exfalso;linarith only[bad,row29,row0,row1,row9,row13.2,row14.1,row20,row22,row25.2,hh10,hh14,hh15,row30,row36,row28]
                 ·rcases row24 with row24|row24|row24
                  ·exfalso;linarith only[row37,row24]
                  ·exfalso;linarith only[row10.1,row5,hh6,row24]
                  ·exfalso;linarith only[bad,row29,row0,row1,row13.2,row14.2,row21.2,row22,row25.2,hh13,hh15,row30,row37,row24,row36,row28]
                ·exfalso;linarith only[bad,row29,row0,row1,row13.2,row22,row25.2,hh10,hh13,hh14,row30,row37,row36,row28]
               ·rcases lt_or_ge ((r-e)/2) (5) with hh14|hh14
                ·exfalso;linarith only[row39,row29,row10.2,row13.1,row20,row25.1,row27,hh13,hh14]
                ·rcases lt_or_ge k (7) with hh15|hh15
                 ·exfalso;linarith only[bad,row1,row10.1,row20,row3,row5,row7,hh13,hh14,hh15,row30,row36,row28]
                 ·rcases lt_or_ge u (3) with hh16|hh16
                  ·exfalso;linarith only[bad,row29,row0,row1,row9,row13.2,row14.1,row20,row25.2,row3,row7,hh15,hh16,row30,row36,row28]
                  ·rcases row24 with row24|row24|row24
                   ·exfalso;linarith only[row37,row24]
                   ·exfalso;linarith only[row10.1,row5,hh14,row24]
                   ·rcases lt_or_ge (a/2) (6) with hh18|hh18
                    ·exfalso;linarith only[bad,row29,row0,row1,row13.2,row14.2,row21.2,row22,row25.2,hh16,hh18,row30,row37,row24,row36,row28]
                    ·exfalso;linarith only[bad,row29,row0,row1,row20,row3,row7,hh18,row30,row24,row36,row28]
              ·exfalso;linarith only[row29,row10.1,row25.2,row5,hh6,hh7,row37]
              ·exfalso;linarith only[row39,row29]
              ·exfalso;linarith only[row29,row22]
              ·rcases row24 with row24|row24|row24
               ·exfalso;linarith only[row37,row24]
               ·exfalso;linarith only[row10.1,row5,hh6,row24]
               ·exfalso;linarith only[bad,row29,row0,row1,row10.1,row13.2,row20,row25.2,row3,row7,hh10,hh6,row30,row24,row36]
            ·rcases lt_or_ge w (13) with hh10|hh10
             ·exfalso;linarith only[bad,row39,row1,row10.1,row13.2,row20,row25.2,row3,row7,hh10,hh6,row30,row23,row36,row28]
             ·rcases lt_or_ge (a/2) (3) with hh11|hh11
              ·exfalso;linarith only[row39,row10.1,row13.2,row25.2,hh10,hh11,hh6,row23,row37]
              ·rcases lt_or_ge k (6) with hh12|hh12
               ·exfalso;linarith only[bad,row10.1,row20,row3,row4,row7,hh10,hh11,hh12,hh6,row30,row23,row36,row28]
               ·rcases lt_or_ge ((r-e)/2) (5) with hh13|hh13
                ·rcases row24 with row24|row24|row24
                 ·exfalso;linarith only[row37,row24]
                 ·exfalso;linarith only[row39,row10.1,hh6,row23,row24]
                 ·rcases lt_or_ge u (3) with hh15|hh15
                  ·exfalso;linarith only[row9,row10.2,row14.1,row6,hh10,hh12,hh13,hh15]
                  ·exfalso;linarith only[bad,row1,row10.2,row13.2,row14.2,row20,row21.2,row22,row25.2,row4,row6,hh13,hh15,row30,row24,row36,row28]
                ·exfalso;linarith only[bad,row39,row1,row10.1,row13.2,row25.2,row27,row3,row7,hh13,row30,row23,row37,row36,row28]
           ·rcases row38 with row38|row38
            ·exfalso;linarith only[row38,row37]
            ·rcases lt_or_ge (g/16) (1) with hh10|hh10
             ·exfalso;linarith only[hh10,row38,row37]
             ·rcases lt_or_ge w (33) with hh11|hh11
              ·rcases lt_or_ge ((r-e)/2) (8) with hh12|hh12
               ·exfalso;linarith only[bad,row0,row1,row8,row10.2,row25.1,row27,row3,row6,row7,hh0,hh10,hh12,row30,row28]
               ·exfalso;linarith only[bad,row0,row1,row10.1,row26,row3,row7,hh0,hh10,hh11,hh12,row30,row28]
              ·exfalso;linarith only[bad,row0,row1,row27,row3,row5,row7,hh0,hh11,row30,row36,row28]
      ·rcases lt_or_ge (u/2) (1) with hh4|hh4
       ·exfalso;linarith only[bad,row9,row14.1,row16.2,row2,row20,row3,row6,row7,hh0,hh2,hh4,row18,row30,row36,row28]
       ·rcases lt_or_ge k (6) with hh5|hh5
        ·rcases lt_or_ge w (10) with hh6|hh6
         ·exfalso;linarith only[row8,row14.2,row16.1,row20,row21.2,row25.1,hh4,hh5,hh6]
         ·rcases row29 with row29|row29|row29|row29|row29
          ·exfalso;linarith only[row29,row22]
          ·rcases row37 with row37|row37
           ·rcases lt_or_ge ((r-e)/2) (3) with hh9|hh9
            ·rcases lt_or_ge u (3) with hh10|hh10
             ·exfalso;linarith only[row8,row9,row10.2,row14.1,row2,row20,row25.1,row3,row6,row7,hh10,hh9,row23]
             ·exfalso;linarith only[row29,row14.2,row21.2,row25.2,row26,row3,row4,hh10,hh5,row37]
            ·exfalso;linarith only[row29,row10.1,row22,row25.2,hh6,hh9,row37]
           ·exfalso;linarith only[bad,row8,row2,row25.1,row3,row4,row6,row7,hh0,hh5,row30,row37,row36,row28]
          ·rcases lt_or_ge k (4) with hh8|hh8
           ·exfalso;linarith only[row2,row3,row4,row7,hh6,hh8]
           ·rcases lt_or_ge ((r-e)/2) (3) with hh10|hh10
            ·rcases lt_or_ge u (3) with hh11|hh11
             ·exfalso;linarith only[row8,row9,row10.2,row14.1,row20,row25.1,row6,hh10,hh11,hh8]
             ·exfalso;linarith only[row10.2,row14.2,row21.2,row26,row3,row4,row6,hh10,hh11,hh5]
            ·rcases lt_or_ge (a/2) (1) with hh11|hh11
             ·rcases row37 with row37|row37
              ·exfalso;linarith only[bad,row29,row1,row10.1,row13.2,row14.2,row16.1,row21.2,row22,row25.2,row4,hh10,hh11,hh4,row30,row37,row36,row28]
              ·exfalso;linarith only[bad,row8,row2,row25.1,row3,row4,row6,row7,hh0,hh5,row30,row37,row36,row28]
             ·rcases lt_or_ge u (3) with hh12|hh12
              ·rcases lt_or_ge k (5) with hh13|hh13
               ·exfalso;linarith only[bad,row10.1,row13.1,row20,row25.1,row3,row4,row7,hh10,hh11,hh13,row30,row36,row28]
               ·exfalso;linarith only[bad,row29,row1,row9,row13.2,row14.1,row20,row25.2,row3,row6,row7,hh12,hh13,row30,row36,row28]
              ·exfalso;linarith only[row10.1,row14.2,row2,row21.2,row3,row4,row7,hh10,hh12,hh5,row23]
          ·exfalso;linarith only[row29,row2,row4,row7,hh5,hh6]
          ·rcases lt_or_ge u (3) with hh8|hh8
           ·exfalso;linarith only[bad,row29,row0,row1,row9,row14.1,row20,row3,row6,row7,hh0,hh6,hh8,row30,row36]
           ·exfalso;linarith only[bad,row29,row14.2,row21.2,row26,row27,row3,row4,row7,hh0,hh5,hh8,row30,row23,row36]
        ·rcases lt_or_ge w (10) with hh6|hh6
         ·exfalso;linarith only[bad,row0,row1,row8,row20,row25.1,row6,row7,hh0,hh5,hh6,row30,row36,row28]
         ·rcases lt_or_ge r (10) with hh7|hh7
          ·rcases lt_or_ge r (6) with hh8|hh8
           ·exfalso;linarith only[bad,row1,row8,row20,row25.1,row26,row3,row6,hh0,hh5,hh8,row30,row36,row28]
           ·rcases row37 with row37|row37
            ·rcases lt_or_ge (a/2) (2) with hh11|hh11
             ·rcases lt_or_ge r (9) with hh12|hh12
              ·rcases lt_or_ge ((r-e)/2) (4) with hh13|hh13
               ·rcases lt_or_ge u (3) with hh14|hh14
                ·exfalso;linarith only[row9,row10.2,row14.1,row6,hh13,hh14,hh5,hh6]
                ·rcases row29 with row29|row29|row29|row29|row29
                 ·exfalso;linarith only[row29,row22]
                 ·exfalso;linarith only[bad,row29,row0,row1,row14.2,row21.2,row25.2,row26,row6,hh0,hh14,hh8,row30,row37,row36,row28]
                 ·rcases lt_or_ge ((r-e)/2) (3) with hh16|hh16
                  ·exfalso;linarith only[row10.2,row6,hh16,hh8]
                  ·exfalso;linarith only[bad,row29,row1,row10.1,row13.2,row14.2,row21.2,row22,row25.2,row4,hh11,hh14,hh16,row30,row37,row36,row28]
                 ·exfalso;linarith only[bad,row29,row1,row10.2,row13.2,row14.2,row20,row21.2,row25.2,row26,row4,row6,hh13,hh14,row30,row36,row28]
                 ·exfalso;linarith only[bad,row29,row0,row1,row13.2,row14.2,row21.2,row22,row25.2,row26,row27,row7,hh14,row30,row37,row36]
               ·exfalso;linarith only[row10.1,row22,hh12,hh13]
              ·exfalso;linarith only[bad,row0,row1,row13.2,row14.2,row16.1,row21.2,row25.2,row6,row7,hh11,hh12,hh4,row30,row37,row36,row28]
             ·rcases lt_or_ge w (12) with hh12|hh12
              ·exfalso;linarith only[bad,row0,row1,row13.1,row20,row25.1,row6,row7,hh11,hh12,hh5,row30,row36,row28]
              ·rcases lt_or_ge u (3) with hh13|hh13
               ·exfalso;linarith only[row9,row14.1,hh12,hh13,hh5,hh7]
               ·rcases lt_or_ge b (1) with hh14|hh14
                ·rcases row24 with row24|row24|row24
                 ·exfalso;linarith only[row37,row24]
                 ·exfalso;linarith only[bad,row13.1,row14.2,row20,row21.2,row22,row25.1,row27,row4,hh11,hh13,hh14,row30,row24,row36,row28]
                 ·exfalso;linarith only[bad,row0,row1,row13.2,row14.2,row20,row21.2,row25.2,row6,row7,hh13,hh7,row30,row24,row36,row28]
                ·rcases row24 with row24|row24|row24
                 ·exfalso;linarith only[row37,row24]
                 ·rcases row35 with row35|row35|row35|row35|row35|row35|row35|row35|row35|row35|row35|row35|row35
                  ·exfalso;linarith only[hh14,row35]
                  ·exfalso;linarith only[row1,row3,row4,row35]
                  ·exfalso;linarith only[hh5,row35]
                  ·exfalso;linarith only[bad,row1,row22,row27,row4,hh11,hh14,row35,row30,row37,row24,row36,row28]
                  ·exfalso;linarith only[row13.1,row20,row25.1,row27,row3,row4,hh11,row35,row23]
                  ·exfalso;linarith only[row35,row24]
                  ·exfalso;linarith only[row13.1,row20,row25.1,hh11,row35,row24]
                  ·exfalso;linarith only[row27,row3,row4,row35,row23,row37,row24]
                  ·exfalso;linarith only[row20,row35]
                  ·exfalso;linarith only[row35,row37]
                  ·exfalso;linarith only[row13.1,hh11,row35]
                  ·exfalso;linarith only[row20,row25.1,row27,row3,row4,row35,row23,row24]
                  ·exfalso;linarith only[bad,row1,row22,row27,row4,hh11,hh14,hh5,row35,row37,row24,row36,row28]
                 ·exfalso;linarith only[bad,row1,row13.2,row14.2,row20,row21.2,row25.2,row4,row6,hh13,hh14,hh7,row30,row24,row36,row28]
            ·exfalso;linarith only[row8,row25.1,row27,row6,hh7,row23,row37]
          ·rcases lt_or_ge ((r-e)/2) (5) with hh8|hh8
           ·exfalso;linarith only[row10.2,row6,hh7,hh8]
           ·rcases lt_or_ge w (14) with hh9|hh9
            ·exfalso;linarith only[bad,row0,row1,row10.1,row13.2,row20,row22,row25.2,row3,row7,hh8,hh9,row30,row36,row28]
            ·rcases row37 with row37|row37
             ·rcases row29 with row29|row29|row29|row29|row29
              ·exfalso;linarith only[row29,row22]
              ·exfalso;linarith only[row29,row25.2,hh7,hh9,row37]
              ·exfalso;linarith only[bad,row29,row1,row10.1,row13.2,row22,row25.2,row27,row3,row7,hh8,row30,row37,row36,row28]
              ·exfalso;linarith only[bad,row29,row0,row1,row10.1,row13.2,row22,row25.2,row27,row7,hh8,row30,row37,row36,row28]
              ·exfalso;linarith only[bad,row29,row0,row1,row10.1,row13.2,row22,row25.2,row27,row3,row7,hh8,row30,row37,row36]
             ·rcases row38 with row38|row38
              ·exfalso;linarith only[row38,row37]
              ·rcases lt_or_ge (g/16) (1) with hh14|hh14
               ·exfalso;linarith only[hh14,row38,row37]
               ·rcases lt_or_ge ((r-e)/2) (8) with hh15|hh15
                ·exfalso;linarith only[bad,row0,row1,row8,row10.2,row25.1,row27,row3,row6,row7,hh0,hh14,hh15,row30,row28]
                ·exfalso;linarith only[bad,row0,row1,row10.1,row13.2,row22,row25.2,row27,row3,row7,hh0,hh15,row30,row36,row28]
    ·exfalso;linarith only[bad,row1,row20,row3,row5,row7,hh0,row18,row30,row36,row28]
  ·by_contra! bad73
   have bad : 0≤ -1-((17)*k+(10)*r+(-3)*e+(-12)*w+(-4)*g+(31)*i+(-34)*v+(4)*(4*D)+(1)*(2*(a/2))+(3)*(16*(g/16))+2*M+6*Fm+1*U) := by clear * - bad73;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row13.2,hh0]
   ·rcases lt_or_ge (g/16) (0) with hh1|hh1
    ·exfalso;linarith only[row12.2,row20,hh1]
    ·rcases lt_or_ge ((r-e)/2) (3) with hh2|hh2
     ·rcases lt_or_ge u (3) with hh3|hh3
      ·exfalso;linarith only[row8,row9,row10.2,row14.1,row2,row20,row25.1,row3,row4,row6,row7,hh2,hh3]
      ·exfalso;linarith only[bad,row31,row8,row10.2,row14.2,row17,row21.2,row25.1,row26,row3,row6,hh0,hh1,hh2,hh3,row30,row32]
     ·rcases row18 with row18|row18
      ·rcases lt_or_ge (u/2) (1) with hh4|hh4
       ·exfalso;linarith only[row8,row9,row10.1,row14.1,row16.2,row2,row20,row25.1,row3,row7,hh2,hh4,row18,row23]
       ·rcases lt_or_ge w (10) with hh5|hh5
        ·exfalso;linarith only[bad,row31,row0,row8,row10.1,row14.2,row15,row2,row20,row21.2,row25.1,row4,row7,hh0,hh1,hh2,hh4,hh5,row30,row32]
        ·rcases lt_or_ge ((r-e)/2) (4) with hh6|hh6
         ·rcases lt_or_ge (g/8) (2) with hh7|hh7
          ·rcases lt_or_ge u (3) with hh8|hh8
           ·rcases lt_or_ge i (1) with hh9|hh9
            ·exfalso;linarith only[bad,row31,row9,row10.1,row11.2,row14.1,row15,row2,row3,row7,hh0,hh1,hh2,hh4,hh5,hh7,hh8,hh9,row30,row32]
            ·exfalso;linarith only[bad,row31,row9,row10.1,row11.2,row13.2,row14.1,row15,row2,row25.2,row3,row7,hh1,hh2,hh4,hh7,hh8,hh9,row30,row23,row32]
           ·rcases row34 with row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34
            ·rcases lt_or_ge (a/2) (2) with hh10|hh10
             ·exfalso;linarith only[bad,row31,row10.1,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row4,hh1,hh10,hh2,hh7,hh8,row30,row23,row34,row32]
             ·exfalso;linarith only[bad,row31,row10.2,row13.1,row14.2,row17,row21.2,row25.1,row27,row4,row6,hh1,hh10,hh6,hh8,row30,row34,row32]
            ·exfalso;linarith only[row0,row34]
            ·rcases row35 with row35|row35|row35|row35|row35|row35|row35|row35|row35|row35|row35|row35|row35
             ·exfalso;linarith only[row35,row34]
             ·exfalso;linarith only[row1,row3,row4,row35]
             ·exfalso;linarith only[row10.1,row14.2,row21.2,row3,row4,row7,hh2,hh8,row35,row23,row34]
             ·exfalso;linarith only[bad,row31,row1,row10.1,row11.2,row13.2,row17,row25.2,row27,row4,hh1,hh2,hh7,row35,row30,row23,row34,row32]
             ·exfalso;linarith only[row1,row10.1,hh2,row35,row23,row34]
             ·exfalso;linarith only[row10.2,row6,hh6,row35]
             ·exfalso;linarith only[bad,row31,row1,row10.1,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row4,hh1,hh2,hh7,hh8,row35,row30,row23,row34,row32]
             ·exfalso;linarith only[row10.2,row11.2,row27,row3,row4,row6,hh6,hh7,row35]
             ·exfalso;linarith only[row20,row35]
             ·exfalso;linarith only[row11.2,hh7,row35]
             ·exfalso;linarith only[bad,row31,row1,row10.1,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row4,hh1,hh2,hh7,hh8,row35,row30,row23,row34,row32]
             ·exfalso;linarith only[row10.2,row20,row25.1,row27,row3,row4,row6,hh6,row35]
             ·exfalso;linarith only[bad,row31,row1,row10.1,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row27,row4,hh1,hh2,hh7,hh8,row35,row23,row34,row32]
            ·exfalso;linarith only[row2,row34]
            ·exfalso;linarith only[bad,row31,row0,row10.2,row11.2,row14.2,row17,row21.2,row26,row6,hh0,hh1,hh6,hh7,hh8,row30,row34,row32]
            ·exfalso;linarith only[row3,row34]
            ·exfalso;linarith only[row5,row34]
            ·rcases lt_or_ge (a/2) (1) with hh10|hh10
             ·exfalso;linarith only[bad,row31,row0,row10.1,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row26,hh1,hh10,hh2,hh7,hh8,row30,row34,row32]
             ·rcases lt_or_ge w (12) with hh11|hh11
              ·exfalso;linarith only[bad,row31,row0,row10.1,row13.1,row14.2,row17,row21.2,row25.1,row26,hh1,hh10,hh11,hh2,hh8,row30,row34,row32]
              ·rcases lt_or_ge (a/2) (2) with hh12|hh12
               ·rcases lt_or_ge u (4) with hh14|hh14
                ·rcases row33 with row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33
                 ·exfalso;linarith only[bad,row31,row10.1,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row4,hh1,hh12,hh2,hh7,hh8,row30,row34,row33,row32]
                 ·exfalso;linarith only[row0,row33]
                 ·exfalso;linarith only[bad,row31,row1,row10.1,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row4,hh1,hh12,hh2,hh7,hh8,row30,row34,row33,row32]
                 ·exfalso;linarith only[row2,row33]
                 ·exfalso;linarith only[row10.2,row26,row4,row6,hh11,hh6,row33]
                 ·exfalso;linarith only[row3,row33]
                 ·exfalso;linarith only[row34,row33]
                 ·exfalso;linarith only[row6,row33]
                 ·exfalso;linarith only[row10.1,row11.2,row13.2,row14.2,row21.2,row25.2,hh12,hh2,hh7,hh8,row34,row33]
                 ·exfalso;linarith only[row9,row10.2,row14.1,row6,hh11,hh14,hh6,row33]
                 ·exfalso;linarith only[row10.1,hh2,row34,row33]
                 ·exfalso;linarith only[row10.2,row6,hh6,row33]
                 ·exfalso;linarith only[hh11,row33]
                 ·exfalso;linarith only[row10.1,row11.2,row13.2,row25.2,hh12,hh2,hh7,row34,row33]
                 ·exfalso;linarith only[row20,row33]
                 ·exfalso;linarith only[row11.2,hh7,row33]
                 ·exfalso;linarith only[row10.1,row11.2,row25.2,hh11,hh2,hh7,row34,row33]
                 ·exfalso;linarith only[row13.2,hh12,row33]
                 ·rcases row19 with row19|row19
                  ·exfalso;linarith only[bad,row0,row10.1,row11.2,row14.2,row17,row21.2,row27,row19,hh1,hh10,hh2,hh7,hh8,row30,row34,row33,row32]
                  ·exfalso;linarith only[row13.1,row19.2,hh10]
                ·exfalso;linarith only[bad,row31,row0,row10.2,row11.2,row14.2,row17,row21.2,row26,row27,row6,hh1,hh10,hh14,hh6,hh7,row30,row32]
               ·exfalso;linarith only[bad,row31,row10.2,row13.1,row14.2,row17,row20,row21.2,row25.1,row27,row4,row6,hh1,hh12,hh6,hh8,row30,row32]
            ·rcases lt_or_ge (a/2) (2) with hh10|hh10
             ·exfalso;linarith only[row10.1,row11.2,row13.2,row14.2,row21.2,row25.2,row27,hh10,hh2,hh7,hh8,row23,row34]
             ·exfalso;linarith only[bad,row31,row10.2,row13.1,row14.2,row17,row21.2,row25.1,row27,row4,row6,hh1,hh10,hh6,hh8,row30,row34,row32]
            ·rcases row19 with row19|row19
             ·exfalso;linarith only[bad,row31,row0,row11.2,row13.2,row17,row25.2,row26,row27,row19,row5,hh1,hh7,row30,row34,row32]
             ·exfalso;linarith only[bad,row31,row0,row10.1,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row26,row19.2,hh1,hh2,hh7,hh8,row30,row34,row32]
            ·exfalso;linarith only[row10.1,row5,hh2,row34]
            ·rcases lt_or_ge (a/2) (1) with hh10|hh10
             ·exfalso;linarith only[bad,row31,row0,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row26,row6,hh1,hh10,hh7,hh8,row30,row34,row32]
             ·rcases lt_or_ge w (12) with hh11|hh11
              ·exfalso;linarith only[bad,row31,row0,row13.1,row14.2,row17,row21.2,row25.1,row26,row6,hh1,hh10,hh11,hh8,row30,row34,row32]
              ·rcases lt_or_ge (a/2) (2) with hh12|hh12
               ·rcases lt_or_ge u (4) with hh14|hh14
                ·rcases row33 with row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33
                 ·exfalso;linarith only[bad,row31,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row4,row6,hh1,hh12,hh7,hh8,row30,row34,row33,row32]
                 ·exfalso;linarith only[row0,row33]
                 ·exfalso;linarith only[bad,row31,row1,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row4,row6,hh1,hh12,hh7,hh8,row30,row34,row33,row32]
                 ·exfalso;linarith only[row2,row33]
                 ·exfalso;linarith only[row10.2,row26,row4,row6,hh11,hh6,row33]
                 ·exfalso;linarith only[row3,row33]
                 ·exfalso;linarith only[row10.2,hh6,row34,row33]
                 ·exfalso;linarith only[row6,row33]
                 ·exfalso;linarith only[row11.2,row13.2,row14.2,row21.2,row25.2,hh12,hh7,hh8,row34,row33]
                 ·exfalso;linarith only[row9,row10.2,row14.1,row6,hh11,hh14,hh6,row33]
                 ·exfalso;linarith only[row34,row33]
                 ·exfalso;linarith only[row10.2,row6,hh6,row33]
                 ·exfalso;linarith only[hh11,row33]
                 ·exfalso;linarith only[row11.2,row13.2,row25.2,hh12,hh7,row34,row33]
                 ·exfalso;linarith only[row20,row33]
                 ·exfalso;linarith only[row11.2,hh7,row33]
                 ·exfalso;linarith only[row11.2,row25.2,hh11,hh7,row34,row33]
                 ·exfalso;linarith only[row13.2,hh12,row33]
                 ·rcases row19 with row19|row19
                  ·exfalso;linarith only[bad,row0,row10.2,row11.2,row14.2,row17,row21.2,row27,row19,hh1,hh10,hh6,hh7,hh8,row30,row34,row33,row32]
                  ·exfalso;linarith only[row13.1,row19.2,hh10]
                ·exfalso;linarith only[bad,row31,row0,row10.2,row11.2,row14.2,row17,row21.2,row26,row27,row6,hh1,hh10,hh14,hh6,hh7,row30,row32]
               ·exfalso;linarith only[bad,row31,row10.2,row13.1,row14.2,row17,row20,row21.2,row25.1,row27,row4,row6,hh1,hh12,hh6,hh8,row30,row32]
            ·exfalso;linarith only[bad,row31,row0,row8,row10.1,row14.2,row17,row21.2,row25.1,row26,row5,hh0,hh1,hh2,hh8,row30,row34,row32]
            ·rcases lt_or_ge r (7) with hh10|hh10
             ·exfalso;linarith only[row10.1,row11.2,row27,hh10,hh2,hh7,row23,row34]
             ·rcases lt_or_ge (a/2) (2) with hh11|hh11
              ·rcases lt_or_ge u (4) with hh13|hh13
               ·rcases row33 with row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33
                ·exfalso;linarith only[bad,row31,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row4,row6,hh1,hh10,hh11,hh7,hh8,row30,row33,row32]
                ·exfalso;linarith only[row0,row33]
                ·exfalso;linarith only[bad,row31,row1,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row4,row6,hh1,hh10,hh11,hh7,hh8,row30,row33,row32]
                ·exfalso;linarith only[row2,row33]
                ·exfalso;linarith only[row10.2,row26,row4,row6,hh6,row34,row33]
                ·exfalso;linarith only[row3,row33]
                ·exfalso;linarith only[row10.2,hh10,hh6,row33]
                ·exfalso;linarith only[row6,row33]
                ·exfalso;linarith only[row11.2,row13.2,row14.2,row21.2,row25.2,hh10,hh11,hh7,hh8,row33]
                ·exfalso;linarith only[row9,row10.2,row14.1,row6,hh13,hh6,row34,row33]
                ·exfalso;linarith only[hh10,row33]
                ·exfalso;linarith only[row10.2,row6,hh6,row33]
                ·exfalso;linarith only[row34,row33]
                ·exfalso;linarith only[row11.2,row13.2,row25.2,hh10,hh11,hh7,row33]
                ·exfalso;linarith only[row20,row33]
                ·exfalso;linarith only[row11.2,hh7,row33]
                ·exfalso;linarith only[row11.2,row25.2,hh10,hh7,row34,row33]
                ·exfalso;linarith only[row13.2,hh11,row33]
                ·rcases row19 with row19|row19
                 ·exfalso;linarith only[bad,row0,row10.2,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row27,row19,hh1,hh10,hh6,hh7,hh8,row30,row33,row32]
                 ·exfalso;linarith only[row11.2,row25.2,row19.2,hh10,hh7,row34]
               ·exfalso;linarith only[bad,row31,row0,row10.2,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row26,row27,hh1,hh10,hh13,hh6,hh7,row30,row32]
              ·exfalso;linarith only[bad,row31,row10.2,row13.1,row14.2,row17,row20,row21.2,row25.1,row27,row4,row6,hh1,hh11,hh6,hh8,row30,row32]
            ·exfalso;linarith only[row20,row34]
            ·exfalso;linarith only[row11.2,hh7,row34]
            ·exfalso;linarith only[bad,row31,row0,row10.1,row11.2,row14.2,row17,row21.2,row25.2,row26,row5,hh0,hh1,hh2,hh7,hh8,row30,row34,row32]
            ·rcases lt_or_ge (a/2) (1) with hh10|hh10
             ·exfalso;linarith only[row13.2,hh10,row34]
             ·rcases lt_or_ge r (7) with hh11|hh11
              ·exfalso;linarith only[row10.1,row20,row25.1,row27,hh11,hh2,row23,row34]
              ·rcases lt_or_ge w (12) with hh12|hh12
               ·exfalso;linarith only[bad,row31,row0,row14.2,row17,row21.2,row25.1,row26,row6,hh1,hh10,hh11,hh12,hh8,row30,row34,row32]
               ·rcases lt_or_ge (a/2) (2) with hh13|hh13
                ·rcases lt_or_ge u (4) with hh15|hh15
                 ·rcases row33 with row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33
                  ·exfalso;linarith only[bad,row31,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row4,row6,hh1,hh11,hh13,hh7,hh8,row30,row33,row32]
                  ·exfalso;linarith only[row0,row33]
                  ·exfalso;linarith only[bad,row31,row1,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row4,row6,hh1,hh11,hh13,hh7,hh8,row30,row33,row32]
                  ·exfalso;linarith only[row2,row33]
                  ·exfalso;linarith only[row10.2,row26,row4,row6,hh12,hh6,row33]
                  ·exfalso;linarith only[row3,row33]
                  ·exfalso;linarith only[row10.2,hh11,hh6,row33]
                  ·exfalso;linarith only[row6,row33]
                  ·exfalso;linarith only[row11.2,row13.2,row14.2,row21.2,row25.2,hh11,hh13,hh7,hh8,row33]
                  ·exfalso;linarith only[row9,row10.2,row14.1,row6,hh12,hh15,hh6,row33]
                  ·exfalso;linarith only[hh11,row33]
                  ·exfalso;linarith only[row10.2,row6,hh6,row33]
                  ·exfalso;linarith only[hh12,row33]
                  ·exfalso;linarith only[row11.2,row13.2,row25.2,hh11,hh13,hh7,row33]
                  ·exfalso;linarith only[row20,row33]
                  ·exfalso;linarith only[row11.2,hh7,row33]
                  ·exfalso;linarith only[row11.2,row25.2,hh11,hh12,hh7,row33]
                  ·exfalso;linarith only[row13.2,hh13,row33]
                  ·rcases row19 with row19|row19
                   ·exfalso;linarith only[bad,row0,row10.2,row11.2,row14.2,row17,row21.2,row27,row19,hh1,hh10,hh11,hh6,hh7,hh8,row30,row33,row32]
                   ·exfalso;linarith only[row19.2,row34]
                 ·exfalso;linarith only[bad,row31,row0,row10.2,row11.2,row14.2,row17,row21.2,row26,row27,row6,hh1,hh10,hh15,hh6,hh7,row30,row32]
                ·exfalso;linarith only[bad,row31,row10.2,row13.1,row14.2,row17,row20,row21.2,row25.1,row27,row4,row6,hh1,hh13,hh6,hh8,row30,row32]
            ·rcases lt_or_ge k (7) with hh10|hh10
             ·exfalso;linarith only[bad,row31,row10.1,row11.2,row13.2,row14.2,row17,row21.2,row25.2,row27,row4,hh1,hh10,hh2,hh7,hh8,row30,row23,row34]
             ·rcases lt_or_ge v (1) with hh11|hh11
              ·rcases lt_or_ge w (12) with hh12|hh12
               ·exfalso;linarith only[bad,row31,row0,row10.1,row11.2,row17,row5,hh0,hh1,hh10,hh11,hh12,hh2,hh7,row30,row34]
               ·rcases row33 with row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33
                ·exfalso;linarith only[bad,row31,row10.1,row11.2,row13.2,row17,row25.2,row27,hh1,hh10,hh11,hh2,hh7,row30,row23,row34,row33]
                ·exfalso;linarith only[row0,row33]
                ·exfalso;linarith only[bad,row31,row1,row10.1,row11.2,row13.2,row17,row25.2,row27,hh1,hh10,hh11,hh2,hh7,row30,row23,row34,row33]
                ·exfalso;linarith only[row2,row33]
                ·exfalso;linarith only[hh11,row33]
                ·exfalso;linarith only[row3,row33]
                ·exfalso;linarith only[row10.2,row11.2,row27,hh12,hh6,hh7,row23,row33]
                ·exfalso;linarith only[row6,row33]
                ·exfalso;linarith only[hh10,row33]
                ·exfalso;linarith only[bad,row31,row0,row10.2,row11.2,row13.2,row17,row25.2,row27,hh1,hh11,hh12,hh6,hh7,row30,row34,row33]
                ·exfalso;linarith only[row10.1,row11.2,row27,hh12,hh2,hh7,row23,row33]
                ·exfalso;linarith only[row10.2,row6,hh6,row33]
                ·exfalso;linarith only[hh12,row33]
                ·exfalso;linarith only[bad,row31,row10.2,row11.2,row13.2,row17,row25.2,row27,row6,hh1,hh10,hh11,hh6,hh7,row30,row34,row33]
                ·exfalso;linarith only[row20,row33]
                ·exfalso;linarith only[row11.2,hh7,row33]
                ·exfalso;linarith only[row10.1,row11.2,row25.2,row27,hh12,hh2,hh7,row23,row33]
                ·exfalso;linarith only[bad,row31,row10.2,row13.2,row17,row20,row25.1,row27,row6,hh1,hh10,hh11,hh6,row30,row34,row33]
                ·exfalso;linarith only[bad,row0,row10.2,row11.2,row13.2,row17,row25.2,row27,hh1,hh10,hh11,hh12,hh6,hh7,row30,row34,row33]
              ·exfalso;linarith only[bad,row31,row0,row10.2,row11.2,row14.2,row17,row21.2,row26,row6,hh0,hh1,hh11,hh6,hh7,hh8,row30,row34]
          ·exfalso;linarith only[row8,row10.2,row11.1,row25.1,row27,row3,row4,row6,hh6,hh7]
         ·rcases lt_or_ge u (3) with hh7|hh7
          ·exfalso;linarith only[bad,row31,row8,row9,row10.1,row14.1,row15,row2,row25.1,row3,row5,row7,hh0,hh1,hh4,hh6,hh7,row30,row32]
          ·rcases row24 with row24|row24|row24
           ·rcases lt_or_ge (g/16) (1) with hh10|hh10
            ·exfalso;linarith only[row12.2,hh10,row24]
            ·rcases lt_or_ge r (11) with hh11|hh11
             ·exfalso;linarith only[row8,row25.1,row26,row3,row4,hh11,row24]
             ·rcases lt_or_ge g (17) with hh12|hh12
              ·exfalso;linarith only[bad,row31,row0,row2,row17,row27,row6,row7,hh0,hh10,hh11,hh12,row30,row32]
              ·rcases lt_or_ge w (23) with hh13|hh13
               ·exfalso;linarith only[bad,row31,row0,row8,row2,row17,row25.1,row6,row7,hh0,hh10,hh12,hh13,row30,row32]
               ·rcases lt_or_ge u (6) with hh14|hh14
                ·exfalso;linarith only[bad,row31,row8,row9,row14.1,row2,row17,row25.1,row3,row4,row6,row7,hh0,hh10,hh13,hh14,row30,row32]
                ·rcases lt_or_ge (u/2) (3) with hh15|hh15
                 ·exfalso;linarith only[row16.2,hh14,hh15]
                 ·rcases lt_or_ge u (7) with hh16|hh16
                  ·exfalso;linarith only[bad,row31,row8,row9,row14.1,row15,row2,row25.1,row26,row3,row6,row7,hh0,hh10,hh15,hh16,row30,row32]
                  ·rcases lt_or_ge r (14) with hh17|hh17
                   ·exfalso;linarith only[bad,row31,row8,row14.2,row17,row21.2,row25.1,row26,row3,row6,hh0,hh10,hh16,hh17,row30,row32]
                   ·rcases lt_or_ge w (28) with hh18|hh18
                    ·exfalso;linarith only[bad,row31,row0,row8,row14.2,row17,row21.2,row25.1,row26,row6,hh0,hh10,hh16,hh17,hh18,row30,row32]
                    ·rcases lt_or_ge (g/8) (3) with hh19|hh19
                     ·exfalso;linarith only[bad,row31,row11.2,row13.2,row14.2,row2,row17,row21.2,row25.2,row27,row4,row7,hh10,hh16,hh18,hh19,row30,row23,row32]
                     ·rcases lt_or_ge w (31) with hh20|hh20
                      ·exfalso;linarith only[bad,row31,row0,row8,row11.1,row2,row17,row25.1,row6,row7,hh0,hh10,hh19,hh20,row30,row32]
                      ·rcases lt_or_ge u (8) with hh21|hh21
                       ·exfalso;linarith only[bad,row31,row8,row9,row14.1,row2,row17,row25.1,row3,row4,row6,row7,hh0,hh10,hh20,hh21,row30,row32]
                       ·rcases lt_or_ge (u/2) (4) with hh22|hh22
                        ·exfalso;linarith only[row16.2,hh21,hh22]
                        ·rcases lt_or_ge w (33) with hh23|hh23
                         ·rcases lt_or_ge ((r-e)/2) (8) with hh24|hh24
                          ·exfalso;linarith only[bad,row31,row8,row10.2,row14.2,row15,row21.2,row25.1,row26,row3,row6,hh0,hh10,hh21,hh22,hh24,row30,row32]
                          ·exfalso;linarith only[bad,row31,row0,row8,row10.1,row14.2,row15,row2,row21.2,row25.1,row26,row3,row7,hh0,hh10,hh22,hh23,hh24,row30,row32]
                         ·rcases lt_or_ge k (17) with hh24|hh24
                          ·rcases lt_or_ge i (1) with hh25|hh25
                           ·exfalso;linarith only[row2,row3,row7,hh23,hh24,hh25]
                           ·rcases lt_or_ge ((r-e)/2) (8) with hh26|hh26
                            ·exfalso;linarith only[row10.2,row26,row3,row4,row6,hh23,hh26]
                            ·rcases lt_or_ge (g/8) (4) with hh27|hh27
                             ·exfalso;linarith only[bad,row31,row10.1,row11.2,row13.2,row14.2,row15,row2,row21.2,row25.2,row27,row4,row7,hh10,hh22,hh25,hh26,hh27,row30,row23,row32]
                             ·exfalso;linarith only[bad,row31,row8,row11.1,row12.2,row14.2,row15,row2,row21.2,row25.1,row3,row4,row6,row7,hh0,hh22,hh24,hh27,row30,row32]
                          ·rcases lt_or_ge u (9) with hh26|hh26
                           ·exfalso;linarith only[bad,row31,row0,row8,row9,row14.1,row15,row2,row25.1,row6,row7,hh0,hh10,hh22,hh23,hh24,hh26,row30,row32]
                           ·rcases lt_or_ge (g/8) (4) with hh29|hh29
                            ·exfalso;linarith only[bad,row31,row0,row11.2,row13.2,row14.2,row2,row17,row21.2,row25.2,row26,row27,row5,row7,hh10,hh26,hh29,row30,row32]
                            ·rcases lt_or_ge (g/16) (2) with hh30|hh30
                             ·exfalso;linarith only[row11.1,row12.2,hh29,hh30]
                             ·rcases lt_or_ge ((r-e)/2) (13) with hh31|hh31
                              ·exfalso;linarith only[bad,row31,row8,row10.2,row2,row17,row25.1,row26,row3,row6,row7,hh0,hh30,hh31,row30,row32]
                              ·rcases lt_or_ge r (27) with hh32|hh32
                               ·exfalso;linarith only[bad,row31,row8,row10.1,row2,row17,row25.1,row26,row3,row7,hh0,hh30,hh31,hh32,row30,row32]
                               ·rcases lt_or_ge g (41) with hh33|hh33
                                ·exfalso;linarith only[bad,row31,row0,row2,row17,row27,row6,row7,hh0,hh30,hh32,hh33,row30,row32]
                                ·rcases lt_or_ge (g/8) (6) with hh34|hh34
                                 ·exfalso;linarith only[row11.2,hh33,hh34]
                                 ·rcases lt_or_ge (g/16) (3) with hh36|hh36
                                  ·exfalso;linarith only[row11.1,row12.2,hh34,hh36]
                                  ·rcases lt_or_ge ((r-e)/2) (21) with hh37|hh37
                                   ·exfalso;linarith only[bad,row31,row8,row10.2,row2,row17,row25.1,row26,row3,row6,row7,hh0,hh36,hh37,row30,row32]
                                   ·exfalso;linarith only[bad,row31,row8,row10.1,row12.2,row2,row17,row25.1,row26,row27,row3,row7,hh0,hh37,row30,row32]
           ·exfalso;linarith only[row10.1,row5,hh6,row24]
           ·rcases row19 with row19|row19
            ·rcases lt_or_ge r (11) with hh10|hh10
             ·exfalso;linarith only[bad,row31,row8,row14.2,row17,row21.2,row25.1,row19,row6,hh0,hh1,hh10,hh7,row30,row24,row32]
             ·rcases lt_or_ge (g/8) (2) with hh11|hh11
              ·exfalso;linarith only[bad,row31,row0,row11.2,row13.2,row2,row17,row25.2,row6,row7,hh1,hh10,hh11,row30,row24,row32]
              ·rcases lt_or_ge ((r-e)/2) (7) with hh12|hh12
               ·exfalso;linarith only[row8,row10.2,row11.1,row25.1,row3,row4,row6,hh11,hh12,row24]
               ·exfalso;linarith only[bad,row31,row0,row8,row10.1,row12.2,row2,row17,row25.1,row5,row7,hh0,hh12,row30,row24,row32]
            ·rcases lt_or_ge g (10) with hh10|hh10
             ·exfalso;linarith only[bad,row31,row0,row10.1,row13.2,row14.2,row17,row21.2,row25.2,row19.2,row4,row5,hh1,hh10,hh6,hh7,row30,row32]
             ·rcases lt_or_ge (g/8) (2) with hh12|hh12
              ·exfalso;linarith only[row11.2,hh10,hh12]
              ·rcases lt_or_ge ((r-e)/2) (7) with hh13|hh13
               ·exfalso;linarith only[row10.2,row11.1,row25.1,row19.1,row3,row4,row6,hh12,hh13,row24]
               ·exfalso;linarith only[bad,row31,row0,row10.1,row11.1,row12.2,row2,row17,row25.1,row19.1,row7,hh0,hh12,hh13,row30,row24,row32]
      ·exfalso;linarith only[bad,row31,row8,row2,row17,row20,row25.1,row5,row7,hh0,hh1,row18,row30,row23,row32]
  ·by_contra! bad73
   have bad : 0≤ -1-((9)*k+(4)*r+(-2)*e+(-8)*w+(17)*i+(-1)*b+(-2)*v+(5)*(2*(a/2))+(3)*(16*(g/16))+(9)*y+2*M+0*Fm+1*U) := by clear * - bad73;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row13.2,hh0]
   ·rcases lt_or_ge (g/16) (0) with hh1|hh1
    ·exfalso;linarith only[row12.2,row20,hh1]
    ·rcases lt_or_ge ((r-e)/2) (3) with hh2|hh2
     ·rcases lt_or_ge u (3) with hh3|hh3
      ·exfalso;linarith only[row8,row9,row10.2,row14.1,row2,row20,row25.1,row3,row4,row6,row7,hh2,hh3]
      ·exfalso;linarith only[bad,row1,row10.2,row14.2,row21.2,row26,row3,row4,row6,hh0,hh1,hh2,hh3,row30,row32,row28]
     ·rcases row18 with row18|row18
      ·rcases lt_or_ge w (9) with hh4|hh4
       ·exfalso;linarith only[row0,row8,row20,row25.1,hh4,row18]
       ·rcases lt_or_ge u (2) with hh5|hh5
        ·exfalso;linarith only[row9,row14.1,row2,row3,row4,row7,hh4,hh5,row18]
        ·rcases lt_or_ge w (10) with hh7|hh7
         ·exfalso;linarith only[bad,row0,row1,row8,row10.1,row14.2,row20,row21.2,row25.1,row7,hh0,hh1,hh2,hh5,hh7,row30,row32,row28]
         ·rcases lt_or_ge k (5) with hh8|hh8
          ·rcases lt_or_ge (a/2) (1) with hh9|hh9
           ·rcases lt_or_ge (g/8) (2) with hh10|hh10
            ·exfalso;linarith only[row10.1,row11.2,row13.2,row14.2,row2,row21.2,row25.2,row3,row7,hh10,hh2,hh5,hh8,hh9,row23]
            ·exfalso;linarith only[row8,row11.1,row2,row25.1,row3,row4,row7,hh10,hh8,row18]
           ·exfalso;linarith only[bad,row10.1,row2,row3,row4,row7,hh1,hh2,hh8,hh9,row30,row23,row32,row28]
          ·rcases lt_or_ge g (9) with hh9|hh9
           ·rcases lt_or_ge (u/2) (2) with hh10|hh10
            ·rcases row29 with row29|row29|row29|row29|row29
             ·rcases lt_or_ge u (3) with hh12|hh12
              ·rcases lt_or_ge ((r-e)/2) (4) with hh13|hh13
               ·exfalso;linarith only[row29,row9,row10.2,row14.1,hh12,hh13,hh7,hh8]
               ·exfalso;linarith only[bad,row0,row10.1,row13.2,row14.2,row2,row21.2,row25.2,row3,row5,row7,hh1,hh13,hh5,hh9,row30,row32,row28]
              ·rcases lt_or_ge k (7) with hh13|hh13
               ·exfalso;linarith only[row29,row10.1,row14.2,row21.2,row27,hh12,hh13,hh2,hh9,row23]
               ·rcases row34 with row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34
                ·exfalso;linarith only[row29,row23,row34]
                ·exfalso;linarith only[row0,row34]
                ·exfalso;linarith only[row29,row1,row23,row34]
                ·exfalso;linarith only[row2,row34]
                ·exfalso;linarith only[bad,row29,row0,row13.2,row14.2,row2,row21.2,row25.2,row26,row7,hh1,hh12,hh9,row30,row34,row32,row28]
                ·exfalso;linarith only[row3,row34]
                ·exfalso;linarith only[row5,row34]
                ·exfalso;linarith only[row29,row34]
                ·exfalso;linarith only[hh13,row34]
                ·exfalso;linarith only[bad,row29,row0,row1,row9,row13.2,row14.1,row16.2,row25.2,row26,hh0,hh1,hh10,hh9,row30,row34,row32,row28]
                ·exfalso;linarith only[row10.1,row5,hh2,row34]
                ·exfalso;linarith only[bad,row29,row0,row1,row13.2,row25.2,row27,row7,hh1,hh13,hh9,row30,row34,row32,row28]
                ·exfalso;linarith only[bad,row0,row1,row10.1,row14.2,row21.2,row26,row5,hh0,hh1,hh12,hh2,row30,row34,row32,row28]
                ·exfalso;linarith only[bad,row29,row0,row1,row9,row13.2,row14.1,row16.2,row25.2,row26,hh1,hh10,hh13,hh9,row30,row34,row32,row28]
                ·exfalso;linarith only[row20,row34]
                ·exfalso;linarith only[hh9,row34]
                ·exfalso;linarith only[bad,row0,row1,row10.1,row14.2,row21.2,row25.2,row26,row5,hh0,hh1,hh12,hh2,hh9,row30,row34,row32,row28]
                ·exfalso;linarith only[bad,row29,row0,row1,row9,row13.2,row14.1,row16.2,row25.2,row26,hh1,hh10,hh13,hh9,row30,row34,row32,row28]
                ·exfalso;linarith only[bad,row0,row1,row9,row10.1,row13.2,row14.1,row16.2,row25.2,row26,row5,hh1,hh10,hh13,hh2,hh9,row30,row34,row28]
             ·rcases lt_or_ge u (3) with hh12|hh12
              ·exfalso;linarith only[row29,row9,row14.1,row25.2,hh12,hh7,hh8,hh9]
              ·exfalso;linarith only[bad,row29,row0,row1,row10.1,row14.2,row21.2,row25.2,row26,row5,hh0,hh1,hh12,hh2,hh9,row30,row32,row28]
             ·rcases lt_or_ge (a/2) (2) with hh12|hh12
              ·exfalso;linarith only[bad,row29,row10.1,row13.2,row25.2,row3,row7,hh1,hh12,hh2,hh8,hh9,row30,row23,row32,row28]
              ·exfalso;linarith only[bad,row29,row2,row27,row3,row7,hh1,hh12,hh8,hh9,row30,row32,row28]
             ·exfalso;linarith only[bad,row29,row0,row13.2,row2,row25.2,row26,row6,row7,hh0,hh1,hh9,row30,row32,row28]
             ·rcases lt_or_ge u (3) with hh12|hh12
              ·exfalso;linarith only[bad,row29,row9,row10.1,row14.1,row2,row3,row6,row7,hh0,hh1,hh12,hh2,row30,row32]
              ·exfalso;linarith only[bad,row29,row0,row1,row10.1,row13.2,row14.2,row21.2,row25.2,row26,row27,row5,hh1,hh12,hh2,hh9,row30,row32]
            ·exfalso;linarith only[bad,row1,row13.2,row14.2,row16.1,row21.2,row25.2,row26,row27,row5,hh0,hh1,hh10,hh9,row30,row23,row32,row28]
           ·rcases lt_or_ge (g/8) (2) with hh10|hh10
            ·exfalso;linarith only[row11.2,hh10,hh9]
            ·rcases lt_or_ge (g/16) (1) with hh13|hh13
             ·exfalso;linarith only[row11.1,row12.2,hh10,hh13]
             ·rcases lt_or_ge r (16) with hh14|hh14
              ·exfalso;linarith only[bad,row2,row26,row3,row6,row7,hh0,hh13,hh14,row30,row32,row28]
              ·rcases lt_or_ge ((r-e)/2) (8) with hh16|hh16
               ·exfalso;linarith only[row10.2,row6,hh14,hh16]
               ·rcases lt_or_ge u (9) with hh18|hh18
                ·exfalso;linarith only[bad,row9,row10.1,row14.1,row2,row3,row6,row7,hh0,hh13,hh16,hh18,row30,row32,row28]
                ·rcases lt_or_ge ((r-e)/2) (9) with hh19|hh19
                 ·exfalso;linarith only[bad,row1,row10.2,row14.2,row21.2,row26,row3,row6,hh0,hh13,hh18,hh19,row30,row23,row32,row28]
                 ·rcases lt_or_ge (g/8) (4) with hh21|hh21
                  ·exfalso;linarith only[bad,row0,row1,row10.1,row11.2,row13.2,row14.2,row21.2,row25.2,row26,row27,row5,hh13,hh18,hh19,hh21,row30,row32,row28]
                  ·rcases lt_or_ge (g/16) (2) with hh23|hh23
                   ·exfalso;linarith only[row11.1,row12.2,hh21,hh23]
                   ·exfalso;linarith only[bad,row12.2,row2,row26,row27,row3,row6,row7,hh0,hh23,row30,row32,row28]
      ·exfalso;linarith only[bad,row1,row8,row20,row25.1,row3,row5,row7,hh0,hh1,row18,row30,row23,row32,row28]
  ·by_contra! bad73
   have bad : 0≤ -1-((431)*k+(200)*r+(-52)*e+(-309)*w+(-71)*g+(911)*i+(-103)*b+(-764)*v+(71)*(4*D)+(6)*(2*(a/2))+(94)*(16*(g/16))+(155)*y+103*M+28*Fm+34*U) := by clear * - bad73;omega
   rcases lt_or_ge (a/2) (0) with hh0|hh0
   ·exfalso;linarith only[row8,row13.2,hh0]
   ·rcases lt_or_ge ((r-e)/2) (3) with hh1|hh1
    ·rcases lt_or_ge u (3) with hh2|hh2
     ·exfalso;linarith only[row8,row9,row10.2,row14.1,row2,row20,row25.1,row3,row4,row6,row7,hh1,hh2]
     ·exfalso;linarith only[bad,row31,row1,row8,row10.2,row14.2,row17,row20,row21.2,row25.1,row26,row3,row6,hh0,hh1,hh2,row30,row36,row32,row28]
    ·rcases row18 with row18|row18
     ·rcases lt_or_ge w (9) with hh3|hh3
      ·exfalso;linarith only[row0,row8,row20,row25.1,hh3,row18]
      ·rcases lt_or_ge (u/2) (1) with hh4|hh4
       ·exfalso;linarith only[row9,row14.1,row16.2,row2,row3,row4,row7,hh3,hh4,row18]
       ·rcases lt_or_ge k (5) with hh5|hh5
        ·exfalso;linarith only[bad,row31,row10.1,row13.2,row14.2,row15,row16.1,row2,row20,row21.2,row25.2,row3,row7,hh1,hh4,hh5,row30,row23,row36,row32,row28]
        ·rcases lt_or_ge w (10) with hh6|hh6
         ·exfalso;linarith only[bad,row31,row0,row8,row10.1,row14.2,row15,row2,row20,row21.2,row25.1,row4,row7,hh0,hh1,hh4,hh6,row30,row36,row32,row28]
         ·rcases lt_or_ge u (3) with hh7|hh7
          ·rcases lt_or_ge ((r-e)/2) (4) with hh8|hh8
           ·rcases row39 with row39|row39
            ·rcases row29 with row29|row29|row29|row29|row29
             ·exfalso;linarith only[row29,row9,row10.2,row14.1,hh5,hh6,hh7,hh8]
             ·rcases row37 with row37|row37
              ·exfalso;linarith only[row29,row9,row14.1,row25.2,hh5,hh6,hh7,row37]
              ·exfalso;linarith only[row39,row8,row9,row10.2,row14.1,row2,row25.1,row3,row6,row7,hh7,hh8,row37]
             ·exfalso;linarith only[row39,row29]
             ·exfalso;linarith only[row39,row29,row9,row10.2,row14.1,row2,row6,row7,hh6,hh7,hh8]
             ·exfalso;linarith only[bad,row29,row31,row0,row9,row10.1,row14.1,row15,row2,row20,row7,hh0,hh1,hh4,hh5,hh6,hh7,row30,row36,row32]
            ·exfalso;linarith only[bad,row39,row31,row1,row9,row13.2,row14.1,row15,row20,row25.2,row4,row6,row7,hh4,hh5,hh7,row30,row36,row32,row28]
           ·exfalso;linarith only[bad,row31,row0,row9,row10.1,row13.2,row14.1,row15,row2,row20,row25.2,row3,row5,row7,hh4,hh7,hh8,row30,row36,row32,row28]
          ·rcases lt_or_ge k (6) with hh8|hh8
           ·exfalso;linarith only[row10.1,row14.2,row2,row21.2,row3,row4,row7,hh1,hh7,hh8,row23]
           ·rcases row37 with row37|row37
            ·rcases lt_or_ge k (7) with hh10|hh10
             ·rcases lt_or_ge (a/2) (2) with hh11|hh11
              ·exfalso;linarith only[row10.1,row13.2,row14.2,row21.2,row25.2,row27,hh1,hh10,hh11,hh7,row23,row37]
              ·rcases row35 with row35|row35|row35|row35|row35|row35|row35|row35|row35|row35|row35|row35|row35
               ·exfalso;linarith only[bad,row31,row13.1,row14.2,row17,row21.2,row25.1,row27,row4,hh10,hh11,hh7,row35,row30,row23,row37,row36,row32,row28]
               ·exfalso;linarith only[row1,row3,row4,row35]
               ·exfalso;linarith only[hh8,row35]
               ·exfalso;linarith only[hh10,row35]
               ·exfalso;linarith only[row10.1,row13.1,row20,row25.1,row27,hh1,hh11,row35,row23]
               ·exfalso;linarith only[row14.2,row21.2,row27,row3,row4,hh10,hh7,row35,row23,row37]
               ·exfalso;linarith only[row13.1,row14.2,row20,row21.2,row25.1,hh10,hh11,hh7,row35]
               ·exfalso;linarith only[row14.2,row21.2,row27,row3,row4,hh10,hh7,row35,row23,row37]
               ·exfalso;linarith only[row20,row35]
               ·exfalso;linarith only[row35,row37]
               ·exfalso;linarith only[row13.1,hh11,row35]
               ·exfalso;linarith only[row14.2,row21.2,row25.1,row27,row3,row4,hh10,hh7,row35,row23,row37]
               ·exfalso;linarith only[bad,row31,row1,row13.1,row14.2,row17,row21.2,row25.1,row27,row4,hh10,hh11,hh7,row35,row23,row37,row36,row32,row28]
             ·rcases lt_or_ge w (11) with hh11|hh11
              ·exfalso;linarith only[bad,row31,row0,row1,row10.1,row14.2,row17,row20,row21.2,row26,row5,hh0,hh1,hh11,hh7,row30,row36,row32,row28]
              ·rcases row39 with row39|row39
               ·rcases lt_or_ge u (4) with hh13|hh13
                ·rcases row34 with row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34|row34
                 ·exfalso;linarith only[row39,row34]
                 ·exfalso;linarith only[row0,row34]
                 ·exfalso;linarith only[row39,row1,row34]
                 ·exfalso;linarith only[row2,row34]
                 ·rcases row19 with row19|row19
                  ·exfalso;linarith only[row19,row34]
                  ·exfalso;linarith only[row39,row25.2,row26,row19.2,hh11,row34,row37]
                 ·exfalso;linarith only[row3,row34]
                 ·exfalso;linarith only[row5,row34]
                 ·rcases row29 with row29|row29|row29|row29|row29
                  ·exfalso;linarith only[row29,row34]
                  ·exfalso;linarith only[row29,row10.1,row25.2,hh1,hh11,row34,row37]
                  ·exfalso;linarith only[row39,row29]
                  ·rcases row19 with row19|row19
                   ·exfalso;linarith only[row29,row19]
                   ·exfalso;linarith only[row39,row29,row25.2,row26,row19.2,hh11,row37]
                  ·rcases lt_or_ge (a/2) (1) with hh16|hh16
                   ·exfalso;linarith only[row10.1,row13.2,row25.2,hh1,hh11,hh16,row34,row37]
                   ·rcases lt_or_ge w (12) with hh17|hh17
                    ·exfalso;linarith only[bad,row29,row31,row0,row1,row10.1,row14.2,row17,row20,row21.2,row26,hh1,hh16,hh17,hh7,row30,row34,row36,row32]
                    ·rcases row33 with row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33
                     ·exfalso;linarith only[row39,row33]
                     ·exfalso;linarith only[row0,row33]
                     ·exfalso;linarith only[row39,row1,row33]
                     ·exfalso;linarith only[row2,row33]
                     ·rcases row19 with row19|row19
                      ·exfalso;linarith only[row19,row33]
                      ·exfalso;linarith only[row39,row25.2,row26,row19.2,hh17,row37,row33]
                     ·exfalso;linarith only[row3,row33]
                     ·exfalso;linarith only[row34,row33]
                     ·exfalso;linarith only[row6,row33]
                     ·exfalso;linarith only[hh10,row33]
                     ·rcases row19 with row19|row19
                      ·exfalso;linarith only[bad,row29,row31,row0,row1,row13.2,row17,row25.2,row27,row19,row7,row30,row34,row37,row33,row36,row32]
                      ·exfalso;linarith only[row13.1,row19.2,hh16]
                     ·exfalso;linarith only[row10.1,hh1,row34,row33]
                     ·rcases row19 with row19|row19
                      ·exfalso;linarith only[bad,row29,row31,row0,row1,row13.2,row14.2,row17,row21.2,row25.2,row27,row19,hh7,row30,row34,row37,row33,row36,row32]
                      ·exfalso;linarith only[row25.2,row19.2,hh17,row37,row33]
                     ·exfalso;linarith only[hh17,row33]
                     ·rcases row19 with row19|row19
                      ·exfalso;linarith only[bad,row29,row31,row0,row1,row13.2,row14.2,row17,row21.2,row25.2,row27,row19,hh7,row30,row34,row37,row33,row36,row32]
                      ·exfalso;linarith only[row39,row25.2,row27,row19.2,row34,row37,row33]
                     ·exfalso;linarith only[row20,row33]
                     ·exfalso;linarith only[row37,row33]
                     ·exfalso;linarith only[row10.1,row25.2,hh1,hh17,row34,row37,row33]
                     ·rcases row19 with row19|row19
                      ·exfalso;linarith only[bad,row29,row31,row0,row1,row13.2,row14.2,row17,row21.2,row25.1,row27,row19,hh7,row30,row34,row37,row33,row36,row32]
                      ·exfalso;linarith only[row19.2,row33]
                     ·rcases row19 with row19|row19
                      ·exfalso;linarith only[bad,row29,row0,row1,row13.2,row14.2,row17,row21.2,row25.2,row27,row19,hh10,hh7,row30,row34,row37,row33,row36,row32]
                      ·exfalso;linarith only[row13.1,row19.2,hh16]
                 ·exfalso;linarith only[hh10,row34]
                 ·rcases row19 with row19|row19
                  ·exfalso;linarith only[bad,row31,row0,row1,row9,row13.2,row14.1,row17,row25.2,row27,row19,row7,hh13,row30,row34,row37,row36,row32,row28]
                  ·exfalso;linarith only[row9,row14.1,row25.2,row19.2,hh11,hh13,row34,row37]
                 ·exfalso;linarith only[row10.1,row5,hh1,row34]
                 ·rcases lt_or_ge (a/2) (1) with hh15|hh15
                  ·exfalso;linarith only[row13.2,row25.2,hh11,hh15,row34,row37]
                  ·rcases lt_or_ge ((r-e)/2) (4) with hh16|hh16
                   ·rcases row29 with row29|row29|row29|row29|row29
                    ·exfalso;linarith only[row29,row10.2,hh16,row34]
                    ·exfalso;linarith only[row29,row13.1,hh15]
                    ·exfalso;linarith only[row39,row29]
                    ·exfalso;linarith only[row39,row29,row10.2,row26,row6,hh11,hh16]
                    ·rcases row33 with row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33
                     ·exfalso;linarith only[row39,row33]
                     ·exfalso;linarith only[row0,row33]
                     ·exfalso;linarith only[row39,row1,row33]
                     ·exfalso;linarith only[row2,row33]
                     ·exfalso;linarith only[bad,row29,row31,row1,row10.2,row14.2,row17,row20,row21.2,row26,row6,hh11,hh15,hh16,hh7,row30,row33,row36,row32]
                     ·exfalso;linarith only[row3,row33]
                     ·exfalso;linarith only[row10.2,hh16,row34,row33]
                     ·exfalso;linarith only[row6,row33]
                     ·exfalso;linarith only[hh10,row33]
                     ·exfalso;linarith only[bad,row29,row31,row0,row1,row9,row10.2,row14.1,row17,row20,row26,row6,hh13,hh15,hh16,row30,row33,row36,row32]
                     ·exfalso;linarith only[row34,row33]
                     ·exfalso;linarith only[row10.2,row6,hh16,row33]
                     ·exfalso;linarith only[bad,row29,row31,row0,row1,row14.2,row17,row20,row21.2,row26,row6,hh15,hh7,row30,row34,row33,row36,row32]
                     ·exfalso;linarith only[row39,row10.2,row27,row6,hh16,row37,row33]
                     ·exfalso;linarith only[row20,row33]
                     ·exfalso;linarith only[row37,row33]
                     ·exfalso;linarith only[bad,row29,row31,row0,row1,row14.2,row17,row21.2,row25.2,row26,row6,hh15,hh7,row30,row34,row37,row33,row36,row32]
                     ·exfalso;linarith only[row39,row10.2,row20,row25.1,row27,row6,hh16,row33]
                     ·rcases row19 with row19|row19
                      ·exfalso;linarith only[bad,row29,row0,row1,row10.2,row17,row27,row19,hh10,hh15,hh16,row30,row34,row37,row33,row36,row32]
                      ·exfalso;linarith only[row13.1,row19.2,hh15]
                   ·rcases row24 with row24|row24|row24
                    ·exfalso;linarith only[row37,row24]
                    ·exfalso;linarith only[row10.1,row5,hh16,row24]
                    ·rcases row19 with row19|row19
                     ·exfalso;linarith only[bad,row31,row0,row1,row13.2,row14.2,row17,row20,row21.2,row25.2,row19,row6,row7,hh7,row30,row24,row36,row32,row28]
                     ·exfalso;linarith only[row13.1,row19.2,hh15]
                 ·exfalso;linarith only[hh11,row34]
                 ·rcases row29 with row29|row29|row29|row29|row29
                  ·rcases lt_or_ge ((r-e)/2) (4) with hh16|hh16
                   ·exfalso;linarith only[row29,row9,row10.2,row14.1,hh10,hh13,hh16,row34]
                   ·rcases row24 with row24|row24|row24
                    ·exfalso;linarith only[row37,row24]
                    ·exfalso;linarith only[row10.1,row5,hh16,row24]
                    ·rcases row22 with row22|row22
                     ·exfalso;linarith only[bad,row29,row31,row0,row1,row13.2,row14.2,row17,row20,row21.2,row22,row25.2,row7,hh7,row30,row24,row36,row32,row28]
                     ·exfalso;linarith only[row29,row22]
                  ·exfalso;linarith only[row39,row29,row25.2,row27,row23,row34,row37]
                  ·exfalso;linarith only[row39,row29]
                  ·rcases row19 with row19|row19
                   ·exfalso;linarith only[row29,row19]
                   ·exfalso;linarith only[row39,row29,row25.2,row26,row19.2,row34,row37]
                  ·rcases row33 with row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33
                   ·exfalso;linarith only[row39,row33]
                   ·exfalso;linarith only[row0,row33]
                   ·exfalso;linarith only[row39,row1,row33]
                   ·exfalso;linarith only[row2,row33]
                   ·rcases row19 with row19|row19
                    ·exfalso;linarith only[row19,row33]
                    ·exfalso;linarith only[row39,row25.2,row26,row19.2,row34,row37,row33]
                   ·exfalso;linarith only[row3,row33]
                   ·rcases row22 with row22|row22
                    ·rcases row24 with row24|row24|row24
                     ·exfalso;linarith only[row37,row24]
                     ·exfalso;linarith only[bad,row29,row31,row0,row1,row9,row13.2,row14.1,row17,row20,row22,row25.2,hh10,hh13,row30,row33,row24,row36,row32]
                     ·exfalso;linarith only[bad,row29,row31,row0,row1,row13.2,row14.2,row17,row20,row21.2,row22,row25.2,row7,hh7,row30,row33,row24,row36,row32]
                    ·exfalso;linarith only[row22,row33]
                   ·exfalso;linarith only[row6,row33]
                   ·exfalso;linarith only[hh10,row33]
                   ·rcases row19 with row19|row19
                    ·exfalso;linarith only[bad,row29,row31,row0,row1,row9,row13.2,row14.1,row17,row25.2,row27,row19,row7,hh13,row30,row37,row33,row36,row32]
                    ·exfalso;linarith only[row9,row14.1,row25.2,row19.2,hh13,row34,row37,row33]
                   ·exfalso;linarith only[row9,row14.1,hh10,hh13,row34,row33]
                   ·rcases row24 with row24|row24|row24
                    ·exfalso;linarith only[row37,row24]
                    ·exfalso;linarith only[row33,row24]
                    ·rcases row19 with row19|row19
                     ·exfalso;linarith only[bad,row29,row31,row0,row1,row13.2,row14.2,row17,row20,row21.2,row25.2,row19,row6,row7,hh7,row30,row24,row36,row32]
                     ·exfalso;linarith only[row25.2,row19.2,row34,row37,row33]
                   ·exfalso;linarith only[row34,row33]
                   ·rcases row24 with row24|row24|row24
                    ·exfalso;linarith only[row37,row24]
                    ·exfalso;linarith only[row39,row27,row23,row37,row33,row24]
                    ·rcases row19 with row19|row19
                     ·exfalso;linarith only[bad,row29,row31,row0,row1,row13.2,row14.2,row17,row20,row21.2,row25.2,row19,row6,row7,hh7,row30,row24,row36,row32]
                     ·exfalso;linarith only[row39,row25.2,row19.2,row37,row33,row24]
                   ·exfalso;linarith only[row20,row33]
                   ·exfalso;linarith only[row37,row33]
                   ·exfalso;linarith only[row9,row14.1,row25.2,hh10,hh13,row34,row37,row33]
                   ·rcases row24 with row24|row24|row24
                    ·exfalso;linarith only[row37,row24]
                    ·exfalso;linarith only[row39,row20,row25.1,row27,row23,row33,row24]
                    ·rcases row19 with row19|row19
                     ·exfalso;linarith only[bad,row29,row31,row0,row1,row13.2,row14.2,row17,row20,row21.2,row25.2,row19,row6,row7,hh7,row30,row24,row36,row32]
                     ·exfalso;linarith only[row19.2,row33]
                   ·rcases row19 with row19|row19
                    ·rcases row24 with row24|row24|row24
                     ·exfalso;linarith only[row37,row24]
                     ·exfalso;linarith only[bad,row29,row0,row1,row9,row13.2,row14.1,row17,row25.2,row27,row19,hh10,hh13,row30,row37,row33,row24,row36,row32]
                     ·exfalso;linarith only[bad,row29,row0,row1,row13.2,row14.2,row17,row20,row21.2,row25.2,row19,row6,row7,hh7,row30,row33,row24,row36,row32]
                    ·exfalso;linarith only[row39,row25.2,row27,row19.2,row23,row34,row37]
                 ·exfalso;linarith only[row20,row34]
                 ·exfalso;linarith only[row34,row37]
                 ·exfalso;linarith only[row10.1,row25.2,row5,hh1,hh11,row34,row37]
                 ·rcases lt_or_ge (a/2) (1) with hh15|hh15
                  ·exfalso;linarith only[row13.2,hh15,row34]
                  ·rcases lt_or_ge r (7) with hh16|hh16
                   ·exfalso;linarith only[row9,row14.1,row20,row25.1,hh10,hh13,hh16,row34]
                   ·rcases lt_or_ge ((r-e)/2) (4) with hh17|hh17
                    ·rcases row29 with row29|row29|row29|row29|row29
                     ·exfalso;linarith only[row29,row10.2,hh16,hh17]
                     ·exfalso;linarith only[row29,row34]
                     ·exfalso;linarith only[row39,row29]
                     ·exfalso;linarith only[row39,row29,row10.2,row26,row6,hh11,hh17]
                     ·rcases row33 with row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33|row33
                      ·exfalso;linarith only[row39,row33]
                      ·exfalso;linarith only[row0,row33]
                      ·exfalso;linarith only[row39,row1,row33]
                      ·exfalso;linarith only[row2,row33]
                      ·exfalso;linarith only[bad,row29,row31,row1,row10.2,row14.2,row17,row20,row21.2,row26,row6,hh11,hh15,hh17,hh7,row30,row33,row36,row32]
                      ·exfalso;linarith only[row3,row33]
                      ·exfalso;linarith only[row10.2,hh16,hh17,row33]
                      ·exfalso;linarith only[row6,row33]
                      ·exfalso;linarith only[hh10,row33]
                      ·exfalso;linarith only[bad,row29,row31,row0,row1,row9,row10.2,row14.1,row17,row20,row26,row6,hh13,hh15,hh17,row30,row33,row36,row32]
                      ·exfalso;linarith only[hh16,row33]
                      ·exfalso;linarith only[row10.2,row6,hh17,row33]
                      ·exfalso;linarith only[bad,row29,row31,row0,row1,row14.2,row17,row20,row21.2,row26,row6,hh15,hh16,hh7,row30,row33,row36,row32]
                      ·exfalso;linarith only[row39,row10.2,row27,row6,hh17,row37,row33]
                      ·exfalso;linarith only[row20,row33]
                      ·exfalso;linarith only[row37,row33]
                      ·exfalso;linarith only[bad,row29,row31,row0,row1,row14.2,row17,row21.2,row25.2,row26,row6,hh15,hh16,hh7,row30,row37,row33,row36,row32]
                      ·exfalso;linarith only[row39,row10.2,row20,row25.1,row27,row6,hh17,row33]
                      ·rcases row19 with row19|row19
                       ·exfalso;linarith only[bad,row29,row0,row1,row10.2,row17,row27,row19,hh10,hh15,hh16,hh17,row30,row37,row33,row36,row32]
                       ·exfalso;linarith only[row19.2,row34]
                    ·rcases row24 with row24|row24|row24
                     ·exfalso;linarith only[row37,row24]
                     ·exfalso;linarith only[row10.1,row5,hh17,row24]
                     ·rcases row19 with row19|row19
                      ·exfalso;linarith only[bad,row31,row0,row1,row13.2,row14.2,row17,row20,row21.2,row25.2,row19,row6,row7,hh7,row30,row24,row36,row32,row28]
                      ·exfalso;linarith only[row19.2,row34]
                 ·rcases row22 with row22|row22
                  ·rcases lt_or_ge w (12) with hh16|hh16
                   ·exfalso;linarith only[bad,row31,row0,row1,row10.1,row17,row20,row22,row5,hh0,hh1,hh10,hh16,row30,row34,row36,row28]
                   ·rcases lt_or_ge ((r-e)/2) (4) with hh17|hh17
                    ·rcases row29 with row29|row29|row29|row29|row29
                     ·exfalso;linarith only[row29,row9,row10.2,row14.1,hh10,hh13,hh16,hh17]
                     ·exfalso;linarith only[row39,row29,row25.2,row27,hh16,row23,row37]
                     ·exfalso;linarith only[row39,row29]
                     ·exfalso;linarith only[row29,row22]
                     ·exfalso;linarith only[bad,row29,row31,row0,row1,row10.2,row13.2,row17,row22,row25.2,row27,hh10,hh16,hh17,row30,row34,row37,row36]
                    ·rcases row24 with row24|row24|row24
                     ·exfalso;linarith only[row37,row24]
                     ·exfalso;linarith only[row10.1,row5,hh17,row24]
                     ·exfalso;linarith only[bad,row31,row0,row1,row13.2,row14.2,row17,row20,row21.2,row22,row25.2,row6,row7,hh7,row30,row34,row24,row36,row28]
                  ·rcases lt_or_ge (a/2) (1) with hh16|hh16
                   ·exfalso;linarith only[row10.1,row13.2,row22,row25.2,hh1,hh11,hh16,row37]
                   ·rcases row29 with row29|row29|row29|row29|row29
                    ·exfalso;linarith only[row29,row22]
                    ·exfalso;linarith only[row29,row13.1,hh16]
                    ·exfalso;linarith only[row39,row29]
                    ·rcases row19 with row19|row19
                     ·exfalso;linarith only[row29,row19]
                     ·exfalso;linarith only[row13.1,row19.2,hh16]
                    ·rcases row19 with row19|row19
                     ·exfalso;linarith only[bad,row29,row31,row0,row1,row13.2,row14.2,row17,row21.2,row22,row25.2,row27,row19,hh10,hh7,row30,row34,row37,row36]
                     ·exfalso;linarith only[row13.1,row19.2,hh16]
                ·exfalso;linarith only[bad,row31,row0,row1,row13.2,row14.2,row17,row21.2,row25.2,row26,row27,row4,row5,hh13,row30,row37,row36,row32,row28]
               ·exfalso;linarith only[bad,row39,row31,row1,row13.2,row17,row25.2,row27,row4,row7,hh10,row30,row23,row37,row36,row32,row28]
            ·rcases lt_or_ge (g/16) (1) with hh10|hh10
             ·exfalso;linarith only[hh10,row37,row36]
             ·rcases lt_or_ge k (13) with hh11|hh11
              ·exfalso;linarith only[bad,row31,row8,row2,row17,row25.1,row26,row27,row3,row6,row7,hh0,hh10,hh11,row30,row32,row28]
              ·rcases lt_or_ge g (20) with hh12|hh12
               ·exfalso;linarith only[bad,row31,row0,row2,row17,row26,row27,row6,row7,hh0,hh10,hh11,hh12,row30,row32,row28]
               ·rcases lt_or_ge (g/8) (3) with hh13|hh13
                ·exfalso;linarith only[row11.2,hh12,hh13]
                ·rcases lt_or_ge ((r-e)/2) (8) with hh14|hh14
                 ·exfalso;linarith only[row8,row10.2,row11.1,row25.1,row26,row3,row4,row6,hh13,hh14]
                 ·rcases lt_or_ge u (8) with hh15|hh15
                  ·exfalso;linarith only[bad,row31,row0,row8,row9,row11.1,row14.1,row2,row17,row25.1,row3,row6,row7,hh0,hh13,hh15,row30,row36,row32,row28]
                  ·rcases lt_or_ge (u/2) (4) with hh16|hh16
                   ·exfalso;linarith only[row16.2,hh15,hh16]
                   ·rcases lt_or_ge w (33) with hh17|hh17
                    ·exfalso;linarith only[bad,row31,row0,row10.1,row11.1,row14.2,row15,row2,row21.2,row26,row3,row7,hh0,hh13,hh14,hh16,hh17,row30,row36,row32,row28]
                    ·rcases lt_or_ge r (17) with hh18|hh18
                     ·exfalso;linarith only[row10.1,row26,row3,hh14,hh17,hh18,row23]
                     ·rcases lt_or_ge D (0) with hh19|hh19
                      ·rcases lt_or_ge (g/16) (2) with hh20|hh20
                       ·exfalso;linarith only[bad,row31,row0,row13.2,row14.2,row15,row2,row21.2,row25.2,row26,row27,row5,row7,hh16,hh19,hh20,row30,row36,row32,row28]
                       ·exfalso;linarith only[bad,row31,row0,row8,row2,row17,row25.1,row26,row27,row3,row7,hh0,hh20,row30,row36,row32,row28]
                      ·exfalso;linarith only[bad,row31,row0,row8,row2,row25.1,row26,row27,row3,row7,hh0,hh18,hh19,row30,row36,row32,row28]
     ·exfalso;linarith only[bad,row31,row0,row1,row8,row17,row20,row25.1,row3,row5,row7,hh0,row18,row30,row36,row32,row28]
theorem frthin369 {i b v k r e w g a z u n D:ℤ} {M Fm U:ℤ} (atThree:v=1 → a=1) (ii69:0<g → i≤e) (ww69:g=8 → 8≤r → w≤r+4+i) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 ≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤y) (mpos:0≤M) (spot:Once71 b k r w g a M) (fn:0≤Fm) (nu72:0≤U) (five:Five72 i b v e k r w g a Fm) (out:Out72 i b v e k r w g a U) :
  0 ≤ 67*k+31*r-9*e-48*w-11*g+142*i-16*b-119*v+11*(4*D)+1*(a-a%2)+16*(g-g%16)+25*y+16*M+29*Fm+5*U:=by
 exact (thinFan73 atThree ii69 ww69 ft yn ex mpos spot fn nu72 five out).1
theorem frthin069 {i b v k r e w g a z u n D:ℤ} (atThree:v=1 → a=1) (ii69:0<g → i≤e) (ww69:g=8 → 8≤r → w≤r+4+i) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 ≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤y) :
  0 ≤ 29*k+15*r-4*e-19*w-7*g+48*i-53*v+7*(4*D)+4*(a-a%2)+5*(g-g%16):=by
 exact (thinFan73 atThree ii69 ww69 ft yn ex (M:=1) (Fm:=1) (U:=1) (by decide) ⟨by intros; exact le_rfl⟩ (by decide) (by decide) ⟨by intros; exact le_rfl⟩ ⟨by intros; exact le_rfl⟩).2.1
theorem frthin169 {i b v k r e w g a z u n D:ℤ} (atThree:v=1 → a=1) (ii69:0<g → i≤e) (ww69:g=8 → 8≤r → w≤r+4+i) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 ≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤y) :
  0 ≤ 10*k+3*r-1*e-8*w+18*i+1*b+3*v+9*(a-a%2)+3*(g-g%16)+10*y:=by
 exact (thinFan73 atThree ii69 ww69 ft yn ex (M:=1) (Fm:=1) (U:=1) (by decide) ⟨by intros; exact le_rfl⟩ (by decide) (by decide) ⟨by intros; exact le_rfl⟩ ⟨by intros; exact le_rfl⟩).2.2.1
theorem frthin269 {i b v k r e w g a z u n D:ℤ} (atThree:v=1 → a=1) (ii69:0<g → i≤e) (ww69:g=8 → 8≤r → w≤r+4+i) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 ≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤y) :
  0 ≤ 48*k+18*r-5*e-36*w-4*g+103*i-20*b-71*v+4*(4*D)+6*(a-a%2)+12*(g-g%16)+31*y:=by
 exact (thinFan73 atThree ii69 ww69 ft yn ex (M:=1) (Fm:=1) (U:=1) (by decide) ⟨by intros; exact le_rfl⟩ (by decide) (by decide) ⟨by intros; exact le_rfl⟩ ⟨by intros; exact le_rfl⟩).2.2.2.1
theorem frthin73x1 {i b v k r e w g a z u n D:ℤ} {M Fm U:ℤ} (atThree:v=1 → a=1) (ii69:0<g → i≤e) (ww69:g=8 → 8≤r → w≤r+4+i) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 ≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤y) (mpos:0≤M) (spot:Once71 b k r w g a M) (fn:0≤Fm) (nu72:0≤U) (five:Five72 i b v e k r w g a Fm) (out:Out72 i b v e k r w g a U) :
  0 ≤ 10*k+3*r-1*e-8*w+26*i-10*b-10*v+1*(a-a%2)+3*(g-g%16)+10*y+8*M:=by
 exact (thinFan73 atThree ii69 ww69 ft yn ex mpos spot fn nu72 five out).2.2.2.2.1
theorem frthin73x2 {i b v k r e w g a z u n D:ℤ} {M Fm U:ℤ} (atThree:v=1 → a=1) (ii69:0<g → i≤e) (ww69:g=8 → 8≤r → w≤r+4+i) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 ≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤y) (mpos:0≤M) (spot:Once71 b k r w g a M) (fn:0≤Fm) (nu72:0≤U) (five:Five72 i b v e k r w g a Fm) (out:Out72 i b v e k r w g a U) :
  0 ≤ 17*k+10*r-3*e-12*w-4*g+31*i-34*v+4*(4*D)+1*(a-a%2)+3*(g-g%16)+2*M+6*Fm+1*U:=by
 exact (thinFan73 atThree ii69 ww69 ft yn ex mpos spot fn nu72 five out).2.2.2.2.2.1
theorem frthin73x3 {i b v k r e w g a z u n D:ℤ} {M Fm U:ℤ} (atThree:v=1 → a=1) (ii69:0<g → i≤e) (ww69:g=8 → 8≤r → w≤r+4+i) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 ≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤y) (mpos:0≤M) (spot:Once71 b k r w g a M) (fn:0≤Fm) (nu72:0≤U) (five:Five72 i b v e k r w g a Fm) (out:Out72 i b v e k r w g a U) :
  0 ≤ 9*k+4*r-2*e-8*w+17*i-1*b-2*v+5*(a-a%2)+3*(g-g%16)+9*y+2*M+1*U:=by
 exact (thinFan73 atThree ii69 ww69 ft yn ex mpos spot fn nu72 five out).2.2.2.2.2.2.1
theorem frthin73x4 {i b v k r e w g a z u n D:ℤ} {M Fm U:ℤ} (atThree:v=1 → a=1) (ii69:0<g → i≤e) (ww69:g=8 → 8≤r → w≤r+4+i) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 ≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤y) (mpos:0≤M) (spot:Once71 b k r w g a M) (fn:0≤Fm) (nu72:0≤U) (five:Five72 i b v e k r w g a Fm) (out:Out72 i b v e k r w g a U) :
  0 ≤ 431*k+200*r-52*e-309*w-71*g+911*i-103*b-764*v+71*(4*D)+6*(a-a%2)+94*(g-g%16)+155*y+103*M+28*Fm+34*U:=by
 exact (thinFan73 atThree ii69 ww69 ft yn ex mpos spot fn nu72 five out).2.2.2.2.2.2.2
theorem frthin73x0 {i b v k r e w g a z u n D:ℤ} {M Fm U:ℤ} (atThree:v=1 → a=1) (ii69:0<g → i≤e) (ww69:g=8 → 8≤r → w≤r+4+i) (ft:EFrame false 3 2 i b v k r e w g a z u n D)
  (yn:0 ≤ y) (ex:0<g→e=1→0<a→i=0→v=0→1≤y) (mpos:0≤M) (spot:Once71 b k r w g a M) (fn:0≤Fm) (nu72:0≤U) (five:Five72 i b v e k r w g a Fm) (out:Out72 i b v e k r w g a U) :
  0 ≤ 29*k+15*r-4*e-19*w-7*g+48*i+2*b-53*v+7*(4*D)+4*(a-a%2)+5*(g-g%16):=by
 have h := frthin069 atThree ii69 ww69 ft yn ex
 have hb : 0 ≤ b := ft.st.bn
 linarith only [h,hb]
end ProximityPrize.SubmissionBinaryLower.T60
