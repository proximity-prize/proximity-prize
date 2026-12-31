import ProximityPrize.Benchmark.BinaryTargetLower
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.Jet80
def pick(t n m v b z i J:ℤ):ℕ:=
 if 1400<=n then (if 3*t+10*n+4*m-4*v+8*b+7*z+3*i+6*J<=976639 then 3 else 2)
 else if 153*t+1000*n+194*m-185*v+164*b+285*z+314*i+391*J>48706956/\13*t+100*n+17*m-16*v-44*b+12*z+14*i+24*J>4082978/\1*t+10*n+2*m-2*v-4*b+2*z+2*i+3*J>286552 then 3
 else if 17*t+100*n+20*m-21*v+30*b+36*z+35*i+48*J<=5421993 then 5
 else if 8*t+100*n+10*m-9*v+39*b+49*z+12*i+37*J<=2686129 then 4
 else if 10*t+100*n+26*m-9*v+24*b+52*z+82*i+14*J>3311249 then 1500
 else if 95*t+1000*n+270*m-73*v+300*b+534*z+866*i+91*J>31495551 then 1660
 else if 90*t+1000*n+274*m-64*v+338*b+542*z+894*i+61*J>29948230 then 1750
 else if 1*t+10*n+3*m-1*v+4*b+5*z+9*i>332961 then 1795
 else if 86*t+1000*n+278*m-56*v+369*b+548*z+917*i+35*J>28705316 then 1820
 else if 85*t+1000*n+271*m-55*v+376*b+550*z+923*i+366*J>28396517 then 1835
 else if 8*t+100*n+26*m-5*v+39*b+55*z+93*i+37*J>2690446 then 1860
 else 2000
inductive Cell (t n m v b z i J:ℤ):ℕ->Prop where
 | top:(1400<=n)->(¬(3*t+10*n+4*m-4*v+8*b+7*z+3*i+6*J<=976639))->Cell t n m v b z i J 2
 | mid:(1400<=n)->(3*t+10*n+4*m-4*v+8*b+7*z+3*i+6*J<=976639)->Cell t n m v b z i J 3
 | easy:(n<=1400)->(153*t+1000*n+194*m-185*v+164*b+285*z+314*i+391*J>48706956)->(13*t+100*n+17*m-16*v-44*b+12*z+14*i+24*J>4082978)->(1*t+10*n+2*m-2*v-4*b+2*z+2*i+3*J>286552)->Cell t n m v b z i J 3
 | first:(n<=1400)->(17*t+100*n+20*m-21*v+30*b+36*z+35*i+48*J<=5421993)->Cell t n m v b z i J 5
 | next:(n<=1400)->(17*t+100*n+20*m-21*v+30*b+36*z+35*i+48*J>5421993)->(8*t+100*n+10*m-9*v+39*b+49*z+12*i+37*J<=2686129)->Cell t n m v b z i J 4
 | end1500:(n<=1400)->(¬(153*t+1000*n+194*m-185*v+164*b+285*z+314*i+391*J>48706956/\13*t+100*n+17*m-16*v-44*b+12*z+14*i+24*J>4082978/\1*t+10*n+2*m-2*v-4*b+2*z+2*i+3*J>286552))->(10*t+100*n+26*m-9*v+24*b+52*z+82*i+14*J>3311249)->Cell t n m v b z i J 1500
 | end1660:(n<=1400)->(¬(153*t+1000*n+194*m-185*v+164*b+285*z+314*i+391*J>48706956/\13*t+100*n+17*m-16*v-44*b+12*z+14*i+24*J>4082978/\1*t+10*n+2*m-2*v-4*b+2*z+2*i+3*J>286552))->(95*t+1000*n+270*m-73*v+300*b+534*z+866*i+91*J>31495551)->(10*t+100*n+26*m-9*v+24*b+52*z+82*i+14*J<=3311249)->Cell t n m v b z i J 1660
 | end1750:(n<=1400)->(¬(153*t+1000*n+194*m-185*v+164*b+285*z+314*i+391*J>48706956/\13*t+100*n+17*m-16*v-44*b+12*z+14*i+24*J>4082978/\1*t+10*n+2*m-2*v-4*b+2*z+2*i+3*J>286552))->(90*t+1000*n+274*m-64*v+338*b+542*z+894*i+61*J>29948230)->(95*t+1000*n+270*m-73*v+300*b+534*z+866*i+91*J<=31495551)->Cell t n m v b z i J 1750
 | end1795:(n<=1400)->(¬(153*t+1000*n+194*m-185*v+164*b+285*z+314*i+391*J>48706956/\13*t+100*n+17*m-16*v-44*b+12*z+14*i+24*J>4082978/\1*t+10*n+2*m-2*v-4*b+2*z+2*i+3*J>286552))->(1*t+10*n+3*m-1*v+4*b+5*z+9*i>332961)->(90*t+1000*n+274*m-64*v+338*b+542*z+894*i+61*J<=29948230)->Cell t n m v b z i J 1795
 | end1820:(n<=1400)->(¬(153*t+1000*n+194*m-185*v+164*b+285*z+314*i+391*J>48706956/\13*t+100*n+17*m-16*v-44*b+12*z+14*i+24*J>4082978/\1*t+10*n+2*m-2*v-4*b+2*z+2*i+3*J>286552))->(86*t+1000*n+278*m-56*v+369*b+548*z+917*i+35*J>28705316)->(1*t+10*n+3*m-1*v+4*b+5*z+9*i<=332961)->Cell t n m v b z i J 1820
 | end1835:(n<=1400)->(¬(153*t+1000*n+194*m-185*v+164*b+285*z+314*i+391*J>48706956/\13*t+100*n+17*m-16*v-44*b+12*z+14*i+24*J>4082978/\1*t+10*n+2*m-2*v-4*b+2*z+2*i+3*J>286552))->(85*t+1000*n+271*m-55*v+376*b+550*z+923*i+366*J>28396517)->(86*t+1000*n+278*m-56*v+369*b+548*z+917*i+35*J<=28705316)->Cell t n m v b z i J 1835
 | end1860:(n<=1400)->(¬(153*t+1000*n+194*m-185*v+164*b+285*z+314*i+391*J>48706956/\13*t+100*n+17*m-16*v-44*b+12*z+14*i+24*J>4082978/\1*t+10*n+2*m-2*v-4*b+2*z+2*i+3*J>286552))->(8*t+100*n+26*m-5*v+39*b+55*z+93*i+37*J>2690446)->(85*t+1000*n+271*m-55*v+376*b+550*z+923*i+366*J<=28396517)->Cell t n m v b z i J 1860
 | end2000:(n<=1400)->(¬(153*t+1000*n+194*m-185*v+164*b+285*z+314*i+391*J>48706956/\13*t+100*n+17*m-16*v-44*b+12*z+14*i+24*J>4082978/\1*t+10*n+2*m-2*v-4*b+2*z+2*i+3*J>286552))->(8*t+100*n+10*m-9*v+39*b+49*z+12*i+37*J>2686129)->(8*t+100*n+26*m-5*v+39*b+55*z+93*i+37*J<=2690446)->Cell t n m v b z i J 2000
set_option maxHeartbeats 2000000 in
theorem cell(t n m v b z i J:ℤ):Cell t n m v b z i J (pick t n m v b z i J):=by
 unfold pick
 by_cases hi:1400<=n
 ·rw[if_pos hi]
  by_cases hh:3*t+10*n+4*m-4*v+8*b+7*z+3*i+6*J<=976639
  ·rw[if_pos hh];exact .mid hi hh
  rw[if_neg hh];exact .top hi hh
 rw[if_neg hi]
 have low:n<=1400:=by omega
 by_cases bad:153*t+1000*n+194*m-185*v+164*b+285*z+314*i+391*J>48706956/\13*t+100*n+17*m-16*v-44*b+12*z+14*i+24*J>4082978/\1*t+10*n+2*m-2*v-4*b+2*z+2*i+3*J>286552
 ·rw[if_pos bad];exact .easy low bad.1 bad.2.1 bad.2.2
 rw[if_neg bad]
 by_cases step:17*t+100*n+20*m-21*v+30*b+36*z+35*i+48*J<=5421993
 ·rw[if_pos step];exact .first low step
 rw[if_neg step]
 by_cases last:8*t+100*n+10*m-9*v+39*b+49*z+12*i+37*J<=2686129
 ·rw[if_pos last];exact .next low (by clear*-step;omega) last
 rw[if_neg last]
 by_cases s0:10*t+100*n+26*m-9*v+24*b+52*z+82*i+14*J>3311249
 ·rw[if_pos s0];exact .end1500 low bad s0
 rw[if_neg s0]
 by_cases s1:95*t+1000*n+270*m-73*v+300*b+534*z+866*i+91*J>31495551
 ·rw[if_pos s1];exact .end1660 low bad s1 (by clear*-s0;omega)
 rw[if_neg s1]
 by_cases s2:90*t+1000*n+274*m-64*v+338*b+542*z+894*i+61*J>29948230
 ·rw[if_pos s2];exact .end1750 low bad s2 (by clear*-s1;omega)
 rw[if_neg s2]
 by_cases s3:1*t+10*n+3*m-1*v+4*b+5*z+9*i>332961
 ·rw[if_pos s3];exact .end1795 low bad s3 (by clear*-s2;omega)
 rw[if_neg s3]
 by_cases s4:86*t+1000*n+278*m-56*v+369*b+548*z+917*i+35*J>28705316
 ·rw[if_pos s4];exact .end1820 low bad s4 (by clear*-s3;omega)
 rw[if_neg s4]
 by_cases s5:85*t+1000*n+271*m-55*v+376*b+550*z+923*i+366*J>28396517
 ·rw[if_pos s5];exact .end1835 low bad s5 (by clear*-s4;omega)
 rw[if_neg s5]
 by_cases s6:8*t+100*n+26*m-5*v+39*b+55*z+93*i+37*J>2690446
 ·rw[if_pos s6];exact .end1860 low bad s6 (by clear*-s5;omega)
 rw[if_neg s6]
 exact .end2000 low bad (by clear*-last;omega) (by clear*-s6;omega)
def angle(w:ℕ):ℕ:=if w<=5 then 1642 else 1970
def rate(w:ℕ):ℕ:=if w<=5 then (if w=5 then 2200 else if w=4 then 1700 else if w=3 then 1500 else 970) else w
def point(w:ℕ)(l c b:ℤ):ℤ:=
 5580*l+5*(angle w:ℤ)*b-4*angle w*c
def lift(w:ℕ)(l c b:ℤ):ℤ:=
 point w l c b+2*rate w*(b-c)
def flat80(o:ℕ):ℕ:=
 (703262048713937476+2*o*(2*o+1)*43000000000)/110460000+1
def rate80(o:ℕ):ℕ:=
 (62750296429500000+2*o*(2*o+1)*430140000)/110460000+1
def pay(w:ℕ)(t n m v b z i J B:ℤ):Prop:=
 if w<=5 then
  31910023656788+121346493*v+(if w=5 then 13085184844+633423583*b else if w=4 then 10058396844+596796102*b else if w=3 then 9064961644+584774437*b else 7032827164+560183363*b) <
   100000000*t+130003752*n+125922976*m+272399808*J+206130184*z+226996932*i+91946*B
 else
  32092948177890+121385446*v+flat80 w+rate80 w*b <
   100000000*t+140283578*n+122905371*m+313944603*J+257564763*z+283527684*i+84346*B
def ready(w:ℕ)(t n m v b z i J:ℤ):Prop:=
 if w<=5 then pay w t n m v b z i J (69000000-8800*z)/\pay w t n m v b z i J (5580*n+10710*b+5520000)
 else pay w t n m v b z i J (97800000-10800*z)
end ProximityPrize.SubmissionBinaryLower.Jet80
