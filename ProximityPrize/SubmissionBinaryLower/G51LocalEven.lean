import ProximityPrize.SubmissionBinaryLower.EvenReal48
set_option autoImplicit false
set_option maxHeartbeats 35000000
set_option maxRecDepth 5200
namespace AstraLog6430
variable {P i b v kd r e w a G c R:ℤ}


private inductive E51 (P:ℤ) : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → Prop where
  | r1 (_:P=128) : E51 P 6329 5658 0 2507 2000 2570 3367 2 652 112 27
  | r2 (_:P=128) : E51 P 9006 5473 0 2553 2000 2613 3327 102 675 3148 19
  | r3 (_:P=128) : E51 P 4638 7974 3686 3957 3000 4017 2065 1 1077 6994 58
  | r4 (_:P=256) : E51 P 8514 5097 95 2507 2000 2590 3327 0 676 2474 26
  | r5 (_:P=512) : E51 P 5630 8543 3009 2525 2000 2598 3329 0 674 1906 23
  | r6 (_:P=1024) : E51 P (-2270) 3340 145 1338 2000 2002 3334 0 668 1065 176
  | r7 (_:2048≤P) (_:2048∣P) : E51 P 3868 3336 532 1336 2000 2000 3336 0 666 532 171

private theorem price51 {V I B A U W F T C J Q:ℤ} (z:E51 P V I B A U W F T C J Q)
    (st:EvenReal48 P i b v kd r e w a G c) (rn0:0≤R) (rb:8*kd-4*w-34-31*i≤R):
    V*v-I*i+B*b≤A*kd+U*r-W*w-F*e+T*(a-a%2)+C*c+J*(if 0<G then e else 0)+Q*R:=by
  rcases st with ⟨⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,kn,so⟩,an,av,cn,hm,hg,cases⟩,gn,zi,zneg,zv,ze,sg⟩
  have pp:0<P:=by cases z <;> omega
  have ae:0≤a-a%2:=by clear * - an;omega
  rcases cases with hw|⟨we,wu,wp,gr⟩
  · have jt:0≤(if 0<G then e else 0):=by clear * - en;split <;> omega
    rcases split48 pp hm with ht|ht|ht
    · have v0:v=1 → e=0 → 2≤r ∧ w≤0:=by
        intro vv ez
        have gz:G=0:=by
          by_contra h
          have:=sg (by omega)
          omega
        exact ⟨(zv gz vv).2.1,(zv gz vv).2.2.1⟩
      have je:i+v+e-1≤(if 0<G then e else 0):=by
        clear * - ii vn iv en eu gn zi zv
        split
        · omega
        have gz:G=0:=by omega
        specialize zi gz
        specialize zv gz
        by_cases vv:v=1
        · have:=zv vv;omega
        by_cases ix:i=1
        · have:=zi ix;omega
        omega
      have cs:3≤r ∨ (r=0 ∧ e=0) ∨ (r=1 ∧ e=1) ∨ (r=2 ∧ e=0):=by clear * - er rn en eu;omega
      clear * - z ii bi bn vn iv en eu kn so ae cn hw ht rn0 jt v0 cs je
      by_cases vv:v=1
      · by_cases ez:e=0
        · have:=v0 vv ez
          cases z <;> omega
        rcases cs with h|h|h|h <;> cases z <;> omega
      clear v0
      rcases cs with h|h|h|h <;> cases z <;> by_cases iz:i=1 <;> omega
    · clear * - z ht so hw ii bn bi iv vn eu rn ae cn jt rn0
      cases z <;> omega
    clear * - z ht so hw ii bn bi iv vn eu rn ae cn jt rn0
    cases z <;> omega
  have gp:0<G:=by clear * - gr pp;omega
  rw [ite_eq_left gp]
  have src:=sg gp
  have gap:=splitU48 pp hm
  clear * - z gap ii bi bn vn iv en eu er an av cn so we wu wp gr src rn0 rb ae
  -- For G = P the middle gap fixes s modulo 10 via the parity of r.
  -- At larger gaps use y modulo 3 and the lower bound on R.
  let s:=2*kd-w+3*i-4*v-b
  let y:=3*r-2*G
  have s0:0≤s:=by unfold s;omega
  have y0:a-i+4*v≤y:=by unfold y;omega
  have yf:5*(a-i)+2*e-2≤3*y:=by unfold y;omega
  have ye:(y-e)%2=0:=by unfold y;clear * - er;omega
  have yt:3*(a-i)+e≤2*y:=by
    clear * - ye y0 yf an ii vn en eu src iv
    clear_value y
    by_cases ix:i=1
    · have ca:a=0∨a=1∨a=2∨a=3∨4≤a:=by omega
      rcases ca with h|h|h|h|h <;> omega
    omega
  have cs:(i=0∧v=0∧b=0∧e=0)∨(i=0∧v=0∧b=0∧e=1)∨(i=0∧v=1∧b=0∧e=1∧a=1)∨
      (i=1∧v=0∧b=0∧e=1)∨(i=1∧v=0∧b=1∧e=1):=by
    clear * - ii bi bn vn iv en eu src av
    by_cases vv:v=1
    · have:=av vv;omega
    omega
  rcases gr with ge|⟨gg,gc⟩
  · rcases gap with lo|mid|hi
    · clear * - z ge lo so we ii bi bn vn iv en eu an cn src rn0 ae
      cases z <;> omega
    · have mo:(s+3*a-3*i+4*v+b+4*P-5*e)%10=0:=by
        unfold s
        clear * - mid ge er we
        omega
      cases z
      · rename_i hp
        have cut:0≤9584*s+3367*a+101*P-16275*e+6691*v-462*i+9584*b+10*(a-a%2):=by
          clear * - hp mo s0 an cs
          clear_value s
          rcases cs with h|h|h|h|h <;> first | omega | (by_cases al:8≤a <;> first | omega | (interval_cases a <;> omega))
        unfold s at cut
        linarith only [cut,mid,we,ge,cn,rn0]
      · rename_i hp
        have cut:0≤9719*s+3327*a-19*P-895*e-6154*v-1792*i+9719*b+510*(a-a%2):=by
          clear * - hp mo s0 an cs
          clear_value s
          rcases cs with h|h|h|h|h <;> first | omega | (by_cases al:8≤a <;> first | omega | (interval_cases a <;> omega))
        unfold s at cut
        linarith only [cut,mid,we,ge,cn,rn0]
      · rename_i hp
        have cut:0≤14931*s+4923*a-231*P+24645*e+36534*v-4923*i-3499*b+5*(a-a%2):=by
          clear * - hp mo s0 an cs
          clear_value s
          rcases cs with h|h|h|h|h <;> first | omega | (by_cases al:8≤a <;> first | omega | (interval_cases a <;> omega))
        unfold s at cut
        linarith only [cut,mid,we,ge,cn,rn0]
      · rename_i hp
        have cut:0≤9604*s+3327*a-19*P-4265*e-4154*v-3327*i+9129*b:=by
          clear * - hp mo s0 an cs
          clear_value s
          rcases cs with h|h|h|h|h <;> first | omega | (by_cases al:8≤a <;> first | omega | (interval_cases a <;> omega))
        unfold s at cut
        linarith only [cut,mid,we,ge,cn,rn0]
      · rename_i hp
        have cut:0≤9648*s+3329*a-13*P-7115*e+10442*v+13771*i-5397*b:=by
          clear * - hp mo s0 an cs
          clear_value s
          rcases cs with h|h|h|h|h <;> first | omega | (by_cases al:8≤a <;> first | omega | (interval_cases a <;> omega))
        unfold s at cut
        linarith only [cut,mid,we,ge,cn,rn0]
      · rename_i hp
        have cut:0≤6678*s+3334*a+2*P-11345*e+38062*v-3334*i+5953*b:=by
          clear * - hp mo s0 an cs
          clear_value s
          rcases cs with h|h|h|h|h <;> first | omega | (by_cases al:8≤a <;> first | omega | (interval_cases a <;> omega))
        unfold s at cut
        linarith only [cut,mid,we,ge,cn,rn0]
      · rename_i hp hp2
        have cut:0≤6672*s+3336*a+8*P-14020*e+7348*v-3336*i+4012*b:=by
          clear * - hp hp2 mo s0 an cs
          clear_value s
          have sp:P=2048 ∨ 4096≤P:=by clear * - hp hp2;omega
          clear hp hp2
          rcases sp with ph|ph <;> rcases cs with h|h|h|h|h <;> by_cases az:a=0 <;> omega
        unfold s at cut
        linarith only [cut,mid,we,ge,cn,rn0]
    · have mo:(y+2*P)%3=0:=by unfold y;clear * - ge;omega
      cases z
      · rename_i hp
        have cut:0≤20248*y-32406*a+191*P-19530*e-37974*v+28926*i+12*(a-a%2)-5508:=by
          clear * - hp mo ye y0 yf yt an cs
          clear_value y
          have yn: -1≤y:=by omega
          rcases cs with h|h|h|h|h <;> first | omega | (by_cases big:20≤y <;> first | omega | (interval_cases y <;> omega))
        unfold y at cut
        linarith only [cut,hi,we,ge,cn,rb]
      · rename_i hp
        have cut:0≤20198*y-32364*a+13*P-1074*e-54036*v+29304*i+612*(a-a%2)-3876:=by
          clear * - hp mo ye y0 yf yt an cs
          clear_value y
          have yn: -1≤y:=by omega
          rcases cs with h|h|h|h|h <;> first | omega | (by_cases big:20≤y <;> first | omega | (interval_cases y <;> omega))
        unfold y at cut
        linarith only [cut,hi,we,ge,cn,rb]
      · rename_i hp
        have cut:0≤32182*y-52020*a+113*P+29574*e-27828*v+37056*i-22116*b+6*(a-a%2)-11832:=by
          clear * - hp mo ye y0 yf yt an cs
          clear_value y
          have yn: -1≤y:=by omega
          rcases cs with h|h|h|h|h <;> first | omega | (by_cases big:20≤y <;> first | omega | (interval_cases y <;> omega))
        unfold y at cut
        linarith only [cut,hi,we,ge,cn,rb]
      · rename_i hp
        have cut:0≤20248*y-32454*a+23*P-5118*e-51084*v+25746*i-570*b-5304:=by
          clear * - hp mo ye y0 yf yt an cs
          clear_value y
          have yn: -1≤y:=by omega
          rcases cs with h|h|h|h|h <;> first | omega | (by_cases big:20≤y <;> first | omega | (interval_cases y <;> omega))
        unfold y at cut
        linarith only [cut,hi,we,ge,cn,rb]
      · rename_i hp
        have cut:0≤20216*y-32394*a+25*P-8538*e-33780*v+46980*i-18054*b-4692:=by
          clear * - hp mo ye y0 yf yt an cs
          clear_value y
          have yn: -1≤y:=by omega
          rcases cs with h|h|h|h|h <;> omega
        unfold y at cut
        linarith only [cut,hi,we,ge,cn,rb]
      · rename_i hp
        have cut:0≤20396*y-32712*a+82*P-13614*e+13620*v-12696*i-870*b-35904:=by
          clear * - hp mo ye y0 yf yt an cs
          clear_value y
          have yn: -1≤y:=by omega
          rcases cs with h|h|h|h|h <;> first | omega | (by_cases big:20≤y <;> first | omega | (interval_cases y <;> omega))
        unfold y at cut
        linarith only [cut,hi,we,ge,cn,rb]
      · rename_i hp hp2
        have cut:0≤20184*y-32328*a+48*P-16824*e-23208*v-11790*i-3192*b-34884:=by
          clear * - hp mo ye y0 yf yt an cs
          clear_value y
          have yn: -1≤y:=by omega
          rcases cs with h|h|h|h|h <;> omega
        unfold y at cut
        linarith only [cut,hi,we,ge,cn,rb]
  unfold y at yt
  clear * - z gg gc ii bi bn vn iv en eu an cn so we wu wp src rn0 ae yt av
  by_cases vv:v=1
  · have:=av vv
    cases z <;> omega
  cases z <;> omega

theorem evenRate51_1 (hp:P=128) (st:EvenReal48 P i b v kd r e w a G c)
    (rn0:0≤R) (rb:8*kd-4*w-34-31*i≤R):
    6329*v-5658*i+0*b≤2507*kd+2000*r-2570*w-3367*e+2*(a-a%2)+652*c+112*(if 0<G then e else 0)+27*R:=
  price51 (.r1 hp) st rn0 rb

theorem evenRate51_2 (hp:P=128) (st:EvenReal48 P i b v kd r e w a G c)
    (rn0:0≤R) (rb:8*kd-4*w-34-31*i≤R):
    9006*v-5473*i+0*b≤2553*kd+2000*r-2613*w-3327*e+102*(a-a%2)+675*c+3148*(if 0<G then e else 0)+19*R:=
  price51 (.r2 hp) st rn0 rb

theorem evenRate51_3 (hp:P=128) (st:EvenReal48 P i b v kd r e w a G c)
    (rn0:0≤R) (rb:8*kd-4*w-34-31*i≤R):
    4638*v-7974*i+3686*b≤3957*kd+3000*r-4017*w-2065*e+1*(a-a%2)+1077*c+6994*(if 0<G then e else 0)+58*R:=
  price51 (.r3 hp) st rn0 rb

theorem evenRate51_4 (hp:P=256) (st:EvenReal48 P i b v kd r e w a G c)
    (rn0:0≤R) (rb:8*kd-4*w-34-31*i≤R):
    8514*v-5097*i+95*b≤2507*kd+2000*r-2590*w-3327*e+0*(a-a%2)+676*c+2474*(if 0<G then e else 0)+26*R:=
  price51 (.r4 hp) st rn0 rb

theorem evenRate51_5 (hp:P=512) (st:EvenReal48 P i b v kd r e w a G c)
    (rn0:0≤R) (rb:8*kd-4*w-34-31*i≤R):
    5630*v-8543*i+3009*b≤2525*kd+2000*r-2598*w-3329*e+0*(a-a%2)+674*c+1906*(if 0<G then e else 0)+23*R:=
  price51 (.r5 hp) st rn0 rb

theorem evenRate51_6 (hp:P=1024) (st:EvenReal48 P i b v kd r e w a G c)
    (rn0:0≤R) (rb:8*kd-4*w-34-31*i≤R):
    (-2270)*v-3340*i+145*b≤1338*kd+2000*r-2002*w-3334*e+0*(a-a%2)+668*c+1065*(if 0<G then e else 0)+176*R:=
  price51 (.r6 hp) st rn0 rb

theorem evenRate51_7 (hp:2048≤P) (hp2:2048∣P) (st:EvenReal48 P i b v kd r e w a G c)
    (rn0:0≤R) (rb:8*kd-4*w-34-31*i≤R):
    3868*v-3336*i+532*b≤1336*kd+2000*r-2000*w-3336*e+0*(a-a%2)+666*c+532*(if 0<G then e else 0)+171*R:=
  price51 (.r7 hp hp2) st rn0 rb

end AstraLog6430
