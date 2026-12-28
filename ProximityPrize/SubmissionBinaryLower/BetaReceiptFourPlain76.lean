import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.CutSumF
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def wjg:Rate:=⟨6231243,3014490,3936928,1003588,56791,383376,224671⟩
private theorem zgZ {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 <= l/\l <= 4):
 0  <=  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((wci 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6231243:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have f:=s.fl lev.2
 have az:=f.az (by (first|lia +qlia|omega))
 have sz:=f.sz (by (first|lia +qlia|omega))
 have rz:=f.rz (by (first|lia +qlia|omega))
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;(first|lia +qlia|omega)
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by (first|lia +qlia|omega)
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by (first|lia +qlia|omega)
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by (first|lia +qlia|omega)
 have f5:0 <= a-(a%2):=by clear*-ha;(first|lia +qlia|omega)
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;(first|lia +qlia|omega)
 have f7:0 <= a:=by clear*-ha;(first|lia +qlia|omega)
 have f9:0 <= i:=by clear*-hn;(first|lia +qlia|omega)
 have f10:0 <= m:=by clear*-mn;(first|lia +qlia|omega)
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;(first|lia +qlia|omega)
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by (first|lia +qlia|omega)
 have f13:0 <= H+1:=by clear*-mh;(first|lia +qlia|omega)
 have f14:0 <= (8*a+20*ρ-8*τ)+12:=by clear*-d;(first|lia +qlia|omega)
 have f15:0 <= (wci 4 τ):=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f16:0 <= (wci 4 τ)-τ+4:=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f17:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 4 τ)-τ:=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f18:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have f19:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have f20:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+16\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+20:=by clear*-hp;(first|lia +qlia|omega)
 have f21:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+13:=by clear*-pol;(first|lia +qlia|omega)
 have f24:0 <= τ-4*(τ/4)/\0 <= -(τ-4*(τ/4)):=by clear*-dv;(first|lia +qlia|omega)
 have f25:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-az;(first|lia +qlia|omega)
 have f26:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-sz;(first|lia +qlia|omega)
 have f27:0 <= (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0 <= -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):=by clear*-hrz;(first|lia +qlia|omega)
 have f98:0 <= (wci 4 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;(first|lia +qlia|omega)
 have f112:0 <= τ:=by exact s.ht
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 4 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 by_contra! bad64
 have bad:0 <= -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((wci 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6231243):=by clear*-bad64;(first|lia +qlia|omega)
 obtain f19|f19:=f19
 ·try (have:=hp (by (first|lia +qlia|omega)));unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega)
 ·obtain hh1|hh1:=lt_or_ge (τ/2) 1
  ·linarith only[f11,f19,hh1]
  ·obtain hh2|hh2:=lt_or_ge (τ/4) 1
   ·linarith only[f11,f24,hh1,hh2]
   ·obtain hh3|hh3:=lt_or_ge (ρ/2) 1
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1)
     ·obtain f17|f17|f17:=f17
      ·linarith only[f12,f13,f14,f17,f19,f27,f6,hh3,hh4]
      ·obtain f20|f20|f20|f20:=f20
       ·linarith only[f19,f20]
       ·linarith only[bad,f10,f12,f14,f16,f17,f18,f20,f4,f9,hh3]
       ·linarith only[bad,f10,f12,f13,f16,f17,f18,f20,f4,f9,hh3]
       ·linarith only[bad,f10,f12,f13,f16,f17,f18,f20,f4,f9,hh3]
      ·try (have:=hp (by (first|lia +qlia|omega)));unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega)
     ·obtain hh5|hh5:=lt_or_ge H 3
      ·obtain hh6|hh6:=lt_or_ge a 1
       ·linarith only[bad,f10,f15,f18,f24,f27,f5,f6,f9,hh2,hh4,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (t/2) 1
        ·linarith only[f13,f19,f26,f6,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) (-2)
         ·obtain hh9|hh9:=lt_or_ge τ 5
          ·linarith only[f14,f19,f25,hh6,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 3
           ·linarith only[f11,hh10,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/4) 2
            ·linarith only[f11,f24,hh10,hh11]
            ·obtain f17|f17|f17:=f17
             ·linarith only[f17,f24,hh11]
             ·obtain f20|f20|f20|f20:=f20
              ·linarith only[f19,f20]
              ·linarith only[bad,f10,f13,f16,f17,f18,f20,f27,f4,f6,f9,hh4]
              ·linarith only[bad,f10,f13,f16,f17,f18,f20,f27,f4,f6,f9,hh4]
              ·linarith only[bad,f10,f13,f16,f17,f18,f20,f27,f4,f6,f9,hh4]
             ·try (have:=hp (by (first|lia +qlia|omega)));unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega)
         ·obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
          ·linarith only[f25,f26,f27,hh7,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge ρ 1
           ·obtain f20|f20|f20|f20:=f20
            ·linarith only[f19,f20]
            ·obtain hh12|hh12:=lt_or_ge t 4
             ·obtain hh13|hh13:=lt_or_ge (t/2) 2
              ·linarith only[f13,f24,f26,f27,f6,hh10,hh13,hh2,hh9]
              ·linarith only[f26,hh12,hh13]
             ·linarith only[bad,f10,f15,f16,f18,f20,f4,f6,f9,hh12,hh5]
            ·linarith only[bad,f10,f13,f15,f18,f19,f20,f4,f9,hh10]
            ·linarith only[bad,f10,f13,f15,f18,f20,f24,f27,f4,f6,f9,hh2,hh9]
           ·linarith only[bad,f10,f13,f16,f18,f25,f26,f4,f6,f9,hh10,hh7,hh8]
      ·try (have:=hp (by (first|lia +qlia|omega)));unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega)
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) (-2)
     ·obtain hh5|hh5:=lt_or_ge τ 5
      ·linarith only[f12,f19,f25,f7,hh3,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (τ/2) 3
       ·linarith only[f11,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (τ/4) 2
        ·linarith only[f11,f24,hh6,hh7]
        ·obtain f17|f17|f17:=f17
         ·linarith only[f17,f24,hh7]
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 5
          ·linarith only[f11,f17,hh9]
          ·obtain hh10|hh10:=lt_or_ge (τ/4) 3
           ·linarith only[f11,f24,hh10,hh9]
           ·obtain hh11|hh11:=lt_or_ge (ρ/2) 2
            ·obtain f20|f20|f20|f20:=f20
             ·linarith only[f19,f20]
             ·linarith only[bad,f10,f12,f14,f16,f18,f20,f24,f4,f9,hh10,hh11]
             ·linarith only[bad,f10,f12,f13,f16,f18,f20,f24,f4,f9,hh10,hh11]
             ·linarith only[bad,f10,f12,f13,f16,f18,f20,f24,f4,f9,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) (-9)
             ·obtain hh13|hh13:=lt_or_ge ρ 5
              ·obtain f20|f20|f20|f20:=f20
               ·linarith only[f19,f20]
               ·linarith only[bad,f10,f14,f16,f19,f20,f25,f4,f9,hh12,hh13]
               ·linarith only[f13,f14,f19,f20,f25,hh12,hh13]
               ·linarith only[f14,f19,f20,f25,hh12,hh13]
              ·obtain hh14|hh14:=lt_or_ge (a+y+ρ-2*τ) (-20)
               ·obtain hh15|hh15:=lt_or_ge τ 14
                ·linarith only[bad,f10,f13,f16,f18,f5,f7,f9,hh13,hh15]
                ·obtain hh16|hh16:=lt_or_ge (τ/4) 4
                 ·linarith only[f24,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (ρ/2) 3
                  ·obtain f20|f20|f20|f20:=f20
                   ·linarith only[f19,f20]
                   ·linarith only[bad,f10,f12,f16,f18,f20,f24,f4,f5,f9,hh16,hh17]
                   ·linarith only[bad,f10,f13,f16,f18,f20,f24,f4,f7,f9,hh16]
                   ·linarith only[bad,f10,f12,f13,f16,f18,f20,f24,f4,f9,hh16,hh17]
                  ·obtain hh18|hh18:=lt_or_ge (a+y+ρ-2*τ) (-25)
                   ·obtain hh19|hh19:=lt_or_ge τ 17
                    ·linarith only[bad,f10,f12,f13,f16,f18,f5,f7,f9,hh17,hh19]
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 9
                     ·linarith only[f11,hh19,hh20]
                     ·obtain f20|f20|f20|f20:=f20
                      ·linarith only[f19,f20]
                      ·linarith only[bad,f10,f11,f13,f14,f16,f18,f20,f5,f9,hh20]
                      ·linarith only[bad,f10,f11,f13,f16,f18,f20,f5,f9,hh13,hh20]
                      ·linarith only[bad,f10,f11,f13,f16,f18,f20,f5,f9,hh13,hh20]
                   ·linarith only[bad,f10,f12,f13,f16,f18,f5,f7,f9,hh17,hh18]
               ·linarith only[bad,f10,f13,f16,f18,f5,f7,f9,hh13,hh14]
             ·obtain hh13|hh13:=lt_or_ge a 1
              ·linarith only[bad,f10,f13,f16,f18,f24,f25,f5,f9,hh10,hh12,hh13]
              ·obtain hh14|hh14:=lt_or_ge t 1
               ·linarith only[f13,f19,f6,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge (t/2) 1
                ·linarith only[f26,hh14,hh15]
                ·linarith only[bad,f10,f12,f13,f16,f18,f25,f26,f4,f6,f9,hh11,hh12,hh15]
         ·linarith only[bad,f10,f12,f13,f14,f17,f18,f4,f5,f9,hh3]
     ·linarith only[bad,f10,f12,f13,f15,f18,f24,f25,f4,f9,hh2,hh3,hh4]
private theorem zhm {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 <= l/\l <= 4):
 0  <=  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((wci 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3014490:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 have pay:=s.one rfl
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have f:=s.fl lev.2
 have az:=f.az (by (first|lia +qlia|omega))
 have sz:=f.sz (by (first|lia +qlia|omega))
 have rz:=f.rz (by (first|lia +qlia|omega))
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;(first|lia +qlia|omega)
 have hit (h₀:τ=4) (h₁:a=3) (h₂:ρ=0) (h₃:H=4):1 <= m:=s.hit rfl h₀ h₁ h₂ h₃ lev.1 lev.2
 have hard (h₀:8 <= τ) (h₁:8*a+20*ρ-8*τ= -8) (h₂:t+((a+y+ρ-2*τ+t)/2)<0):
    (t+((a+y+ρ-2*τ+t)/2))%4=0:=
  (s.hard lev.2 h₀ (.inl ⟨rfl,h₁⟩)).odd lev.1 h₂
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by (first|lia +qlia|omega)
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by (first|lia +qlia|omega)
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by (first|lia +qlia|omega)
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by (first|lia +qlia|omega)
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by (first|lia +qlia|omega)
 have f5:0 <= a-(a%2):=by clear*-ha;(first|lia +qlia|omega)
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;(first|lia +qlia|omega)
 have f7:0 <= a:=by clear*-ha;(first|lia +qlia|omega)
 have f8:0 <= τ:=by clear*-ht;(first|lia +qlia|omega)
 have f9:0 <= i:=by clear*-hn;(first|lia +qlia|omega)
 have f10:0 <= m:=by clear*-mn;(first|lia +qlia|omega)
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;(first|lia +qlia|omega)
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by (first|lia +qlia|omega)
 have f13:0 <= H+1:=by clear*-mh;(first|lia +qlia|omega)
 have f14:0 <= (8*a+20*ρ-8*τ)+8:=by clear*-d;(first|lia +qlia|omega)
 have f15:0 <= (wci 4 τ):=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f16:0 <= (wci 4 τ)-τ+4:=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f17:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 4 τ)-τ:=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f18:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have f19:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have f20:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+12\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-hp;(first|lia +qlia|omega)
 have f21:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+11:=by clear*-pol;(first|lia +qlia|omega)
 have f24:0 <= 1-a\/0 <= -H\/0 <= 3-τ\/0 <= i-1:=by clear*-pay;(first|lia +qlia|omega)
 have f25:0 <= (8*a+20*ρ-8*τ)+7\/0 <= H-a-1/\0 <= τ-1:=by clear*-d pos;(first|lia +qlia|omega)
 have f30:0 <= τ-4*(τ/4)/\0 <= -(τ-4*(τ/4)):=by clear*-dv;(first|lia +qlia|omega)
 have f31:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-az;(first|lia +qlia|omega)
 have f32:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-sz;(first|lia +qlia|omega)
 have f33:0 <= (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0 <= -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):=by clear*-hrz;(first|lia +qlia|omega)
 have f34:0 <= 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t/\0 <= -(2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t):=by clear*-hrz;(first|lia +qlia|omega)
 have f35:0 <= (8*a+20*ρ-8*τ)+7\/0 <= 7-τ\/0 <= t+((a+y+ρ-2*τ+t)/2)\/0 <= t+((a+y+ρ-2*τ+t)/2)-4*((t+(a+y+ρ-2*τ+t)/2)/4)/\0 <= 4*((t+(a+y+ρ-2*τ+t)/2)/4)-t-((a+y+ρ-2*τ+t)/2):=by clear*-hard d;(first|lia +qlia|omega)
 have f36:0 <= τ-(5)\/0 <= (3)-τ\/0 <= a-(4)\/0 <= (2)-a\/0 <= ρ-(1)\/0 <= (-1)-ρ\/0 <= H-(5)\/0 <= (3)-H\/0 <= m-1:=by clear*-hit;(first|lia +qlia|omega)
 have f98:0 <= (wci 4 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;(first|lia +qlia|omega)
 have f112:0 <= τ:=by exact s.ht
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 4 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 by_contra! bad64
 have bad:0 <= -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((wci 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3014490):=by clear*-bad64;(first|lia +qlia|omega)
 obtain f19|f19:=f19
 ·obtain hh1|hh1:=lt_or_ge t 0
  ·linarith only[f13,f18,f6,f7,hh1]
  ·obtain f25|f25:=f25
   ·obtain hh3|hh3:=lt_or_ge ρ 0
    ·obtain hh4|hh4:=lt_or_ge (ρ/2) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ+t)/2) 1
      ·linarith only[f13,f18,f19,f25,f34,f6,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 1
       ·linarith only[f13,f18,f19,f25,f33,f6,hh3,hh6]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·linarith only[bad,f10,f15,f19,f25,f3,f33,f4,f6,f8,f9,hh6,hh7]
        ·obtain f21|f21:=f21
         ·linarith only[f19,f21]
         ·obtain hh9|hh9:=lt_or_ge H 0
          ·obtain hh10|hh10:=lt_or_ge (a+y+ρ-2*τ) 3
           ·linarith only[f18,f19,f25,f33,f6,hh10,hh6,hh9]
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
            ·linarith only[f18,f19,f25,f3,f31,f4,hh11,hh7]
            ·obtain hh12|hh12:=lt_or_ge (ρ/2) (-1)
             ·obtain hh13|hh13:=lt_or_ge (t/2) 2
              ·linarith only[bad,f10,f13,f15,f19,f31,f32,f4,f6,f8,f9,hh11,hh13]
              ·obtain hh14|hh14:=lt_or_ge (2*a+5*ρ-2*τ) 0
               ·linarith only[f19,f21,f32,f6,hh13,hh14,hh9]
               ·try (have:=hp (by (first|lia +qlia|omega)));unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega)
             ·linarith only[bad,f10,f12,f13,f15,f19,f31,f4,f8,f9,hh11,hh12]
          ·try (have:=hp (by (first|lia +qlia|omega)));unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega)
     ·linarith only[f12,hh3,hh4]
    ·linarith only[bad,f10,f13,f15,f19,f4,f7,f9,hh3]
   ·linarith only[f19,f25]
 ·obtain f25|f25:=f25
  ·obtain hh2|hh2:=lt_or_ge (τ/2) 1
   ·linarith only[f11,f19,hh2]
   ·obtain hh3|hh3:=lt_or_ge (τ/4) 1
    ·linarith only[f11,f30,hh2,hh3]
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1)
     ·obtain hh5|hh5:=lt_or_ge τ 6
      ·linarith only[f13,f19,f25,f33,f6,f7,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (τ/4) 2
       ·linarith only[f30,hh5,hh6]
       ·obtain f17|f17|f17:=f17
        ·linarith only[f17,f30,hh6]
        ·obtain hh8|hh8:=lt_or_ge (τ/2) 5
         ·linarith only[f11,f17,hh8]
         ·obtain hh9|hh9:=lt_or_ge (τ/4) 3
          ·linarith only[f11,f30,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge ρ 5
           ·obtain f20|f20|f20|f20:=f20
            ·linarith only[f19,f20]
            ·obtain hh12|hh12:=lt_or_ge (ρ/2) 2
             ·linarith only[bad,f10,f12,f16,f18,f20,f25,f30,f4,f9,hh12,hh9]
             ·obtain hh13|hh13:=lt_or_ge (t/2) 1
              ·linarith only[f13,f19,f25,f30,f32,f6,hh10,hh13,hh9]
              ·obtain f24|f24|f24|f24:=f24
               ·linarith only[f24,f25,f30,hh10,hh9]
               ·obtain hh15|hh15:=lt_or_ge τ 13
                ·linarith only[bad,f10,f12,f16,f18,f24,f32,f4,f6,f9,hh12,hh13,hh15]
                ·obtain hh16|hh16:=lt_or_ge (τ/2) 7
                 ·linarith only[f11,hh15,hh16]
                 ·linarith only[bad,f10,f11,f16,f18,f20,f24,f4,f9,hh10,hh16]
               ·linarith only[f24,hh5]
               ·obtain hh15|hh15:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
                ·linarith only[f25,hh15]
                ·obtain hh16|hh16:=lt_or_ge a 2
                 ·linarith only[f25,f30,hh10,hh16,hh9]
                 ·obtain hh17|hh17:=lt_or_ge (a/2) 1
                  ·linarith only[f3,f4,hh16,hh17]
                  ·obtain hh18|hh18:=lt_or_ge (a/2) 2
                   ·obtain hh19|hh19:=lt_or_ge ((a+y+ρ-2*τ)/2) (-8)
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 7
                     ·linarith only[f11,f12,f19,f31,hh12,hh16,hh19,hh20]
                     ·linarith only[f11,f25,f3,f4,hh10,hh18,hh20]
                    ·linarith only[bad,f10,f16,f18,f24,f3,f30,f31,f32,f4,f6,hh13,hh18,hh19,hh9]
                   ·linarith only[bad,f10,f12,f13,f16,f18,f20,f24,f3,f4,hh12,hh18]
            ·linarith only[bad,f10,f13,f16,f18,f20,f30,f4,f9,hh10,hh9]
            ·linarith only[bad,f10,f13,f16,f18,f20,f30,f4,f9,hh10,hh9]
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ+t)/4) (-4)
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 7
             ·linarith only[f11,f13,f19,f33,f6,f7,hh10,hh11,hh12]
             ·obtain hh13|hh13:=lt_or_ge (τ/4) 4
              ·linarith only[f11,f30,hh12,hh13]
              ·obtain hh14|hh14:=lt_or_ge (ρ/2) 3
               ·obtain f20|f20|f20|f20:=f20
                ·linarith only[f19,f20]
                ·linarith only[bad,f10,f12,f16,f18,f20,f25,f30,f4,f9,hh13,hh14]
                ·linarith only[bad,f10,f12,f13,f16,f18,f20,f30,f4,f9,hh13,hh14]
                ·linarith only[bad,f10,f12,f13,f16,f18,f20,f30,f4,f9,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) (-12)
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ+t)/4) (-6)
                 ·obtain hh17|hh17:=lt_or_ge (τ/4) 5
                  ·linarith only[f19,f25,f30,f31,f7,hh15,hh17]
                  ·obtain hh18|hh18:=lt_or_ge ρ 8
                   ·obtain f20|f20|f20|f20:=f20
                    ·linarith only[f19,f20]
                    ·linarith only[bad,f10,f16,f18,f20,f25,f30,f4,f9,hh17,hh18]
                    ·linarith only[bad,f10,f13,f16,f18,f20,f30,f4,f9,hh17,hh18]
                    ·linarith only[bad,f10,f13,f16,f18,f20,f30,f4,f9,hh17,hh18]
                   ·obtain hh19|hh19:=lt_or_ge (ρ/2) 4
                    ·linarith only[f12,hh18,hh19]
                    ·obtain hh20|hh20:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
                     ·linarith only[f25,hh20]
                     ·obtain hh21|hh21:=lt_or_ge (τ/2) 11
                      ·linarith only[bad,f10,f11,f13,f16,f18,f5,f7,f9,hh18,hh21]
                      ·obtain hh22|hh22:=lt_or_ge (τ/4) 6
                       ·linarith only[f11,f30,hh21,hh22]
                       ·try (have:=hp (by (first|lia +qlia|omega)));unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega)
                 ·linarith only[bad,f10,f12,f13,f16,f18,f31,f33,f4,f6,f9,hh14,hh15,hh16]
                ·obtain hh16|hh16:=lt_or_ge a 1
                 ·linarith only[bad,f10,f13,f16,f18,f30,f31,f5,f9,hh13,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge t 1
                  ·linarith only[f13,f19,f6,hh16,hh17]
                  ·obtain hh18|hh18:=lt_or_ge (t/2) 1
                   ·linarith only[f32,hh17,hh18]
                   ·linarith only[bad,f10,f12,f13,f16,f18,f31,f32,f4,f6,f9,hh14,hh15,hh18]
            ·linarith only[bad,f10,f13,f16,f18,f33,f4,f5,f6,f9,hh10,hh11]
        ·try (have:=hp (by (first|lia +qlia|omega)));unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega)
     ·obtain hh5|hh5:=lt_or_ge ρ 2
      ·obtain hh6|hh6:=lt_or_ge a 1
       ·linarith only[f25,f30,hh3,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 1
        ·obtain hh8|hh8:=lt_or_ge (t/2) 1
         ·linarith only[f13,f19,f32,f6,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ)/2) (-2)
          ·linarith only[f19,f25,f3,f31,f4,hh5,hh7,hh9]
          ·linarith only[f18,f3,f30,f31,f4,hh3,hh5,hh7,hh9]
        ·obtain hh8|hh8:=lt_or_ge (t/2) 1
         ·linarith only[f13,f19,f3,f32,f4,f6,hh7,hh8]
         ·obtain f24|f24|f24|f24:=f24
          ·linarith only[f24,f3,f4,hh7]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
           ·obtain f20|f20|f20|f20:=f20
            ·linarith only[f19,f20]
            ·obtain hh12|hh12:=lt_or_ge ρ 1
             ·linarith only[f19,f20,f24,f31,hh10,hh12]
             ·obtain hh13|hh13:=lt_or_ge τ 5
              ·linarith only[f24,f31,f32,f6,hh10,hh12,hh13,hh8]
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 3
               ·linarith only[f11,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge (τ/4) 2
                ·linarith only[f11,f30,hh14,hh15]
                ·linarith only[bad,f10,f16,f18,f20,f24,f30,f4,f9,hh15,hh5]
            ·linarith only[bad,f10,f13,f16,f19,f20,f3,f31,f32,f6,f9,hh10,hh7,hh8]
            ·linarith only[f19,f20,f24,f31,f32,f6,hh10,hh8]
           ·obtain hh11|hh11:=lt_or_ge (a/2) 2
            ·linarith only[f18,f3,f30,f31,f4,hh10,hh11,hh3,hh5]
            ·obtain hh12|hh12:=lt_or_ge (ρ/2) 1
             ·obtain hh13|hh13:=lt_or_ge (2*a+5*ρ-2*τ) 5
              ·obtain hh14|hh14:=lt_or_ge ρ 1
               ·obtain f20|f20|f20|f20:=f20
                ·linarith only[f19,f20]
                ·obtain hh16|hh16:=lt_or_ge (t/2) 2
                 ·linarith only[f13,f30,f31,f32,f6,hh10,hh14,hh16,hh3]
                 ·obtain hh17|hh17:=lt_or_ge ρ 0
                  ·linarith only[bad,f10,f15,f18,f20,f24,f30,f4,f9,hh17,hh3]
                  ·try (have:=hp (by (first|lia +qlia|omega)));unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega)
                ·linarith only[bad,f10,f13,f15,f18,f20,f3,f30,f4,f9,hh11,hh3]
                ·linarith only[bad,f10,f13,f15,f18,f20,f30,f4,f9,hh14,hh3]
               ·linarith only[bad,f10,f13,f16,f18,f3,f31,f4,f9,hh10,hh11,hh14]
              ·obtain hh14|hh14:=lt_or_ge a 5
               ·linarith only[bad,f10,f13,f15,f18,f3,f30,f31,f9,hh10,hh11,hh14,hh3]
               ·obtain hh15|hh15:=lt_or_ge t 3
                ·linarith only[f13,f19,f6,hh14,hh15]
                ·obtain hh16|hh16:=lt_or_ge (t/2) 2
                 ·linarith only[f32,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge a 8
                  ·linarith only[bad,f10,f15,f16,f18,f32,f4,f6,f9,hh13,hh16,hh17]
                  ·obtain f20|f20|f20|f20:=f20
                   ·linarith only[f19,f20]
                   ·try (have:=hp (by (first|lia +qlia|omega)));unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega)
                   ·linarith only[bad,f10,f13,f15,f18,f20,f30,f4,f9,hh17,hh3]
                   ·linarith only[bad,f10,f13,f15,f18,f20,f30,f4,f9,hh17,hh3]
             ·linarith only[f12,hh12,hh5]
          ·linarith only[f24,f30,hh3]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 3
            ·linarith only[f11,f19,f25,f3,f32,f33,f4,hh10,hh11,hh7,hh8]
            ·obtain hh12|hh12:=lt_or_ge (τ/4) 2
             ·linarith only[f11,f30,hh11,hh12]
             ·obtain f17|f17|f17:=f17
              ·linarith only[f17,f30,hh12]
              ·obtain f20|f20|f20|f20:=f20
               ·linarith only[f19,f20]
               ·linarith only[bad,f10,f16,f17,f18,f20,f24,f33,f4,f6,hh4,hh5]
               ·linarith only[f13,f17,f19,f20,f33,f6,hh10,hh5]
               ·linarith only[f13,f17,f19,f20,f33,f6,hh10,hh5]
              ·try (have:=hp (by (first|lia +qlia|omega)));unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega)
           ·obtain f36|f36|f36|f36|f36|f36|f36|f36|f36:=f36
            ·obtain hh12|hh12:=lt_or_ge (τ/2) 3
             ·linarith only[f11,f36,hh12]
             ·obtain hh13|hh13:=lt_or_ge (τ/4) 2
              ·linarith only[f11,f30,hh12,hh13]
              ·obtain f17|f17|f17:=f17
               ·linarith only[f17,f30,hh13]
               ·obtain f20|f20|f20|f20:=f20
                ·linarith only[f19,f20]
                ·linarith only[bad,f10,f13,f16,f17,f18,f20,f24,f33,f4,f6,hh10]
                ·linarith only[bad,f10,f13,f16,f17,f18,f20,f24,f33,f4,f6,hh10]
                ·linarith only[bad,f10,f13,f16,f17,f18,f20,f24,f33,f4,f6,hh10]
               ·try (have:=hp (by (first|lia +qlia|omega)));unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega)
            ·linarith only[f30,f36,hh3]
            ·obtain hh12|hh12:=lt_or_ge (a/2) 2
             ·linarith only[f3,f36,f4,hh12]
             ·obtain hh13|hh13:=lt_or_ge (ρ/2) 1
              ·obtain hh14|hh14:=lt_or_ge (2*a+5*ρ-2*τ) 5
               ·obtain hh15|hh15:=lt_or_ge t 3
                ·linarith only[bad,f10,f13,f15,f18,f24,f3,f30,f33,f6,hh10,hh12,hh15,hh3]
                ·obtain hh16|hh16:=lt_or_ge (a/2) 3
                 ·obtain hh17|hh17:=lt_or_ge (t/2) 2
                  ·linarith only[f32,hh15,hh17]
                  ·obtain hh18|hh18:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 1
                   ·obtain hh19|hh19:=lt_or_ge τ 5
                    ·linarith only[f19,f25,f32,f33,f36,hh17,hh18,hh19]
                    ·obtain f20|f20|f20|f20:=f20
                     ·linarith only[f19,f20]
                     ·obtain hh21|hh21:=lt_or_ge (τ/2) 3
                      ·linarith only[f11,hh19,hh21]
                      ·linarith only[bad,f10,f11,f16,f18,f24,f25,f3,f33,f4,f6,hh10,hh16,hh21]
                     ·linarith only[f13,f19,f20,f33,f36,f6,hh18,hh5]
                     ·linarith only[f13,f19,f20,f33,f36,f6,hh18]
                   ·linarith only[bad,f10,f15,f18,f24,f25,f3,f30,f33,f4,f6,hh16,hh18,hh3]
                 ·obtain f20|f20|f20|f20:=f20
                  ·linarith only[f19,f20]
                  ·obtain hh18|hh18:=lt_or_ge ρ 0
                   ·linarith only[bad,f10,f15,f18,f20,f24,f25,f3,f4,hh16,hh18]
                   ·obtain hh19|hh19:=lt_or_ge (t/2) 2
                    ·linarith only[f32,hh15,hh19]
                    ·try (have:=hp (by (first|lia +qlia|omega)));unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega)
                  ·linarith only[f13,f20,f30,f36,hh14,hh3]
                  ·linarith only[bad,f10,f13,f15,f18,f20,f24,f3,f30,hh14,hh16,hh3]
               ·obtain hh15|hh15:=lt_or_ge t 3
                ·linarith only[bad,f10,f13,f15,f18,f24,f3,f30,f33,f6,hh10,hh12,hh15,hh3]
                ·obtain hh16|hh16:=lt_or_ge (a/2) 3
                 ·linarith only[bad,f10,f15,f16,f18,f24,f3,f4,f6,hh14,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge t 4
                  ·try (have:=hp (by (first|lia +qlia|omega)));unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega)
                  ·obtain f20|f20|f20|f20:=f20
                   ·linarith only[f19,f20]
                   ·obtain hh19|hh19:=lt_or_ge a 8
                    ·linarith only[bad,f10,f15,f16,f18,f24,f4,f6,hh14,hh17,hh19]
                    ·linarith only[bad,f10,f13,f15,f16,f18,f20,f24,f4,hh19]
                   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f24,f4,f6,hh17]
                   ·linarith only[bad,f10,f13,f15,f18,f20,f24,f30,f4,f6,hh17,hh3]
              ·linarith only[f12,hh13,hh5]
            ·linarith only[bad,f10,f15,f18,f24,f25,f3,f30,f33,f36,f6,hh10,hh3,hh7]
            ·obtain hh12|hh12:=lt_or_ge (2*a+5*ρ-2*τ) 5
             ·linarith only[bad,f10,f15,f18,f24,f30,f33,f36,f4,f6,hh10,hh12,hh3]
             ·obtain hh13|hh13:=lt_or_ge (a%2) 1
              ·linarith only[bad,f10,f13,f15,f16,f18,f24,f33,f36,f6,hh10,hh13]
              ·obtain hh14|hh14:=lt_or_ge (a/2) 2
               ·linarith only[bad,f10,f15,f18,f24,f3,f30,f33,f36,f4,f6,hh10,hh14,hh3]
               ·obtain hh15|hh15:=lt_or_ge t 3
                ·linarith only[f13,f19,f3,f6,hh13,hh14,hh15]
                ·linarith only[bad,f10,f13,f16,f18,f24,f33,f36,f4,f6,hh10,hh15]
            ·obtain f20|f20|f20|f20:=f20
             ·linarith only[f19,f20]
             ·linarith only[bad,f10,f15,f18,f20,f24,f25,f30,f36,f4,hh3]
             ·linarith only[bad,f10,f13,f15,f18,f20,f24,f30,f36,f4,hh3]
             ·linarith only[bad,f10,f13,f15,f18,f20,f24,f30,f36,f4,hh3]
            ·try (have:=hp (by (first|lia +qlia|omega)));unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega)
            ·obtain hh12|hh12:=lt_or_ge (2*a+5*ρ-2*τ) 5
             ·obtain hh13|hh13:=lt_or_ge t 3
              ·linarith only[f13,f18,f30,f33,f6,hh10,hh12,hh13,hh3]
              ·obtain hh14|hh14:=lt_or_ge (t/2) 2
               ·linarith only[f32,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge (a/2) 2
                ·linarith only[f18,f3,f32,f36,f4,f6,hh14,hh15]
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
                 ·obtain hh17|hh17:=lt_or_ge τ 5
                  ·linarith only[f19,f25,f3,f31,f4,hh15,hh16,hh17]
                  ·obtain hh18|hh18:=lt_or_ge (τ/2) 3
                   ·linarith only[f11,hh17,hh18]
                   ·obtain f20|f20|f20|f20:=f20
                    ·linarith only[f19,f20]
                    ·linarith only[bad,f10,f11,f16,f18,f20,f24,f31,f33,f4,f6,hh10,hh16,hh18]
                    ·linarith only[bad,f10,f11,f13,f16,f18,f20,f24,f4,hh18,hh5]
                    ·linarith only[bad,f10,f11,f13,f16,f18,f20,f24,f4,hh18,hh5]
                 ·obtain hh17|hh17:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 1
                  ·linarith only[f31,f32,f33,hh14,hh16,hh17]
                  ·obtain f20|f20|f20|f20:=f20
                   ·linarith only[f19,f20]
                   ·try (have:=hp (by (first|lia +qlia|omega)));unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega)
                   ·linarith only[f13,f18,f20,f30,f32,f6,hh12,hh14,hh3]
                   ·linarith only[f20,f30,hh12,hh3,hh6]
             ·obtain hh13|hh13:=lt_or_ge (a/2) 2
              ·linarith only[bad,f10,f15,f18,f24,f3,f30,f33,f36,f4,f6,hh10,hh13,hh3]
              ·obtain hh14|hh14:=lt_or_ge (ρ/2) 1
               ·obtain hh15|hh15:=lt_or_ge a 5
                ·linarith only[bad,f10,f15,f18,f24,f3,f30,f33,f6,hh10,hh12,hh13,hh15,hh3]
                ·obtain hh16|hh16:=lt_or_ge t 3
                 ·linarith only[f13,f19,f6,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (t/2) 2
                  ·linarith only[f32,hh16,hh17]
                  ·obtain hh18|hh18:=lt_or_ge a 8
                   ·linarith only[bad,f10,f15,f16,f18,f24,f32,f4,f6,hh12,hh17,hh18]
                   ·obtain f20|f20|f20|f20:=f20
                    ·linarith only[f19,f20]
                    ·linarith only[bad,f10,f13,f15,f16,f18,f20,f24,f4,hh18]
                    ·linarith only[bad,f10,f13,f15,f18,f20,f24,f30,f4,hh18,hh3]
                    ·linarith only[bad,f10,f13,f15,f18,f20,f24,f30,f4,hh18,hh3]
               ·linarith only[f12,hh14,hh5]
            ·obtain hh12|hh12:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
             ·linarith only[f25,hh12]
             ·obtain hh13|hh13:=lt_or_ge H 4
              ·obtain hh14|hh14:=lt_or_ge (2*a+5*ρ-2*τ) 5
               ·obtain hh15|hh15:=lt_or_ge t 3
                ·linarith only[f13,f18,f30,f33,f6,hh10,hh14,hh15,hh3]
                ·obtain hh16|hh16:=lt_or_ge (t/2) 2
                 ·linarith only[f32,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (a/2) 2
                  ·linarith only[f18,f3,f32,f4,f6,hh13,hh16,hh17]
                  ·obtain hh18|hh18:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
                   ·obtain hh19|hh19:=lt_or_ge τ 5
                    ·linarith only[f19,f25,f3,f31,f4,hh17,hh18,hh19]
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 3
                     ·linarith only[f11,hh19,hh20]
                     ·obtain f20|f20|f20|f20:=f20
                      ·linarith only[f19,f20]
                      ·try (have:=hp (by (first|lia +qlia|omega)));unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega)
                      ·linarith only[bad,f11,f13,f16,f18,f20,f24,f36,f4,hh20,hh5]
                      ·linarith only[bad,f11,f13,f16,f18,f20,f24,f36,f4,hh20,hh5]
                   ·obtain hh19|hh19:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 1
                    ·linarith only[f31,f32,f33,hh16,hh18,hh19]
                    ·obtain f20|f20|f20|f20:=f20
                     ·linarith only[f19,f20]
                     ·linarith only[bad,f15,f18,f20,f24,f30,f33,f36,f4,f6,hh14,hh19,hh3]
                     ·linarith only[f13,f18,f20,f30,f32,f6,hh14,hh16,hh3]
                     ·linarith only[f20,f30,hh14,hh3,hh6]
               ·obtain hh15|hh15:=lt_or_ge (a/2) 2
                ·linarith only[bad,f15,f18,f24,f3,f30,f33,f36,f4,f6,hh10,hh13,hh15,hh3]
                ·obtain hh16|hh16:=lt_or_ge (ρ/2) 1
                 ·obtain hh17|hh17:=lt_or_ge a 5
                  ·linarith only[bad,f15,f18,f24,f3,f30,f33,f36,f6,hh10,hh14,hh15,hh17,hh3]
                  ·obtain hh18|hh18:=lt_or_ge t 3
                   ·linarith only[f13,f19,f6,hh17,hh18]
                   ·obtain hh19|hh19:=lt_or_ge (t/2) 2
                    ·linarith only[f32,hh18,hh19]
                    ·obtain f20|f20|f20|f20:=f20
                     ·linarith only[f19,f20]
                     ·linarith only[bad,f15,f16,f18,f20,f24,f32,f36,f4,f6,hh14,hh19]
                     ·linarith only[bad,f13,f15,f18,f20,f24,f30,f32,f36,f4,f6,hh19,hh3]
                     ·linarith only[bad,f13,f15,f18,f20,f24,f30,f32,f36,f4,f6,hh19,hh3]
                 ·linarith only[f12,hh16,hh5]
              ·try (have:=hp (by (first|lia +qlia|omega)));unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega)
      ·obtain hh6|hh6:=lt_or_ge (ρ/2) 1
       ·linarith only[f12,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (t/2) 1
        ·linarith only[bad,f10,f13,f15,f18,f30,f32,f33,f5,f6,f9,hh3,hh4,hh7]
        ·linarith only[bad,f10,f13,f16,f18,f32,f33,f4,f6,f9,hh4,hh5,hh7]
  ·obtain hh2|hh2:=lt_or_ge (t/2) 1
   ·linarith only[f19,f25,f32,f6,f7,hh2]
   ·obtain hh3|hh3:=lt_or_ge (ρ/2) 1
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) (-2)
     ·obtain hh5|hh5:=lt_or_ge τ 5
      ·linarith only[f14,f19,f31,f7,hh4,hh5]
      ·obtain f24|f24|f24|f24:=f24
       ·linarith only[f12,f14,f24,hh3,hh5]
       ·linarith only[f18,f24,f25,f32,f6,hh2]
       ·linarith only[f24,hh5]
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 3
        ·linarith only[f11,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge (τ/4) 2
         ·linarith only[f11,f30,hh7,hh8]
         ·linarith only[bad,f10,f12,f14,f16,f18,f24,f25,f30,f4,hh3,hh8]
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
      ·linarith only[f31,f32,f33,hh2,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (τ/4) 1
       ·linarith only[f19,f30,hh6]
       ·obtain f24|f24|f24|f24:=f24
        ·linarith only[f12,f18,f24,f30,f31,hh3,hh4,hh6]
        ·linarith only[f24,f25,f7]
        ·linarith only[f24,f30,hh6]
        ·obtain f36|f36|f36|f36|f36|f36|f36|f36|f36:=f36
         ·linarith only[bad,f10,f14,f16,f18,f24,f25,f31,f36,f4,hh4]
         ·linarith only[f30,f36,hh6]
         ·linarith only[bad,f10,f14,f15,f16,f18,f24,f25,f36,f4]
         ·linarith only[bad,f10,f15,f18,f24,f30,f31,f33,f36,f4,f6,hh4,hh5,hh6]
         ·linarith only[bad,f10,f15,f18,f24,f25,f30,f33,f36,f4,f6,hh5,hh6]
         ·linarith only[bad,f10,f14,f15,f18,f24,f25,f30,f36,f4,hh6]
         ·try (have:=hp (by (first|lia +qlia|omega)));unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega)
         ·linarith only[bad,f10,f15,f18,f24,f25,f30,f33,f36,f4,f6,hh5,hh6]
         ·linarith only[bad,f14,f15,f18,f24,f25,f30,f33,f36,f4,f6,hh5,hh6]
    ·obtain hh4|hh4:=lt_or_ge (τ/4) 2
     ·linarith only[bad,f10,f12,f13,f16,f18,f30,f32,f5,f6,f9,hh2,hh3,hh4]
     ·obtain f17|f17|f17:=f17
      ·linarith only[f17,f30,hh4]
      ·obtain f35|f35|f35|f35:=f35
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 5
        ·linarith only[f11,f17,hh7]
        ·obtain hh8|hh8:=lt_or_ge (τ/4) 3
         ·linarith only[f11,f30,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (ρ/2) 2
          ·linarith only[bad,f10,f12,f16,f18,f25,f30,f35,f4,f9,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
           ·linarith only[f35,hh10]
           ·linarith only[bad,f10,f16,f18,f25,f30,f32,f4,f6,f9,hh10,hh2,hh8]
       ·linarith only[f17,f35]
       ·linarith only[bad,f10,f12,f13,f16,f18,f25,f34,f35,f4,f6,f9,hh3]
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 5
        ·linarith only[f11,f17,hh7]
        ·obtain hh8|hh8:=lt_or_ge (τ/4) 3
         ·linarith only[f11,f30,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge ((t+(a+y+ρ-2*τ+t)/2)/4) (-1)
          ·linarith only[bad,f10,f14,f16,f18,f25,f32,f34,f35,f4,f6,f9,hh2,hh9]
          ·linarith only[bad,f10,f14,f16,f18,f25,f30,f34,f35,f4,f6,f9,hh8,hh9]
      ·linarith only[bad,f10,f12,f13,f14,f17,f18,f4,f5,f9,hh3]
private theorem zzF {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 <= l/\l <= 4):
 0  <=  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((wci 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))-383376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have f:=s.fl lev.2
 have az:=f.az (by (first|lia +qlia|omega))
 have sz:=f.sz (by (first|lia +qlia|omega))
 have rz:=f.rz (by (first|lia +qlia|omega))
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;(first|lia +qlia|omega)
 have hp:=s.umi
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by (first|lia +qlia|omega)
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by (first|lia +qlia|omega)
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by (first|lia +qlia|omega)
 have f5:0 <= a-(a%2):=by clear*-ha;(first|lia +qlia|omega)
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;(first|lia +qlia|omega)
 have f7:0 <= a:=by clear*-ha;(first|lia +qlia|omega)
 have f9:0 <= i:=by clear*-hn;(first|lia +qlia|omega)
 have f10:0 <= m:=by clear*-mn;(first|lia +qlia|omega)
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;(first|lia +qlia|omega)
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by (first|lia +qlia|omega)
 have f13:0 <= H:=by clear*-mh;(first|lia +qlia|omega)
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;(first|lia +qlia|omega)
 have f15:0 <= (wci 4 τ):=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f16:0 <= (wci 4 τ)-τ+4:=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f17:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 4 τ)-τ:=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f18:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have f19:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have f20:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;(first|lia +qlia|omega)
 have f21:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+0:=by clear*-pol;(first|lia +qlia|omega)
 have f25:0 <= -a/\0 <= -(if (1:ℤ) <= a then (1:ℤ) else 0)\/0 <= a-1/\0 <= (if (1:ℤ) <= a then (1:ℤ) else 0)-1/\0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>(first|lia +qlia|omega)
 have f26:0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>(first|lia +qlia|omega)
 have f34:0 <= τ-4*(τ/4)/\0 <= -(τ-4*(τ/4)):=by clear*-dv;(first|lia +qlia|omega)
 have f35:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-az;(first|lia +qlia|omega)
 have f36:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-sz;(first|lia +qlia|omega)
 have f37:0 <= (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0 <= -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):=by clear*-hrz;(first|lia +qlia|omega)
 have f98:0 <= (wci 4 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;(first|lia +qlia|omega)
 have f112:0 <= τ:=by exact s.ht
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 4 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 by_contra! bad64
 have bad:0 <= -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((wci 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))-383376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0):=by clear*-bad64;(first|lia +qlia|omega)
 obtain f25|f25:=f25
 ·obtain f19|f19:=f19
  ·linarith only[bad,f10,f13,f14,f15,f19,f25,f5,f9]
  ·obtain f20|f20|f20|f20:=f20
   ·linarith only[f19,f20]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f19,hh3]
    ·obtain hh4|hh4:=lt_or_ge (τ/4) 1
     ·linarith only[f11,f34,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge (t/2) 1
      ·linarith only[f13,f19,f36,f6,f7,hh5]
      ·obtain hh6|hh6:=lt_or_ge ρ 2
       ·linarith only[f14,f25,f34,hh4,hh6]
       ·obtain hh7|hh7:=lt_or_ge (ρ/2) 1
        ·linarith only[f12,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (a+y+ρ-2*τ) (-5)
         ·obtain hh9|hh9:=lt_or_ge τ 5
          ·linarith only[bad,f10,f15,f18,f25,f36,f5,f6,f9,hh5,hh6,hh9]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 3
           ·linarith only[f11,hh10,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/4) 2
            ·linarith only[f11,f34,hh10,hh11]
            ·obtain f17|f17|f17:=f17
             ·linarith only[f17,f34,hh11]
             ·linarith only[bad,f10,f14,f16,f17,f18,f25,f36,f5,f6,f9,hh5]
             ·linarith only[bad,f10,f11,f13,f14,f17,f18,f25,f4,f9,hh10]
         ·linarith only[bad,f10,f16,f18,f25,f36,f5,f6,f9,hh5,hh6,hh8]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f4,f7,f9]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f4,f7,f9]
 ·obtain f19|f19:=f19
  ·obtain hh2|hh2:=lt_or_ge t 1
   ·linarith only[f13,f18,f25,f6,hh2]
   ·obtain f21|f21:=f21
    ·linarith only[f19,f21]
    ·obtain hh4|hh4:=lt_or_ge (t/2) 1
     ·linarith only[f36,hh2,hh4]
     ·obtain hh5|hh5:=lt_or_ge (a+y+ρ-2*τ) 3
      ·linarith only[bad,f10,f15,f18,f19,f21,f26,f36,f4,f6,f9,hh4,hh5]
      ·try (have:=hp (by (first|lia +qlia|omega)));unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega)
  ·obtain f20|f20|f20|f20:=f20
   ·linarith only[f19,f20]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f19,hh3]
    ·obtain hh4|hh4:=lt_or_ge (τ/4) 1
     ·linarith only[f11,f34,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) (-2)
      ·obtain hh6|hh6:=lt_or_ge ρ 2
       ·obtain hh7|hh7:=lt_or_ge τ 6
        ·linarith only[f14,f19,f35,hh5,hh6,hh7]
        ·linarith only[bad,f10,f14,f16,f18,f20,f26,f4,f9,hh6,hh7]
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 3
        ·linarith only[f11,f19,f25,f35,hh5,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (τ/4) 2
         ·linarith only[f11,f34,hh7,hh8]
         ·obtain f17|f17|f17:=f17
          ·linarith only[f17,f34,hh8]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 5
           ·linarith only[f11,f17,hh10]
           ·obtain hh11|hh11:=lt_or_ge (τ/4) 3
            ·linarith only[f11,f34,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge ρ 5
             ·linarith only[bad,f10,f14,f16,f18,f20,f26,f34,f4,f9,hh11,hh12]
             ·obtain hh13|hh13:=lt_or_ge (t/2) 1
              ·linarith only[f13,f19,f25,f36,f6,hh13]
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 7
               ·linarith only[bad,f10,f11,f16,f18,f25,f26,f36,f4,f6,f9,hh12,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge (τ/4) 4
                ·linarith only[f11,f34,hh14,hh15]
                ·linarith only[bad,f10,f14,f16,f18,f20,f26,f34,f36,f4,f6,f9,hh13,hh15]
          ·linarith only[bad,f10,f13,f14,f17,f18,f25,f26,f4,f9,hh6]
      ·obtain hh6|hh6:=lt_or_ge (ρ/2) 1
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f10,f14,f15,f18,f20,f26,f34,f4,f9,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 3
         ·linarith only[f12,f19,f20,f34,f6,hh4,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (t/2) 2
          ·linarith only[f36,hh8,hh9]
          ·linarith only[bad,f10,f16,f18,f20,f26,f35,f36,f4,f6,f9,hh5,hh7,hh9]
       ·obtain hh7|hh7:=lt_or_ge (t/2) 1
        ·linarith only[f13,f19,f25,f36,f6,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
         ·linarith only[f35,f36,f37,hh5,hh7,hh8]
         ·linarith only[bad,f10,f12,f13,f15,f16,f18,f26,f37,f4,f6,f9,hh6,hh8]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f26,f4,f9]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f26,f4,f9]
private theorem zzH {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 <= l/\l <= 4):
 0  <=  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((wci 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f:=s.fl lev.2
 have az:=f.az (by (first|lia +qlia|omega))
 have sz:=f.sz (by (first|lia +qlia|omega))
 have rz:=f.rz (by (first|lia +qlia|omega))
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;(first|lia +qlia|omega)
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by (first|lia +qlia|omega)
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by (first|lia +qlia|omega)
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by (first|lia +qlia|omega)
 have f5:0 <= a-(a%2):=by clear*-ha;(first|lia +qlia|omega)
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;(first|lia +qlia|omega)
 have f8:0 <= τ:=by clear*-ht;(first|lia +qlia|omega)
 have f9:0 <= i:=by clear*-hn;(first|lia +qlia|omega)
 have f10:0 <= m:=by clear*-mn;(first|lia +qlia|omega)
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;(first|lia +qlia|omega)
 have f13:0 <= H:=by clear*-mh;(first|lia +qlia|omega)
 have f14:0 <= (8*a+20*ρ-8*τ)-16:=by clear*-d;(first|lia +qlia|omega)
 have f15:0 <= (wci 4 τ):=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f16:0 <= (wci 4 τ)-τ+4:=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f17:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 4 τ)-τ:=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f18:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have f19:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have f21:0 <= a-1/\0 <= -(a-1):=by clear*-sim;(first|lia +qlia|omega)
 have f23:0 <= τ-4*(τ/4)/\0 <= -(τ-4*(τ/4)):=by clear*-dv;(first|lia +qlia|omega)
 have f24:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-az;(first|lia +qlia|omega)
 have f25:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-sz;(first|lia +qlia|omega)
 have f26:0 <= (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0 <= -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):=by clear*-hrz;(first|lia +qlia|omega)
 have f98:0 <= (wci 4 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;(first|lia +qlia|omega)
 have f112:0 <= τ:=by exact s.ht
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 4 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 by_contra! bad64
 have bad:0 <= -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((wci 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928):=by clear*-bad64;(first|lia +qlia|omega)
 exact _go 120 (_B 7 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (t)) (_L (a)))) (_B 5 (_B 4 (_L (H)) (_L (y))) (_B 6 (_L (i)) (_L (m))))) (_B 11 (_B 9 (_B 8 (_L (τ)) (_L (τ/2))) (_B 10 (_L (ρ)) (_L (((wci 4 τ)))))) (_B 13 (_B 12 (_L (τ/4)) (_L ((a+y+ρ-2*τ)/2))) (_B 14 (_L (t/2)) (_L ((a+y+ρ-2*τ+t)/4)))))) (_B 20 (_B 10 (_B 5 (_B 2 (_B 1 (_L (_p _v0)) (_L (_p (_s (_n 1) _v0)))) (_B 3 (_L (_p (_s (_s (_s (_m 2 _v1) _v2) _v3) _v4))) (_B 4 (_L (_p (_g (_s (_s (_s (_m 2 _v1) _v2) _v3) _v4)))) (_L (_p _v5))))) (_B 7 (_B 6 (_L (_p _v6)) (_L (_p (_s _v7 (_m 2 _v8))))) (_B 8 (_L (_p (_g (_s _v7 (_m 2 _v8))))) (_B 9 (_L (_p _v3)) (_L (_p (_s (_s (_a (_m 8 _v2) (_m 20 _v9)) (_m 8 _v7)) (_n 16)))))))) (_B 15 (_B 12 (_B 11 (_L (_p _v10)) (_L (_p (_a (_s _v10 _v7) (_n 4))))) (_B 13 (_L (_al (_p (_s (_n 7) _v7)) (_al (_p (_s _v7 (_n 9))) (_p (_s _v10 _v7))))) (_B 14 (_L (_p _v4)) (_L (_p (_s (_n 1) _v4)))))) (_B 17 (_B 16 (_L (_al (_bo (_p (_g _v7)) (_p (_g _v4))) (_bo (_p (_s _v7 (_n 1))) (_p (_s _v4 (_n 1)))))) (_L (_p (_s _v2 (_n 1))))) (_B 18 (_L (_p (_g (_s _v2 (_n 1))))) (_B 19 (_L (_p (_s _v7 (_m 4 _v11)))) (_L (_p (_g (_s _v7 (_m 4 _v11)))))))))) (_B 30 (_B 25 (_B 22 (_B 21 (_L (_p (_s (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)) (_m 2 _v12)))) (_L (_p (_g (_s (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)) (_m 2 _v12)))))) (_B 23 (_L (_p (_s _v1 (_m 2 _v13)))) (_B 24 (_L (_p (_g (_s _v1 (_m 2 _v13))))) (_L (_p (_s (_a (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)) _v1) (_m 4 _v14))))))) (_B 27 (_B 26 (_L (_p (_g (_s (_a (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)) _v1) (_m 4 _v14))))) (_L (_p (_s (_g (_n 1)) (_s (_s (_a (_a (_a (_s (_s (_s (_a (_m 286776 (_s (_a (_m 8 _v2) (_m 20 _v9)) (_m 8 _v7))) (_m 1742940 _v3)) (_m 37148 _v2)) (_m 32986 _v4)) (_m 1705782 _v7)) (_m 2132230 _v10)) (_m 56791 _v5)) (_m 224671 _v6)) (_m 1003588 _v0)) (_n 3936928)))))) (_B 28 (_L _0) (_B 29 (_L _0) (_L _0))))) (_B 35 (_B 32 (_B 31 (_L _0) (_L _0)) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0)))) (_B 38 (_B 36 (_L _0) (_B 37 (_L _0) (_L _0))) (_B 39 (_L _0) (_B 40 (_L _0) (_L _0))))))) (_E _v1 0 (_V 5 0x21b01020110010d0108) (_J 15 (_V 11 0x3530b80e6f775c2841a985c0e0c3d41103811b29780e446c64d839c1a07360e3c82241838a0460380e240db67c385011a) (_E _v8 0 (_V 3 0x21d010f0107) (_E _v11 0 (_V 4 0x41e021d01130106) (_E _v13 0 (_V 3 0x21f011b0117) (_E _v14 (-1) (_E _v9 2 (_V 8 0x10211020081f041904160411041c0109) (_E _v7 5 (_V 8 0x22201210420021f011901160110011c) (_E _v11 1 (_V 3 0x42301220113) (_J 12 (_V 3 0x4230112010c) (_J 12 (_E _v8 4 (_V 3 0x224010c0107) (_E _v11 2 (_V 4 0x425022401130106) (_E _v0 0 (_V 13 0x6a61700e7c3d41103a61a07400e97775c2841a985c0e0cd4c2e03960681d00e486ca5e03911b19360e3882241838b0460380e240db67c385011a) (_E _v12 (-9) (_E _v9 5 (_V 5 0x14282025081208110109) (_V 12 0x1a985c039f1044880ea3775c2841a985c0e0c3d41103813530b80e58529ea03911b19360e3882241838b038ffe0e240db67c385011a)) (_V 12 0x2bc23003a7024a23401297775c2840f50440e055e11803949288d00e48d44ef039158053a0e3882241838b1a985c0e200db67c385011a))))) (_V 10 0x4112203a1ddd70a103d411038105f0b40e42036828e2089060e300e3ff83891a985c0e200db67c385011a)))))) (_V 13 0xd4c2e00e83b138a039eddd70a106a61703830f50440e04d4c2e03983b138a0e48ec4e003915049ee0e3882241838a01b7620e240db67c385011a))))))) 27 ⟨⟨⟨⟨⟨f4.1,f4.2⟩,⟨f6.1,⟨f6.2,f9⟩⟩⟩,⟨⟨f10,f11.1⟩,⟨f11.2,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨f15,f16⟩,⟨f17,⟨f18.1,f18.2⟩⟩⟩,⟨⟨f19,f21.1⟩,⟨f21.2,⟨f23.1,f23.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨f24.1,f24.2⟩,⟨f25.1,⟨f25.2,f26.1⟩⟩⟩,⟨⟨f26.2,bad⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem zB2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 <= l/\l <= 4):
 0  <=  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((wci 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f:=s.fl lev.2
 have az:=f.az (by (first|lia +qlia|omega))
 have sz:=f.sz (by (first|lia +qlia|omega))
 have rz:=f.rz (by (first|lia +qlia|omega))
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;(first|lia +qlia|omega)
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by (first|lia +qlia|omega)
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by (first|lia +qlia|omega)
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by (first|lia +qlia|omega)
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by (first|lia +qlia|omega)
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by (first|lia +qlia|omega)
 have f5:0 <= a-(a%2):=by clear*-ha;(first|lia +qlia|omega)
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;(first|lia +qlia|omega)
 have f7:0 <= a:=by clear*-ha;(first|lia +qlia|omega)
 have f8:0 <= τ:=by clear*-ht;(first|lia +qlia|omega)
 have f9:0 <= i:=by clear*-hn;(first|lia +qlia|omega)
 have f10:0 <= m:=by clear*-mn;(first|lia +qlia|omega)
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;(first|lia +qlia|omega)
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by (first|lia +qlia|omega)
 have f13:0 <= H:=by clear*-mh;(first|lia +qlia|omega)
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;(first|lia +qlia|omega)
 have f15:0 <= (wci 4 τ):=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f16:0 <= (wci 4 τ)-τ+4:=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f17:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 4 τ)-τ:=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f18:0 <= y/\0 <= 1-y:=by clear*-yl yh;(first|lia +qlia|omega)
 have f19:0 <= -τ\/0 <= -y:=by clear*-yu;(first|lia +qlia|omega)
 have f21:0 <= (8*a+20*ρ-8*τ)-a+3*y\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H:=by clear*-pol;(first|lia +qlia|omega)
 have f22:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-1\/0 <= H-a:=by clear*-pos d;(first|lia +qlia|omega)
 have f30:0 <= (8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0 <= (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0 <= (8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-ext0;(first|lia +qlia|omega)
 have f32:0 <= τ-4*(τ/4)/\0 <= -(τ-4*(τ/4)):=by clear*-dv;(first|lia +qlia|omega)
 have f33:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-az;(first|lia +qlia|omega)
 have f34:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-sz;(first|lia +qlia|omega)
 have f35:0 <= (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0 <= -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):=by clear*-hrz;(first|lia +qlia|omega)
 have f98:0 <= (wci 4 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;(first|lia +qlia|omega)
 have f112:0 <= τ:=by exact s.ht
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 4 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 by_contra! bad64
 have bad:0 <= -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((wci 4 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0):=by clear*-bad64;(first|lia +qlia|omega)
 obtain hh0|hh0:=lt_or_ge y 1
 ·obtain f21|f21:=f21
  ·obtain hh2|hh2:=lt_or_ge a 1
   ·obtain hh3|hh3:=lt_or_ge (a+y+ρ-2*τ) 0
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     ·obtain hh5|hh5:=lt_or_ge ρ 1
      ·linarith only[bad,f10,f13,f14,f15,f5,f9,hh0,hh2,hh5]
      ·obtain hh6|hh6:=lt_or_ge τ 2
       ·linarith only[bad,f10,f13,f15,f4,f7,f9,hh0,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (τ/4) 1
        ·linarith only[f32,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge ρ 2
         ·linarith only[f14,f32,hh2,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (ρ/2) 1
          ·linarith only[f12,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1)
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 3
            ·linarith only[f11,f13,f18,f35,f6,f7,hh10,hh11,hh8]
            ·obtain hh12|hh12:=lt_or_ge (τ/4) 2
             ·linarith only[f11,f32,hh11,hh12]
             ·obtain f17|f17|f17:=f17
              ·linarith only[f17,f32,hh12]
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 5
               ·linarith only[f11,f17,hh14]
               ·obtain hh15|hh15:=lt_or_ge (τ/4) 3
                ·linarith only[f11,f32,hh14,hh15]
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) (-9)
                 ·obtain hh17|hh17:=lt_or_ge τ 13
                  ·linarith only[f14,f18,f33,f7,hh16,hh17]
                  ·obtain hh18|hh18:=lt_or_ge (τ/2) 7
                   ·linarith only[f11,hh17,hh18]
                   ·obtain hh19|hh19:=lt_or_ge (τ/4) 4
                    ·linarith only[f11,f32,hh18,hh19]
                    ·obtain hh20|hh20:=lt_or_ge ρ 7
                     ·linarith only[f14,f32,hh19,hh2,hh20]
                     ·obtain hh21|hh21:=lt_or_ge (τ/2) 9
                      ·linarith only[bad,f10,f11,f13,f16,f5,f7,f9,hh0,hh20,hh21]
                      ·obtain hh22|hh22:=lt_or_ge (τ/4) 5
                       ·linarith only[f11,f32,hh21,hh22]
                       ·first | linarith only[bad,f10,f13,f14,f16,f32,f5,f9,hh0,hh2,hh22] | (unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega))
                 ·linarith only[bad,f10,f13,f16,f32,f33,f4,f9,hh0,hh15,hh16,hh2]
              ·linarith only[bad,f10,f11,f13,f14,f17,f5,f9,hh0,hh11,hh2]
           ·linarith only[bad,f10,f15,f32,f35,f5,f6,f9,hh0,hh10,hh2,hh7,hh8]
     ·linarith only[bad,f10,f13,f14,f15,f33,f5,f9,hh0,hh2,hh4]
    ·linarith only[bad,f10,f13,f14,f15,f5,f9,hh0,hh2,hh3]
   ·obtain hh3|hh3:=lt_or_ge t 1
    ·linarith only[f13,f18,f6,hh2,hh3]
    ·obtain f30|f30|f30:=f30
     ·obtain hh5|hh5:=lt_or_ge (t/2) 1
      ·linarith only[f34,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge (a/2) 2
       ·obtain hh7|hh7:=lt_or_ge (τ/4) 1
        ·linarith only[bad,f10,f14,f15,f3,f32,f34,f4,f6,f9,hh0,hh5,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·obtain hh9|hh9:=lt_or_ge (ρ/2) 1
          ·linarith only[f12,f14,f3,f32,f4,hh7,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 3
           ·linarith only[bad,f10,f11,f12,f15,f34,f4,f6,f9,hh0,hh10,hh2,hh5,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/4) 2
            ·linarith only[f11,f32,hh10,hh11]
            ·obtain f17|f17|f17:=f17
             ·linarith only[f17,f32,hh11]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 5
              ·linarith only[f11,f17,hh13]
              ·linarith only[bad,f10,f11,f16,f21,f3,f34,f4,f6,f9,hh0,hh13,hh5,hh8]
             ·linarith only[bad,f10,f12,f13,f14,f17,f4,f6,f9,hh0,hh3,hh9]
         ·obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 1
          ·linarith only[f21,hh0,hh2,hh9]
          ·obtain hh10|hh10:=lt_or_ge ρ 2
           ·obtain hh11|hh11:=lt_or_ge (ρ/2) 1
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
             ·linarith only[f18,f21,f30,f34,f35,f6,hh10,hh12,hh5]
             ·linarith only[bad,f10,f14,f15,f3,f32,f35,f4,f6,f9,hh0,hh12,hh6,hh7]
            ·linarith only[f12,hh10,hh11]
           ·obtain hh11|hh11:=lt_or_ge (ρ/2) 1
            ·linarith only[f12,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge τ 6
             ·linarith only[bad,f10,f16,f3,f34,f4,f6,f9,hh0,hh10,hh12,hh5,hh8]
             ·obtain hh13|hh13:=lt_or_ge (τ/4) 2
              ·linarith only[f32,hh12,hh13]
              ·obtain f17|f17|f17:=f17
               ·linarith only[f17,f32,hh13]
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 5
                ·linarith only[f11,f17,hh15]
                ·obtain hh16|hh16:=lt_or_ge (τ/4) 3
                 ·linarith only[f11,f32,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (ρ/2) 2
                  ·linarith only[f12,f14,f3,f32,f4,hh16,hh17,hh6]
                  ·obtain hh18|hh18:=lt_or_ge a 3
                   ·first | linarith only[bad,f10,f12,f14,f16,f3,f34,f6,f9,hh0,hh17,hh18,hh5,hh8] | (unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega))
                   ·obtain hh19|hh19:=lt_or_ge ((a+y+ρ-2*τ)/2) (-8)
                    ·obtain hh20|hh20:=lt_or_ge τ 13
                     ·linarith only[f12,f18,f33,hh17,hh18,hh19,hh20]
                     ·obtain hh21|hh21:=lt_or_ge (τ/2) 7
                      ·linarith only[f11,hh20,hh21]
                      ·linarith only[bad,f10,f11,f16,f18,f3,f30,f34,f4,f6,f9,hh21,hh5,hh8]
                    ·linarith only[bad,f10,f13,f16,f3,f32,f33,f4,f9,hh0,hh16,hh19,hh6]
               ·linarith only[bad,f10,f13,f14,f17,f3,f4,f9,hh0,hh10,hh8]
       ·obtain hh7|hh7:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
        ·obtain hh8|hh8:=lt_or_ge t 4
         ·obtain hh9|hh9:=lt_or_ge (t/2) 2
          ·obtain hh10|hh10:=lt_or_ge ρ 1
           ·linarith only[bad,f10,f15,f18,f3,f30,f4,f6,f9,hh10,hh6,hh8]
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 6
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
             ·obtain hh13|hh13:=lt_or_ge τ 5
              ·linarith only[f18,f3,f33,f4,hh10,hh12,hh13,hh6]
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 3
               ·linarith only[f11,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge (τ/4) 2
                ·linarith only[f11,f32,hh14,hh15]
                ·obtain f17|f17|f17:=f17
                 ·linarith only[f17,f32,hh15]
                 ·obtain hh17|hh17:=lt_or_ge (τ/2) 5
                  ·linarith only[f11,f17,hh17]
                  ·linarith only[bad,f10,f11,f13,f16,f18,f3,f30,f4,f9,hh17,hh6]
                 ·linarith only[bad,f10,f13,f14,f17,f3,f4,f9,hh0,hh10,hh6]
             ·linarith only[bad,f10,f13,f15,f3,f33,f4,f9,hh0,hh10,hh12,hh6]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
             ·linarith only[bad,f10,f13,f16,f18,f3,f33,f34,f6,f9,hh11,hh12,hh6,hh9]
             ·linarith only[bad,f10,f13,f15,f3,f33,f4,f9,hh0,hh10,hh12,hh6]
          ·linarith only[f34,hh8,hh9]
         ·obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
          ·obtain hh10|hh10:=lt_or_ge τ 5
           ·linarith only[bad,f10,f14,f15,f18,f3,f33,f6,f9,hh10,hh6,hh8,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 3
            ·linarith only[f11,hh10,hh11]
            ·linarith only[bad,f10,f11,f16,f18,f3,f30,f4,f6,f9,hh11,hh6,hh8]
          ·linarith only[bad,f10,f15,f16,f30,f33,f4,f6,f9,hh0,hh8,hh9]
        ·linarith only[bad,f10,f13,f15,f3,f30,f33,f4,f9,hh0,hh6,hh7]
     ·obtain hh5|hh5:=lt_or_ge (t/2) 1
      ·linarith only[f34,hh3,hh5]
      ·unfold wci ucQ at bad64;split_ifs at bad64<;>(rcases ext0 with h1|h1|h1<;>(first|lia +qlia|omega))
     ·linarith only[bad,f10,f13,f15,f30,f4,f6,f8,f9,hh0,hh3]
  ·obtain hh2|hh2:=lt_or_ge (a+y+ρ-2*τ) 0
   ·obtain hh3|hh3:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
    ·obtain hh4|hh4:=lt_or_ge ρ 1
     ·obtain hh5|hh5:=lt_or_ge (τ/4) 1
      ·linarith only[f14,f18,f32,f33,hh3,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (a%2) 1
       ·linarith only[bad,f10,f14,f15,f21,f32,f9,hh0,hh4,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·linarith only[f14,f3,f32,f4,hh4,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
         ·linarith only[bad,f10,f16,f18,f21,f3,f33,f9,hh4,hh6,hh7,hh8]
         ·linarith only[bad,f10,f15,f21,f32,f33,f4,f9,hh0,hh4,hh5,hh8]
     ·obtain hh5|hh5:=lt_or_ge τ 2
      ·linarith only[bad,f10,f13,f15,f4,f7,f9,hh0,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (τ/4) 1
       ·linarith only[f32,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge ρ 2
        ·obtain hh8|hh8:=lt_or_ge a 2
         ·linarith only[f14,f32,hh6,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·linarith only[f3,f4,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge t 2
           ·linarith only[f18,f21,f32,f6,hh10,hh6,hh7]
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) (-2)
            ·obtain hh12|hh12:=lt_or_ge τ 5
             ·linarith only[f18,f33,hh11,hh12,hh4,hh8]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 3
              ·linarith only[f11,hh12,hh13]
              ·obtain hh14|hh14:=lt_or_ge (τ/4) 2
               ·linarith only[f11,f32,hh13,hh14]
               ·linarith only[bad,f10,f14,f16,f21,f32,f4,f9,hh0,hh14,hh7]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
             ·linarith only[f33,f35,hh10,hh11,hh12]
             ·obtain hh13|hh13:=lt_or_ge a 6
              ·obtain hh14|hh14:=lt_or_ge H 1
               ·obtain hh15|hh15:=lt_or_ge a 5
                ·linarith only[f32,f35,f6,hh0,hh12,hh14,hh15,hh6,hh7]
                ·obtain hh16|hh16:=lt_or_ge t 3
                 ·linarith only[f13,f18,f6,hh15,hh16]
                 ·linarith only[f6,hh0,hh13,hh14,hh16]
               ·linarith only[bad,f10,f15,f16,f35,f4,f6,f9,hh0,hh12,hh14,hh4]
              ·linarith only[bad,f10,f13,f16,f35,f4,f6,f9,hh0,hh12,hh13,hh4]
        ·obtain hh8|hh8:=lt_or_ge (ρ/2) 1
         ·linarith only[f12,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1)
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 3
           ·linarith only[f11,f13,f18,f35,f6,f7,hh10,hh7,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/4) 2
            ·linarith only[f11,f32,hh10,hh11]
            ·obtain f17|f17|f17:=f17
             ·linarith only[f17,f32,hh11]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 5
              ·linarith only[f11,f17,hh13]
              ·obtain hh14|hh14:=lt_or_ge (τ/4) 3
               ·linarith only[f11,f32,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) (-9)
                ·obtain hh16|hh16:=lt_or_ge τ 13
                 ·linarith only[f14,f18,f33,f7,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (τ/2) 7
                  ·linarith only[f11,hh16,hh17]
                  ·obtain hh18|hh18:=lt_or_ge (τ/4) 4
                   ·linarith only[f11,f32,hh17,hh18]
                   ·obtain hh19|hh19:=lt_or_ge ρ 7
                    ·obtain hh20|hh20:=lt_or_ge (ρ/2) 3
                     ·linarith only[bad,f10,f12,f14,f16,f21,f32,f4,f9,hh0,hh18,hh20]
                     ·obtain hh21|hh21:=lt_or_ge (t/2) 1
                      ·linarith only[f13,f14,f18,f32,f34,f6,hh18,hh19,hh21]
                      ·linarith only[bad,f10,f12,f14,f16,f21,f34,f4,f6,f9,hh0,hh20,hh21]
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 9
                     ·linarith only[bad,f10,f11,f13,f16,f5,f7,f9,hh0,hh19,hh20]
                     ·obtain hh21|hh21:=lt_or_ge (τ/4) 5
                      ·linarith only[f11,f32,hh20,hh21]
                      ·first | linarith only[bad,f10,f13,f14,f16,f21,f32,f5,f9,hh0,hh21] | (unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega))
                ·obtain hh16|hh16:=lt_or_ge t 1
                 ·linarith only[bad,f10,f13,f16,f32,f33,f5,f6,f9,hh0,hh14,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (a/2) 1
                  ·linarith only[bad,f10,f16,f3,f32,f33,f4,f6,f9,hh0,hh14,hh15,hh16,hh17]
                  ·obtain f22|f22|f22:=f22
                   ·linarith only[f22,hh5]
                   ·obtain hh19|hh19:=lt_or_ge (ρ/2) 2
                    ·linarith only[bad,f10,f12,f16,f21,f22,f32,f4,f9,hh0,hh14,hh19]
                    ·obtain hh20|hh20:=lt_or_ge H 2
                     ·obtain hh21|hh21:=lt_or_ge t 2
                      ·obtain hh22|hh22:=lt_or_ge (t/2) 1
                       ·linarith only[f34,hh16,hh22]
                       ·linarith only[f34,hh21,hh22]
                      ·obtain hh22|hh22:=lt_or_ge ((a+y+ρ-2*τ)/2) (-8)
                       ·obtain hh23|hh23:=lt_or_ge τ 13
                        ·linarith only[f12,f33,f6,hh19,hh20,hh21,hh22,hh23]
                        ·linarith only[bad,f10,f16,f21,f33,f4,f6,f9,hh0,hh15,hh21,hh23]
                       ·linarith only[bad,f10,f12,f13,f16,f32,f33,f4,f9,hh0,hh14,hh19,hh22]
                     ·linarith only[bad,f10,f12,f16,f22,f3,f33,f9,hh0,hh15,hh17,hh19,hh20]
                   ·first | linarith only[bad,f10,f16,f21,f22,f3,f32,f4,f9,hh0,hh14,hh17] | (unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega))
             ·linarith only[bad,f10,f13,f14,f17,f4,f5,f9,hh0,hh7]
          ·obtain hh10|hh10:=lt_or_ge a 1
           ·linarith only[bad,f10,f15,f32,f35,f5,f6,f9,hh0,hh10,hh6,hh7,hh9]
           ·obtain hh11|hh11:=lt_or_ge (t/2) 1
            ·linarith only[f13,f18,f34,f6,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge (τ/4) 2
             ·linarith only[bad,f10,f15,f32,f34,f4,f6,f9,hh0,hh10,hh11,hh12,hh7]
             ·linarith only[bad,f10,f13,f16,f32,f35,f4,f6,f9,hh0,hh12,hh7,hh9]
    ·linarith only[f33,hh2,hh3]
   ·obtain f22|f22|f22:=f22
    ·linarith only[bad,f10,f13,f14,f15,f21,f22,f5,f9,hh0]
    ·obtain hh4|hh4:=lt_or_ge a 1
     ·linarith only[bad,f10,f13,f15,f22,f5,f9,hh0,hh2,hh4]
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·linarith only[f13,f18,f6,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f34,hh5,hh6]
       ·linarith only[bad,f10,f13,f15,f21,f34,f4,f6,f9,hh0,hh2,hh6]
    ·linarith only[bad,f10,f13,f15,f21,f22,f5,f9,hh0,hh2]
 ·obtain hh1|hh1:=lt_or_ge t 1
  ·linarith only[f13,f6,f7,hh0,hh1]
  ·obtain hh2|hh2:=lt_or_ge (t/2) 1
   ·linarith only[f34,hh1,hh2]
   ·obtain f30|f30|f30:=f30
    ·obtain f19|f19:=f19
     ·linarith only[bad,f10,f14,f15,f18,f19,f30,f34,f4,f6,f9,hh2]
     ·linarith only[f19,hh0]
    ·obtain hh4|hh4:=lt_or_ge (ρ/2) 0
     ·obtain hh5|hh5:=lt_or_ge a 3
      ·linarith only[f12,f14,f8,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
       ·linarith only[bad,f10,f13,f15,f30,f33,f4,f9,hh0,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (t/2) 2
        ·linarith only[bad,f10,f13,f15,f18,f33,f34,f4,f6,f8,f9,hh6,hh7]
        ·unfold wci ucQ at bad64;split_ifs at bad64<;>(rcases ext0 with h1|h1|h1 <;>
         first
         | omega
         | (have hz:τ=0:=by (first|lia +qlia|omega)
            have hr:ρ<0:=by (first|lia +qlia|omega)
            have pol:=(s.ext62 rfl).2 hz hr
            unfold BetaExteriorPoleClass at pol
            rcases pol with pol|pol|pol<;>(first|lia +qlia|omega))
         | (obtain hρ|hρ:=lt_or_ge ρ (-2)<;>(first|lia +qlia|omega))
         | (obtain ht|ht:=lt_or_ge (t/2) 3 <;>
            obtain hρ|hρ:=lt_or_ge ρ (-3) <;>
            (first | omega | (rcases (show t/2=1\/t/2=2 by (first|lia +qlia|omega)) with hj|hj <;>
              (first | omega | (rcases (show ρ = -3\/ρ = -2\/ρ = -1 by (first|lia +qlia|omega)) with x|x|x<;>(first|lia +qlia|omega)))))))
     ·linarith only[bad,f10,f12,f13,f15,f18,f30,f34,f4,f6,f9,hh2,hh4]
    ·unfold wci ucQ at bad64;split_ifs at bad64<;>(rcases ext0 with h1|h1|h1 <;>
         first
         | omega
         | (have hz:τ=0:=by (first|lia +qlia|omega)
            have hr:ρ<0:=by (first|lia +qlia|omega)
            have pol:=(s.ext62 rfl).2 hz hr
            unfold BetaExteriorPoleClass at pol
            rcases pol with pol|pol|pol<;>(first|lia +qlia|omega))
         | (obtain hρ|hρ:=lt_or_ge ρ (-2)<;>(first|lia +qlia|omega))
         | (obtain ht|ht:=lt_or_ge (t/2) 3 <;>
            obtain hρ|hρ:=lt_or_ge ρ (-3) <;>
            (first | omega | (rcases (show t/2=1\/t/2=2 by (first|lia +qlia|omega)) with hj|hj <;>
              (first | omega | (rcases (show ρ = -3\/ρ = -2\/ρ = -1 by (first|lia +qlia|omega)) with x|x|x<;>(first|lia +qlia|omega)))))))
theorem jA8 {h:ℤ} {l:ℕ} (level:h=4) (jl:3<=l/\l<=4):
 jpS ⟨286776,1742940,-37148,-32986,-1705782,2132230,0⟩ wjg h l:=by
 subst h
 intro k a H ρ τ y t φ i m s dv
 have cap:=s.kind
 interval_cases k
 ·have v:=zgZ s dv jl
  norm_num [wjg,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=zhm s dv jl
  norm_num [wjg,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=zzF s dv jl
  by_cases ap:(1:ℤ) <= a<;>norm_num [wjg,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢<;>linarith only[v]
 ·have v:=zzH s dv jl
  norm_num [wjg,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=zB2 s dv jl
  norm_num [wjg,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
def wxB:Rate:=⟨6241243,3024490,3936928,1013588,56791,383376,224671⟩
private theorem qXm {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 <= l/\l <= 4):
 0  <=  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((wci 4 τ))+56791*(i)+224671*(m)-1013588*((a%2))-383376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have f:=s.fl lev.2
 have az:=f.az (by (first|lia +qlia|omega))
 have sz:=f.sz (by (first|lia +qlia|omega))
 have rz:=f.rz (by (first|lia +qlia|omega))
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;(first|lia +qlia|omega)
 have hp:=s.umi
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by (first|lia +qlia|omega)
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by (first|lia +qlia|omega)
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by (first|lia +qlia|omega)
 have f5:0 <= a-(a%2):=by clear*-ha;(first|lia +qlia|omega)
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;(first|lia +qlia|omega)
 have f7:0 <= a:=by clear*-ha;(first|lia +qlia|omega)
 have f9:0 <= i:=by clear*-hn;(first|lia +qlia|omega)
 have f10:0 <= m:=by clear*-mn;(first|lia +qlia|omega)
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;(first|lia +qlia|omega)
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by (first|lia +qlia|omega)
 have f13:0 <= H:=by clear*-mh;(first|lia +qlia|omega)
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;(first|lia +qlia|omega)
 have f15:0 <= (wci 4 τ):=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f16:0 <= (wci 4 τ)-τ+4:=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f17:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 4 τ)-τ:=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f18:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have f19:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have f20:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;(first|lia +qlia|omega)
 have f21:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+0:=by clear*-pol;(first|lia +qlia|omega)
 have f25:0 <= -a/\0 <= -(if (1:ℤ) <= a then (1:ℤ) else 0)\/0 <= a-1/\0 <= (if (1:ℤ) <= a then (1:ℤ) else 0)-1/\0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>(first|lia +qlia|omega)
 have f26:0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>(first|lia +qlia|omega)
 have f34:0 <= τ-4*(τ/4)/\0 <= -(τ-4*(τ/4)):=by clear*-dv;(first|lia +qlia|omega)
 have f35:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-az;(first|lia +qlia|omega)
 have f36:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-sz;(first|lia +qlia|omega)
 have f37:0 <= (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0 <= -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):=by clear*-hrz;(first|lia +qlia|omega)
 have f98:0 <= (wci 4 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;(first|lia +qlia|omega)
 have f112:0 <= τ:=by exact s.ht
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 4 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 by_contra! bad64
 have bad:0 <= -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((wci 4 τ))+56791*(i)+224671*(m)-1013588*((a%2))-383376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0):=by clear*-bad64;(first|lia +qlia|omega)
 obtain f25|f25:=f25
 ·obtain f19|f19:=f19
  ·linarith only[bad,f10,f13,f14,f15,f19,f25,f5,f9]
  ·obtain f20|f20|f20|f20:=f20
   ·linarith only[f19,f20]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f19,hh3]
    ·obtain hh4|hh4:=lt_or_ge (τ/4) 1
     ·linarith only[f11,f34,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge (t/2) 1
      ·linarith only[f13,f19,f36,f6,f7,hh5]
      ·obtain hh6|hh6:=lt_or_ge ρ 2
       ·linarith only[f14,f25,f34,hh4,hh6]
       ·obtain hh7|hh7:=lt_or_ge (ρ/2) 1
        ·linarith only[f12,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (a+y+ρ-2*τ) (-5)
         ·obtain hh9|hh9:=lt_or_ge τ 5
          ·linarith only[bad,f10,f15,f18,f25,f36,f5,f6,f9,hh5,hh6,hh9]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 3
           ·linarith only[f11,hh10,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/4) 2
            ·linarith only[f11,f34,hh10,hh11]
            ·obtain f17|f17|f17:=f17
             ·linarith only[f17,f34,hh11]
             ·linarith only[bad,f10,f14,f16,f17,f18,f25,f36,f5,f6,f9,hh5]
             ·linarith only[bad,f10,f11,f13,f14,f17,f18,f25,f4,f9,hh10]
         ·linarith only[bad,f10,f16,f18,f25,f36,f5,f6,f9,hh5,hh6,hh8]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f4,f7,f9]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f4,f7,f9]
 ·obtain f19|f19:=f19
  ·obtain hh2|hh2:=lt_or_ge t 1
   ·linarith only[f13,f18,f25,f6,hh2]
   ·obtain f21|f21:=f21
    ·linarith only[f19,f21]
    ·obtain hh4|hh4:=lt_or_ge (t/2) 1
     ·linarith only[f36,hh2,hh4]
     ·obtain hh5|hh5:=lt_or_ge (a+y+ρ-2*τ) 3
      ·linarith only[bad,f10,f15,f18,f19,f21,f26,f36,f4,f6,f9,hh4,hh5]
      ·try (have:=hp (by (first|lia +qlia|omega)));unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega)
  ·obtain f20|f20|f20|f20:=f20
   ·linarith only[f19,f20]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f19,hh3]
    ·obtain hh4|hh4:=lt_or_ge (τ/4) 1
     ·linarith only[f11,f34,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) (-2)
      ·obtain hh6|hh6:=lt_or_ge ρ 2
       ·obtain hh7|hh7:=lt_or_ge τ 6
        ·linarith only[f14,f19,f35,hh5,hh6,hh7]
        ·linarith only[bad,f10,f14,f16,f18,f20,f26,f4,f9,hh6,hh7]
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 3
        ·linarith only[f11,f19,f25,f35,hh5,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (τ/4) 2
         ·linarith only[f11,f34,hh7,hh8]
         ·obtain f17|f17|f17:=f17
          ·linarith only[f17,f34,hh8]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 5
           ·linarith only[f11,f17,hh10]
           ·obtain hh11|hh11:=lt_or_ge (τ/4) 3
            ·linarith only[f11,f34,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge ρ 5
             ·linarith only[bad,f10,f14,f16,f18,f20,f26,f34,f4,f9,hh11,hh12]
             ·obtain hh13|hh13:=lt_or_ge (t/2) 1
              ·linarith only[f13,f19,f25,f36,f6,hh13]
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 7
               ·linarith only[bad,f10,f11,f16,f18,f25,f26,f36,f4,f6,f9,hh12,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge (τ/4) 4
                ·linarith only[f11,f34,hh14,hh15]
                ·linarith only[bad,f10,f14,f16,f18,f20,f26,f34,f36,f4,f6,f9,hh13,hh15]
          ·linarith only[bad,f10,f13,f14,f17,f18,f25,f26,f4,f9,hh6]
      ·obtain hh6|hh6:=lt_or_ge (ρ/2) 1
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f10,f14,f15,f18,f20,f26,f34,f4,f9,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 3
         ·linarith only[f12,f19,f20,f34,f6,hh4,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (t/2) 2
          ·linarith only[f36,hh8,hh9]
          ·linarith only[bad,f10,f16,f18,f20,f26,f35,f36,f4,f6,f9,hh5,hh7,hh9]
       ·obtain hh7|hh7:=lt_or_ge (t/2) 1
        ·linarith only[f13,f19,f25,f36,f6,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
         ·linarith only[f35,f36,f37,hh5,hh7,hh8]
         ·linarith only[bad,f10,f12,f13,f15,f16,f18,f26,f37,f4,f6,f9,hh6,hh8]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f26,f4,f9]
   ·linarith only[bad,f10,f13,f15,f18,f19,f20,f25,f26,f4,f9]
private theorem qX2 {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 <= l/\l <= 4):
 0  <=  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((wci 4 τ))+56791*(i)+224671*(m)-1013588*((a%2))-3936928:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f:=s.fl lev.2
 have az:=f.az (by (first|lia +qlia|omega))
 have sz:=f.sz (by (first|lia +qlia|omega))
 have rz:=f.rz (by (first|lia +qlia|omega))
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;(first|lia +qlia|omega)
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by (first|lia +qlia|omega)
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by (first|lia +qlia|omega)
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by (first|lia +qlia|omega)
 have f5:0 <= a-(a%2):=by clear*-ha;(first|lia +qlia|omega)
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;(first|lia +qlia|omega)
 have f8:0 <= τ:=by clear*-ht;(first|lia +qlia|omega)
 have f9:0 <= i:=by clear*-hn;(first|lia +qlia|omega)
 have f10:0 <= m:=by clear*-mn;(first|lia +qlia|omega)
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;(first|lia +qlia|omega)
 have f13:0 <= H:=by clear*-mh;(first|lia +qlia|omega)
 have f14:0 <= (8*a+20*ρ-8*τ)-16:=by clear*-d;(first|lia +qlia|omega)
 have f15:0 <= (wci 4 τ):=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f16:0 <= (wci 4 τ)-τ+4:=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f17:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 4 τ)-τ:=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f18:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have f19:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>(first|lia +qlia|omega)
 have f21:0 <= a-1/\0 <= -(a-1):=by clear*-sim;(first|lia +qlia|omega)
 have f23:0 <= τ-4*(τ/4)/\0 <= -(τ-4*(τ/4)):=by clear*-dv;(first|lia +qlia|omega)
 have f24:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-az;(first|lia +qlia|omega)
 have f25:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-sz;(first|lia +qlia|omega)
 have f26:0 <= (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0 <= -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):=by clear*-hrz;(first|lia +qlia|omega)
 have f98:0 <= (wci 4 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;(first|lia +qlia|omega)
 have f112:0 <= τ:=by exact s.ht
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 4 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 by_contra! bad64
 have bad:0 <= -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((wci 4 τ))+56791*(i)+224671*(m)-1013588*((a%2))-3936928):=by clear*-bad64;(first|lia +qlia|omega)
 exact _go 120 (_B 7 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (t)) (_L (a)))) (_B 5 (_B 4 (_L (H)) (_L (y))) (_B 6 (_L (i)) (_L (m))))) (_B 11 (_B 9 (_B 8 (_L (τ)) (_L (τ/2))) (_B 10 (_L (ρ)) (_L (((wci 4 τ)))))) (_B 13 (_B 12 (_L (τ/4)) (_L ((a+y+ρ-2*τ)/2))) (_B 14 (_L (t/2)) (_L ((a+y+ρ-2*τ+t)/4)))))) (_B 20 (_B 10 (_B 5 (_B 2 (_B 1 (_L (_p _v0)) (_L (_p (_s (_n 1) _v0)))) (_B 3 (_L (_p (_s (_s (_s (_m 2 _v1) _v2) _v3) _v4))) (_B 4 (_L (_p (_g (_s (_s (_s (_m 2 _v1) _v2) _v3) _v4)))) (_L (_p _v5))))) (_B 7 (_B 6 (_L (_p _v6)) (_L (_p (_s _v7 (_m 2 _v8))))) (_B 8 (_L (_p (_g (_s _v7 (_m 2 _v8))))) (_B 9 (_L (_p _v3)) (_L (_p (_s (_s (_a (_m 8 _v2) (_m 20 _v9)) (_m 8 _v7)) (_n 16)))))))) (_B 15 (_B 12 (_B 11 (_L (_p _v10)) (_L (_p (_a (_s _v10 _v7) (_n 4))))) (_B 13 (_L (_al (_p (_s (_n 7) _v7)) (_al (_p (_s _v7 (_n 9))) (_p (_s _v10 _v7))))) (_B 14 (_L (_p _v4)) (_L (_p (_s (_n 1) _v4)))))) (_B 17 (_B 16 (_L (_al (_bo (_p (_g _v7)) (_p (_g _v4))) (_bo (_p (_s _v7 (_n 1))) (_p (_s _v4 (_n 1)))))) (_L (_p (_s _v2 (_n 1))))) (_B 18 (_L (_p (_g (_s _v2 (_n 1))))) (_B 19 (_L (_p (_s _v7 (_m 4 _v11)))) (_L (_p (_g (_s _v7 (_m 4 _v11)))))))))) (_B 30 (_B 25 (_B 22 (_B 21 (_L (_p (_s (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)) (_m 2 _v12)))) (_L (_p (_g (_s (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)) (_m 2 _v12)))))) (_B 23 (_L (_p (_s _v1 (_m 2 _v13)))) (_B 24 (_L (_p (_g (_s _v1 (_m 2 _v13))))) (_L (_p (_s (_a (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)) _v1) (_m 4 _v14))))))) (_B 27 (_B 26 (_L (_p (_g (_s (_a (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)) _v1) (_m 4 _v14))))) (_L (_p (_s (_g (_n 1)) (_s (_s (_a (_a (_a (_s (_s (_s (_a (_m 286776 (_s (_a (_m 8 _v2) (_m 20 _v9)) (_m 8 _v7))) (_m 1742940 _v3)) (_m 37148 _v2)) (_m 32986 _v4)) (_m 1705782 _v7)) (_m 2132230 _v10)) (_m 56791 _v5)) (_m 224671 _v6)) (_m 1013588 _v0)) (_n 3936928)))))) (_B 28 (_L _0) (_B 29 (_L _0) (_L _0))))) (_B 35 (_B 32 (_B 31 (_L _0) (_L _0)) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0)))) (_B 38 (_B 36 (_L _0) (_B 37 (_L _0) (_L _0))) (_B 39 (_L _0) (_B 40 (_L _0) (_L _0))))))) (_E _v1 0 (_V 5 0x21b01020110010d0108) (_J 15 (_V 11 0x3530b80e6f775c2841a985c0e0c3ddd503811b29780e446c64d839c1a07360e3c82241838a0460380e240db67c385011a) (_E _v8 0 (_V 3 0x21d010f0107) (_E _v11 0 (_V 4 0x41e021d01130106) (_E _v13 0 (_V 3 0x21f011b0117) (_E _v14 (-1) (_E _v9 2 (_V 8 0x10211020081f041904160411041c0109) (_E _v7 5 (_V 8 0x22201210420021f011901160110011c) (_E _v11 1 (_V 3 0x42301220113) (_J 12 (_V 3 0x4230112010c) (_J 12 (_E _v8 4 (_V 3 0x224010c0107) (_E _v11 2 (_V 4 0x425022401130106) (_E _v0 0 (_V 13 0x6a61700e7c3ddd503a61a07400e97775c2841a985c0e0cd4c2e03960681d00e486ca5e03911b19360e3882241838b0460380e240db67c385011a) (_E _v12 (-9) (_E _v9 5 (_V 5 0x14282025081208110109) (_V 12 0x1a985c039f1044880ea3775c2841a985c0e0c3ddd503813530b80e58529ea03911b19360e3882241838b038ffe0e240db67c385011a)) (_V 12 0x2bc23003a7024a23401297775c2840f77540e055e11803949288d00e48d44ef039158053a0e3882241838b1a985c0e200db67c385011a))))) (_V 10 0x4112203a1ddd70a103ddd5038105f0b40e42036828e2089060e300e3ff83891a985c0e200db67c385011a)))))) (_V 13 0xd4c2e00e83b138a039eddd70a106a61703830f77540e04d4c2e03983b138a0e48ec4e003915049ee0e3882241838a01b7620e240db67c385011a))))))) 27 ⟨⟨⟨⟨⟨f4.1,f4.2⟩,⟨f6.1,⟨f6.2,f9⟩⟩⟩,⟨⟨f10,f11.1⟩,⟨f11.2,⟨f13,f14⟩⟩⟩⟩,⟨⟨⟨f15,f16⟩,⟨f17,⟨f18.1,f18.2⟩⟩⟩,⟨⟨f19,f21.1⟩,⟨f21.2,⟨f23.1,f23.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨f24.1,f24.2⟩,⟨f25.1,⟨f25.2,f26.1⟩⟩⟩,⟨⟨f26.2,bad⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem xit {l:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 l a H ρ τ y t φ i m) (dv:(4:ℤ)∣τ)
 (lev:3 <= l/\l <= 4):
 0  <=  286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((wci 4 τ))+56791*(i)+224671*(m)-1013588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f:=s.fl lev.2
 have az:=f.az (by (first|lia +qlia|omega))
 have sz:=f.sz (by (first|lia +qlia|omega))
 have rz:=f.rz (by (first|lia +qlia|omega))
 have hrz:(a+y+ρ-2*τ+t)%4=0:=by clear*-az sz rz;(first|lia +qlia|omega)
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by (first|lia +qlia|omega)
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by (first|lia +qlia|omega)
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by (first|lia +qlia|omega)
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by (first|lia +qlia|omega)
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by (first|lia +qlia|omega)
 have f5:0 <= a-(a%2):=by clear*-ha;(first|lia +qlia|omega)
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;(first|lia +qlia|omega)
 have f7:0 <= a:=by clear*-ha;(first|lia +qlia|omega)
 have f8:0 <= τ:=by clear*-ht;(first|lia +qlia|omega)
 have f9:0 <= i:=by clear*-hn;(first|lia +qlia|omega)
 have f10:0 <= m:=by clear*-mn;(first|lia +qlia|omega)
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;(first|lia +qlia|omega)
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by (first|lia +qlia|omega)
 have f13:0 <= H:=by clear*-mh;(first|lia +qlia|omega)
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;(first|lia +qlia|omega)
 have f15:0 <= (wci 4 τ):=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f16:0 <= (wci 4 τ)-τ+4:=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f17:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 4 τ)-τ:=by unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f18:0 <= y/\0 <= 1-y:=by clear*-yl yh;(first|lia +qlia|omega)
 have f19:0 <= -τ\/0 <= -y:=by clear*-yu;(first|lia +qlia|omega)
 have f21:0 <= (8*a+20*ρ-8*τ)-a+3*y\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H:=by clear*-pol;(first|lia +qlia|omega)
 have f22:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-1\/0 <= H-a:=by clear*-pos d;(first|lia +qlia|omega)
 have f30:0 <= (8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0 <= (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0 <= (8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-ext0;(first|lia +qlia|omega)
 have f32:0 <= τ-4*(τ/4)/\0 <= -(τ-4*(τ/4)):=by clear*-dv;(first|lia +qlia|omega)
 have f33:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-az;(first|lia +qlia|omega)
 have f34:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-sz;(first|lia +qlia|omega)
 have f35:0 <= (a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)/\0 <= -((a+y+ρ-2*τ)+t-4*((a+y+ρ-2*τ+t)/4)):=by clear*-hrz;(first|lia +qlia|omega)
 have f98:0 <= (wci 4 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;(first|lia +qlia|omega)
 have f112:0 <= τ:=by exact s.ht
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 4 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>(first|lia +qlia|omega)
 by_contra! bad64
 have bad:0 <= -1-(286776*((8*a+20*ρ-8*τ))+1742940*(H)-37148*(a)-32986*(y)-1705782*(τ)+2132230*((wci 4 τ))+56791*(i)+224671*(m)-1013588*((a%2))+0):=by clear*-bad64;(first|lia +qlia|omega)
 obtain hh0|hh0:=lt_or_ge y 1
 ·obtain f21|f21:=f21
  ·obtain hh2|hh2:=lt_or_ge a 1
   ·obtain hh3|hh3:=lt_or_ge (a+y+ρ-2*τ) 0
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     ·obtain hh5|hh5:=lt_or_ge ρ 1
      ·linarith only[bad,f10,f13,f14,f15,f5,f9,hh0,hh2,hh5]
      ·obtain hh6|hh6:=lt_or_ge τ 2
       ·linarith only[bad,f10,f13,f15,f4,f7,f9,hh0,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (τ/4) 1
        ·linarith only[f32,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge ρ 2
         ·linarith only[f14,f32,hh2,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (ρ/2) 1
          ·linarith only[f12,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1)
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 3
            ·linarith only[f11,f13,f18,f35,f6,f7,hh10,hh11,hh8]
            ·obtain hh12|hh12:=lt_or_ge (τ/4) 2
             ·linarith only[f11,f32,hh11,hh12]
             ·obtain f17|f17|f17:=f17
              ·linarith only[f17,f32,hh12]
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 5
               ·linarith only[f11,f17,hh14]
               ·obtain hh15|hh15:=lt_or_ge (τ/4) 3
                ·linarith only[f11,f32,hh14,hh15]
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) (-9)
                 ·obtain hh17|hh17:=lt_or_ge τ 13
                  ·linarith only[f14,f18,f33,f7,hh16,hh17]
                  ·obtain hh18|hh18:=lt_or_ge (τ/2) 7
                   ·linarith only[f11,hh17,hh18]
                   ·obtain hh19|hh19:=lt_or_ge (τ/4) 4
                    ·linarith only[f11,f32,hh18,hh19]
                    ·obtain hh20|hh20:=lt_or_ge ρ 7
                     ·linarith only[f14,f32,hh19,hh2,hh20]
                     ·obtain hh21|hh21:=lt_or_ge (τ/2) 9
                      ·linarith only[bad,f10,f11,f13,f16,f5,f7,f9,hh0,hh20,hh21]
                      ·obtain hh22|hh22:=lt_or_ge (τ/4) 5
                       ·linarith only[f11,f32,hh21,hh22]
                       ·first | linarith only[bad,f10,f13,f14,f16,f32,f5,f9,hh0,hh2,hh22] | (unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega))
                 ·linarith only[bad,f10,f13,f16,f32,f33,f4,f9,hh0,hh15,hh16,hh2]
              ·linarith only[bad,f10,f11,f13,f14,f17,f5,f9,hh0,hh11,hh2]
           ·linarith only[bad,f10,f15,f32,f35,f5,f6,f9,hh0,hh10,hh2,hh7,hh8]
     ·linarith only[bad,f10,f13,f14,f15,f33,f5,f9,hh0,hh2,hh4]
    ·linarith only[bad,f10,f13,f14,f15,f5,f9,hh0,hh2,hh3]
   ·obtain hh3|hh3:=lt_or_ge t 1
    ·linarith only[f13,f18,f6,hh2,hh3]
    ·obtain f30|f30|f30:=f30
     ·obtain hh5|hh5:=lt_or_ge (t/2) 1
      ·linarith only[f34,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge (a/2) 2
       ·obtain hh7|hh7:=lt_or_ge (τ/4) 1
        ·linarith only[bad,f10,f14,f15,f3,f32,f34,f4,f6,f9,hh0,hh5,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·obtain hh9|hh9:=lt_or_ge (ρ/2) 1
          ·linarith only[f12,f14,f3,f32,f4,hh7,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 3
           ·linarith only[bad,f10,f11,f12,f15,f34,f4,f6,f9,hh0,hh10,hh2,hh5,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/4) 2
            ·linarith only[f11,f32,hh10,hh11]
            ·obtain f17|f17|f17:=f17
             ·linarith only[f17,f32,hh11]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 5
              ·linarith only[f11,f17,hh13]
              ·linarith only[bad,f10,f11,f16,f21,f3,f34,f4,f6,f9,hh0,hh13,hh5,hh8]
             ·linarith only[bad,f10,f12,f13,f14,f17,f4,f6,f9,hh0,hh3,hh9]
         ·obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 1
          ·linarith only[f21,hh0,hh2,hh9]
          ·obtain hh10|hh10:=lt_or_ge ρ 2
           ·obtain hh11|hh11:=lt_or_ge (ρ/2) 1
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
             ·linarith only[f18,f21,f30,f34,f35,f6,hh10,hh12,hh5]
             ·linarith only[bad,f10,f14,f15,f3,f32,f35,f4,f6,f9,hh0,hh12,hh6,hh7]
            ·linarith only[f12,hh10,hh11]
           ·obtain hh11|hh11:=lt_or_ge (ρ/2) 1
            ·linarith only[f12,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge τ 6
             ·linarith only[bad,f10,f16,f3,f34,f4,f6,f9,hh0,hh10,hh12,hh5,hh8]
             ·obtain hh13|hh13:=lt_or_ge (τ/4) 2
              ·linarith only[f32,hh12,hh13]
              ·obtain f17|f17|f17:=f17
               ·linarith only[f17,f32,hh13]
               ·obtain hh15|hh15:=lt_or_ge (τ/2) 5
                ·linarith only[f11,f17,hh15]
                ·obtain hh16|hh16:=lt_or_ge (τ/4) 3
                 ·linarith only[f11,f32,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (ρ/2) 2
                  ·linarith only[f12,f14,f3,f32,f4,hh16,hh17,hh6]
                  ·obtain hh18|hh18:=lt_or_ge a 3
                   ·first | linarith only[bad,f10,f12,f14,f16,f3,f34,f6,f9,hh0,hh17,hh18,hh5,hh8] | (unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega))
                   ·obtain hh19|hh19:=lt_or_ge ((a+y+ρ-2*τ)/2) (-8)
                    ·obtain hh20|hh20:=lt_or_ge τ 13
                     ·linarith only[f12,f18,f33,hh17,hh18,hh19,hh20]
                     ·obtain hh21|hh21:=lt_or_ge (τ/2) 7
                      ·linarith only[f11,hh20,hh21]
                      ·linarith only[bad,f10,f11,f16,f18,f3,f30,f34,f4,f6,f9,hh21,hh5,hh8]
                    ·linarith only[bad,f10,f13,f16,f3,f32,f33,f4,f9,hh0,hh16,hh19,hh6]
               ·linarith only[bad,f10,f13,f14,f17,f3,f4,f9,hh0,hh10,hh8]
       ·obtain hh7|hh7:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
        ·obtain hh8|hh8:=lt_or_ge t 4
         ·obtain hh9|hh9:=lt_or_ge (t/2) 2
          ·obtain hh10|hh10:=lt_or_ge ρ 1
           ·linarith only[bad,f10,f15,f18,f3,f30,f4,f6,f9,hh10,hh6,hh8]
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 6
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
             ·obtain hh13|hh13:=lt_or_ge τ 5
              ·linarith only[f18,f3,f33,f4,hh10,hh12,hh13,hh6]
              ·obtain hh14|hh14:=lt_or_ge (τ/2) 3
               ·linarith only[f11,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge (τ/4) 2
                ·linarith only[f11,f32,hh14,hh15]
                ·obtain f17|f17|f17:=f17
                 ·linarith only[f17,f32,hh15]
                 ·obtain hh17|hh17:=lt_or_ge (τ/2) 5
                  ·linarith only[f11,f17,hh17]
                  ·linarith only[bad,f10,f11,f13,f16,f18,f3,f30,f4,f9,hh17,hh6]
                 ·linarith only[bad,f10,f13,f14,f17,f3,f4,f9,hh0,hh10,hh6]
             ·linarith only[bad,f10,f13,f15,f3,f33,f4,f9,hh0,hh10,hh12,hh6]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
             ·linarith only[bad,f10,f13,f16,f18,f3,f33,f34,f6,f9,hh11,hh12,hh6,hh9]
             ·linarith only[bad,f10,f13,f15,f3,f33,f4,f9,hh0,hh10,hh12,hh6]
          ·linarith only[f34,hh8,hh9]
         ·obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
          ·obtain hh10|hh10:=lt_or_ge τ 5
           ·linarith only[bad,f10,f14,f15,f18,f3,f33,f6,f9,hh10,hh6,hh8,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/2) 3
            ·linarith only[f11,hh10,hh11]
            ·linarith only[bad,f10,f11,f16,f18,f3,f30,f4,f6,f9,hh11,hh6,hh8]
          ·linarith only[bad,f10,f15,f16,f30,f33,f4,f6,f9,hh0,hh8,hh9]
        ·linarith only[bad,f10,f13,f15,f3,f30,f33,f4,f9,hh0,hh6,hh7]
     ·obtain hh5|hh5:=lt_or_ge (t/2) 1
      ·linarith only[f34,hh3,hh5]
      ·unfold wci ucQ at bad64;split_ifs at bad64<;>(rcases ext0 with h1|h1|h1<;>(first|lia +qlia|omega))
     ·linarith only[bad,f10,f13,f15,f30,f4,f6,f8,f9,hh0,hh3]
  ·obtain hh2|hh2:=lt_or_ge (a+y+ρ-2*τ) 0
   ·obtain hh3|hh3:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
    ·obtain hh4|hh4:=lt_or_ge ρ 1
     ·obtain hh5|hh5:=lt_or_ge (τ/4) 1
      ·linarith only[f14,f18,f32,f33,hh3,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (a%2) 1
       ·linarith only[bad,f10,f14,f15,f21,f32,f9,hh0,hh4,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·linarith only[f14,f3,f32,f4,hh4,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) (-1)
         ·linarith only[bad,f10,f16,f18,f21,f3,f33,f9,hh4,hh6,hh7,hh8]
         ·linarith only[bad,f10,f15,f21,f32,f33,f4,f9,hh0,hh4,hh5,hh8]
     ·obtain hh5|hh5:=lt_or_ge τ 2
      ·linarith only[bad,f10,f13,f15,f4,f7,f9,hh0,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (τ/4) 1
       ·linarith only[f32,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge ρ 2
        ·obtain hh8|hh8:=lt_or_ge a 2
         ·linarith only[f14,f32,hh6,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·linarith only[f3,f4,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge t 2
           ·linarith only[f18,f21,f32,f6,hh10,hh6,hh7]
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) (-2)
            ·obtain hh12|hh12:=lt_or_ge τ 5
             ·linarith only[f18,f33,hh11,hh12,hh4,hh8]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 3
              ·linarith only[f11,hh12,hh13]
              ·obtain hh14|hh14:=lt_or_ge (τ/4) 2
               ·linarith only[f11,f32,hh13,hh14]
               ·linarith only[bad,f10,f14,f16,f21,f32,f4,f9,hh0,hh14,hh7]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ+t)/4) 0
             ·linarith only[f33,f35,hh10,hh11,hh12]
             ·obtain hh13|hh13:=lt_or_ge a 6
              ·obtain hh14|hh14:=lt_or_ge H 1
               ·obtain hh15|hh15:=lt_or_ge a 5
                ·linarith only[f32,f35,f6,hh0,hh12,hh14,hh15,hh6,hh7]
                ·obtain hh16|hh16:=lt_or_ge t 3
                 ·linarith only[f13,f18,f6,hh15,hh16]
                 ·linarith only[f6,hh0,hh13,hh14,hh16]
               ·linarith only[bad,f10,f15,f16,f35,f4,f6,f9,hh0,hh12,hh14,hh4]
              ·linarith only[bad,f10,f13,f16,f35,f4,f6,f9,hh0,hh12,hh13,hh4]
        ·obtain hh8|hh8:=lt_or_ge (ρ/2) 1
         ·linarith only[f12,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge ((a+y+ρ-2*τ+t)/4) (-1)
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 3
           ·linarith only[f11,f13,f18,f35,f6,f7,hh10,hh7,hh9]
           ·obtain hh11|hh11:=lt_or_ge (τ/4) 2
            ·linarith only[f11,f32,hh10,hh11]
            ·obtain f17|f17|f17:=f17
             ·linarith only[f17,f32,hh11]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 5
              ·linarith only[f11,f17,hh13]
              ·obtain hh14|hh14:=lt_or_ge (τ/4) 3
               ·linarith only[f11,f32,hh13,hh14]
               ·obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) (-9)
                ·obtain hh16|hh16:=lt_or_ge τ 13
                 ·linarith only[f14,f18,f33,f7,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (τ/2) 7
                  ·linarith only[f11,hh16,hh17]
                  ·obtain hh18|hh18:=lt_or_ge (τ/4) 4
                   ·linarith only[f11,f32,hh17,hh18]
                   ·obtain hh19|hh19:=lt_or_ge ρ 7
                    ·obtain hh20|hh20:=lt_or_ge (ρ/2) 3
                     ·linarith only[bad,f10,f12,f14,f16,f21,f32,f4,f9,hh0,hh18,hh20]
                     ·obtain hh21|hh21:=lt_or_ge (t/2) 1
                      ·linarith only[f13,f14,f18,f32,f34,f6,hh18,hh19,hh21]
                      ·linarith only[bad,f10,f12,f14,f16,f21,f34,f4,f6,f9,hh0,hh20,hh21]
                    ·obtain hh20|hh20:=lt_or_ge (τ/2) 9
                     ·linarith only[bad,f10,f11,f13,f16,f5,f7,f9,hh0,hh19,hh20]
                     ·obtain hh21|hh21:=lt_or_ge (τ/4) 5
                      ·linarith only[f11,f32,hh20,hh21]
                      ·first | linarith only[bad,f10,f13,f14,f16,f21,f32,f5,f9,hh0,hh21] | (unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega))
                ·obtain hh16|hh16:=lt_or_ge t 1
                 ·linarith only[bad,f10,f13,f16,f32,f33,f5,f6,f9,hh0,hh14,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (a/2) 1
                  ·linarith only[bad,f10,f16,f3,f32,f33,f4,f6,f9,hh0,hh14,hh15,hh16,hh17]
                  ·obtain f22|f22|f22:=f22
                   ·linarith only[f22,hh5]
                   ·obtain hh19|hh19:=lt_or_ge (ρ/2) 2
                    ·linarith only[bad,f10,f12,f16,f21,f22,f32,f4,f9,hh0,hh14,hh19]
                    ·obtain hh20|hh20:=lt_or_ge H 2
                     ·obtain hh21|hh21:=lt_or_ge t 2
                      ·obtain hh22|hh22:=lt_or_ge (t/2) 1
                       ·linarith only[f34,hh16,hh22]
                       ·linarith only[f34,hh21,hh22]
                      ·obtain hh22|hh22:=lt_or_ge ((a+y+ρ-2*τ)/2) (-8)
                       ·obtain hh23|hh23:=lt_or_ge τ 13
                        ·linarith only[f12,f33,f6,hh19,hh20,hh21,hh22,hh23]
                        ·linarith only[bad,f10,f16,f21,f33,f4,f6,f9,hh0,hh15,hh21,hh23]
                       ·linarith only[bad,f10,f12,f13,f16,f32,f33,f4,f9,hh0,hh14,hh19,hh22]
                     ·linarith only[bad,f10,f12,f16,f22,f3,f33,f9,hh0,hh15,hh17,hh19,hh20]
                   ·first | linarith only[bad,f10,f16,f21,f22,f3,f32,f4,f9,hh0,hh14,hh17] | (unfold wci ucQ at bad64;split_ifs at bad64<;>(first|lia +qlia|omega))
             ·linarith only[bad,f10,f13,f14,f17,f4,f5,f9,hh0,hh7]
          ·obtain hh10|hh10:=lt_or_ge a 1
           ·linarith only[bad,f10,f15,f32,f35,f5,f6,f9,hh0,hh10,hh6,hh7,hh9]
           ·obtain hh11|hh11:=lt_or_ge (t/2) 1
            ·linarith only[f13,f18,f34,f6,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge (τ/4) 2
             ·linarith only[bad,f10,f15,f32,f34,f4,f6,f9,hh0,hh10,hh11,hh12,hh7]
             ·linarith only[bad,f10,f13,f16,f32,f35,f4,f6,f9,hh0,hh12,hh7,hh9]
    ·linarith only[f33,hh2,hh3]
   ·obtain f22|f22|f22:=f22
    ·linarith only[bad,f10,f13,f14,f15,f21,f22,f5,f9,hh0]
    ·obtain hh4|hh4:=lt_or_ge a 1
     ·linarith only[bad,f10,f13,f15,f22,f5,f9,hh0,hh2,hh4]
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·linarith only[f13,f18,f6,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f34,hh5,hh6]
       ·linarith only[bad,f10,f13,f15,f21,f34,f4,f6,f9,hh0,hh2,hh6]
    ·linarith only[bad,f10,f13,f15,f21,f22,f5,f9,hh0,hh2]
 ·obtain hh1|hh1:=lt_or_ge t 1
  ·linarith only[f13,f6,f7,hh0,hh1]
  ·obtain hh2|hh2:=lt_or_ge (t/2) 1
   ·linarith only[f34,hh1,hh2]
   ·obtain f30|f30|f30:=f30
    ·obtain f19|f19:=f19
     ·linarith only[bad,f10,f14,f15,f18,f19,f30,f34,f4,f6,f9,hh2]
     ·linarith only[f19,hh0]
    ·obtain hh4|hh4:=lt_or_ge (ρ/2) 0
     ·obtain hh5|hh5:=lt_or_ge a 3
      ·linarith only[f12,f14,f8,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
       ·linarith only[bad,f10,f13,f15,f30,f33,f4,f9,hh0,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (t/2) 2
        ·linarith only[bad,f10,f13,f15,f18,f33,f34,f4,f6,f8,f9,hh6,hh7]
        ·unfold wci ucQ at bad64;split_ifs at bad64<;>(rcases ext0 with h1|h1|h1 <;>
         first
         | omega
         | (have hz:τ=0:=by (first|lia +qlia|omega)
            have hr:ρ<0:=by (first|lia +qlia|omega)
            have pol:=(s.ext62 rfl).2 hz hr
            unfold BetaExteriorPoleClass at pol
            rcases pol with pol|pol|pol<;>(first|lia +qlia|omega))
         | (obtain hρ|hρ:=lt_or_ge ρ (-2)<;>(first|lia +qlia|omega))
         | (obtain ht|ht:=lt_or_ge (t/2) 3 <;>
            obtain hρ|hρ:=lt_or_ge ρ (-3) <;>
            (first | omega | (rcases (show t/2=1\/t/2=2 by (first|lia +qlia|omega)) with hj|hj <;>
              (first | omega | (rcases (show ρ = -3\/ρ = -2\/ρ = -1 by (first|lia +qlia|omega)) with x|x|x<;>(first|lia +qlia|omega)))))))
     ·linarith only[bad,f10,f12,f13,f15,f18,f30,f34,f4,f6,f9,hh2,hh4]
    ·unfold wci ucQ at bad64;split_ifs at bad64<;>(rcases ext0 with h1|h1|h1 <;>
         first
         | omega
         | (have hz:τ=0:=by (first|lia +qlia|omega)
            have hr:ρ<0:=by (first|lia +qlia|omega)
            have pol:=(s.ext62 rfl).2 hz hr
            unfold BetaExteriorPoleClass at pol
            rcases pol with pol|pol|pol<;>(first|lia +qlia|omega))
         | (obtain hρ|hρ:=lt_or_ge ρ (-2)<;>(first|lia +qlia|omega))
         | (obtain ht|ht:=lt_or_ge (t/2) 3 <;>
            obtain hρ|hρ:=lt_or_ge ρ (-3) <;>
            (first | omega | (rcases (show t/2=1\/t/2=2 by (first|lia +qlia|omega)) with hj|hj <;>
              (first | omega | (rcases (show ρ = -3\/ρ = -2\/ρ = -1 by (first|lia +qlia|omega)) with x|x|x<;>(first|lia +qlia|omega)))))))
theorem xbQ {h:ℤ} {l:ℕ} (level:h=4) (jl:3<=l/\l<=4):
 jpS ⟨286776,1742940,-37148,-32986,-1705782,2132230,0⟩ wxB h l:=by
 subst h
 intro k a H ρ τ y t φ i m s dv
 have cap:=s.kind
 interval_cases k
 ·have v:=zgZ s dv jl
  have parity:a%2<=1:=by (first|lia +qlia|omega)
  norm_num [wxB,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v,parity]
 ·have v:=zhm s dv jl
  have parity:a%2<=1:=by (first|lia +qlia|omega)
  norm_num [wxB,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v,parity]
 ·have v:=qXm s dv jl
  by_cases ap:(1:ℤ) <= a<;>norm_num [wxB,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢<;>linarith only[v]
 ·have v:=qX2 s dv jl
  norm_num [wxB,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=xit s dv jl
  norm_num [wxB,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
