import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.BetaReceiptDefs76
import ProximityPrize.SubmissionBinaryLower.BetaTapeOne70
import ProximityPrize.SubmissionBinaryLower.BetaTapeSecond70
set_option Elab.async false
set_option linter.all false
noncomputable section
open ProximityPrize.SubmissionBinaryLower.CutSumF
namespace ProximityPrize.SubmissionBinaryLower.ufn.J60
open ubQ.Jet60
set_option maxHeartbeats 12500000
set_option maxRecDepth 7000
def wpv:Rate:=⟨6291243,3014490,3936928,1003588,56791,279000,224671⟩
private theorem VdT {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:True):
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((wci 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= (τ)-2*(τ/2)/\0 <= 1-(τ)+2*(τ/2):=by omega
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by omega
 have f13:0 <= H+1:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)+12:=by clear*-d;omega
 have f15:0 <= (wci 1 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 1 τ)-τ+1:=by unfold wci ucQ;split_ifs<;>omega
 have f18:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f19:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+16\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+20:=by clear*-hp;omega
 have f21:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+13:=by clear*-pol;omega
 have f22:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-a\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear*-pol;omega
 have f98:0 <= (wci 1 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f102:0 <= 1-τ\/0 <= τ-3\/0 <= (wci 1 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((wci 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6291243):=by clear*-bad64;omega
 obtain f19|f19:=f19
 ·linarith only[bad,f10,f13,f14,f15,f19,f4,f9]
 ·obtain hh1|hh1:=lt_or_ge ρ 0
  ·obtain f22|f22|f22:=f22
   ·linarith only[f19,f22]
   ·linarith only[bad,f10,f13,f15,f16,f18,f22,f4,f9,hh1]
   ·first | linarith only[bad,f10,f14,f15,f18,f19,f22,f4,f9,hh1] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
  ·linarith only[bad,f10,f13,f14,f16,f18,f5,f7,f9,hh1]
private theorem VgS {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:True):
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((wci 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3014490:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= (τ)-2*(τ/2)/\0 <= 1-(τ)+2*(τ/2):=by omega
 have f13:0 <= H+1:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have f15:0 <= (wci 1 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 1 τ)-τ+1:=by unfold wci ucQ;split_ifs<;>omega
 have f17:0 <= 1-τ\/0 <= τ-3\/0 <= (wci 1 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f18:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f19:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+12\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-hp;omega
 have f21:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+11:=by clear*-pol;omega
 have f22:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-a\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have f25:0 <= (8*a+20*ρ-8*τ)+7\/0 <= H-a-1/\0 <= τ-1:=by clear*-d pos;omega
 have f26:0 <= (8*a+20*ρ-8*τ)-(-3)\/0 <= (-5)-(8*a+20*ρ-8*τ)\/0 <= τ-(1)\/0 <= (-1)-τ\/0 <= a-(8)\/0 <= (6)-a\/0 <= H-5:=by clear*-first;omega
 have f98:0 <= (wci 1 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f102:0 <= 1-τ\/0 <= τ-3\/0 <= (wci 1 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((wci 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3014490):=by clear*-bad64;omega
 obtain f19|f19:=f19
 ·obtain f25|f25:=f25
  ·obtain hh2|hh2:=lt_or_ge H 0
   ·obtain hh3|hh3:=lt_or_ge t 0
    ·linarith only[f13,f18,f6,f7,hh3]
    ·obtain hh4|hh4:=lt_or_ge (a/2) 1
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·linarith only[f25,f3,f4,f8,hh4,hh5]
      ·linarith only[bad,f10,f13,f15,f19,f4,f7,f9,hh5]
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·linarith only[f13,f18,f3,f4,f6,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (a/2) 2
       ·obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) 0
        ·obtain hh8|hh8:=lt_or_ge ρ (-1)
         ·linarith only[f25,f3,f4,f8,hh6,hh8]
         ·linarith only[bad,f10,f13,f15,f19,f3,f4,f9,hh4,hh8]
        ·linarith only[bad,f10,f13,f15,f19,f4,f9,hh7]
       ·obtain hh7|hh7:=lt_or_ge t 2
        ·linarith only[f13,f18,f3,f4,f6,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 3
         ·obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 0
          ·obtain hh10|hh10:=lt_or_ge ρ (-2)
           ·linarith only[f25,f3,f4,f8,hh10,hh8]
           ·linarith only[bad,f10,f15,f19,f3,f6,f9,hh10,hh2,hh6,hh7]
          ·linarith only[bad,f10,f13,f15,f19,f4,f9,hh9]
         ·obtain hh9|hh9:=lt_or_ge t 3
          ·linarith only[f13,f18,f3,f4,f6,hh8,hh9]
          ·obtain f21|f21:=f21
           ·linarith only[f19,f21]
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 0
            ·obtain f26|f26|f26|f26|f26|f26|f26:=f26
             ·linarith only[f26,hh11]
             ·linarith only[f19,f21,f26,f6,hh2,hh9]
             ·linarith only[f19,f26]
             ·linarith only[f26,f8]
             ·linarith only[f21,f26,hh11]
             ·linarith only[f19,f26,f6,hh2,hh9]
             ·linarith only[f26,hh2]
            ·linarith only[bad,f10,f13,f15,f19,f4,f9,hh11]
   ·obtain hh3|hh3:=lt_or_ge t 1
    ·linarith only[bad,f10,f15,f18,f19,f25,f5,f6,f9,hh2,hh3]
    ·obtain hh4|hh4:=lt_or_ge (a/2) 1
     ·linarith only[bad,f10,f15,f19,f25,f3,f4,f6,f9,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge ρ (-1)
      ·obtain f21|f21:=f21
       ·linarith only[f19,f21]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·linarith only[f25,f3,f4,f8,hh5,hh7]
        ·linarith only[bad,f10,f15,f19,f21,f3,f4,f9,hh2,hh7]
      ·linarith only[bad,f10,f15,f19,f3,f4,f9,hh2,hh4,hh5]
  ·linarith only[f19,f25]
 ·obtain f25|f25:=f25
  ·obtain hh2|hh2:=lt_or_ge t 1
   ·obtain hh3|hh3:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
    ·linarith only[f25,hh3]
    ·obtain hh4|hh4:=lt_or_ge ρ 1
     ·linarith only[f13,f19,f25,f6,hh2,hh4]
     ·linarith only[bad,f10,f13,f16,f18,f25,f5,f7,f9,hh4]
   ·obtain hh3|hh3:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
    ·linarith only[f25,hh3]
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain f17|f17|f17:=f17
      ·linarith only[bad,f10,f15,f17,f19,f5,f6,f9,hh2,hh3,hh4]
      ·linarith only[bad,f10,f13,f16,f17,f18,f4,f9,hh3]
      ·linarith only[bad,f10,f13,f17,f18,f19,f4,f9,hh3]
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain f22|f22|f22:=f22
       ·linarith only[f19,f22]
       ·linarith only[bad,f10,f13,f15,f16,f18,f22,f4,f9,hh5]
       ·first | linarith only[bad,f10,f15,f18,f19,f22,f4,f9,hh3,hh5] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
      ·linarith only[bad,f10,f16,f18,f4,f5,f6,f9,hh2,hh4,hh5]
  ·linarith only[bad,f10,f14,f15,f16,f18,f25,f5,f7,f9]
private theorem FvZ {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:True):
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((wci 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-279000*(if (1:ℤ) <= a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0 <= (wci 1 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 1 τ)-τ+1:=by unfold wci ucQ;split_ifs<;>omega
 have f18:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f19:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have f23:0 <= (8*a+20*ρ-8*τ)-a+0\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(-4):=by clear*-pol;omega
 have f25:0 <= -a/\0 <= -(if (1:ℤ) <= a then (1:ℤ) else 0)\/0 <= a-1/\0 <= (if (1:ℤ) <= a then (1:ℤ) else 0)-1/\0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f26:0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f98:0 <= (wci 1 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f102:0 <= 1-τ\/0 <= τ-3\/0 <= (wci 1 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((wci 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-279000*(if (1:ℤ) <= a then (1:ℤ) else 0)+0):=by clear*-bad64;omega
 exact _go 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (a/2)))) (_B 4 (_L (i)) (_B 5 (_L (m)) (_L (H))))) (_B 9 (_B 7 (_L (ρ)) (_B 8 (_L (τ)) (_L (((wci 1 τ)))))) (_B 10 (_L (y)) (_B 11 (_L (((if (1:ℤ) <= a then (1:ℤ) else 0)))) (_L (t)))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L (_p (_a (_s _v0 _v1) (_m 2 _v2)))) (_B 2 (_L (_p (_g (_a (_s _v0 _v1) (_m 2 _v2))))) (_L (_p _v0)))) (_B 5 (_B 4 (_L (_p (_s (_n 1) _v0))) (_L (_p (_s _v1 _v0)))) (_B 6 (_L (_p _v1)) (_L (_p _v3))))) (_B 11 (_B 9 (_B 8 (_L (_p _v4)) (_L (_p _v5))) (_B 10 (_L (_p (_s (_a (_m 8 _v1) (_m 20 _v6)) (_m 8 _v7)))) (_L (_p _v8)))) (_B 13 (_B 12 (_L (_p (_a (_s _v8 _v7) (_n 1)))) (_L (_p _v9))) (_B 14 (_L (_p (_s (_n 1) _v9))) (_L (_al (_bo (_p (_g _v7)) (_p (_g _v9))) (_bo (_p (_s _v7 (_n 1))) (_p (_s _v9 (_n 1)))))))))) (_B 22 (_B 18 (_B 16 (_L (_al (_p (_g _v7)) (_al (_p (_a (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v6)) (_m 8 _v7)) (_m 4 _v5)) (_m 4 _v1)) (_g (_n 4)))) (_al (_p (_a (_s (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v6)) (_m 8 _v7)) _v1) (_m 16 _v7)) (_m 3 _v5)) (_n 3))) (_p (_a (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v6)) (_m 8 _v7)) (_m 3 _v1)) (_m 32 _v7)) (_n 5))))))) (_B 17 (_L (_al (_p (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v6)) (_m 8 _v7)) _v1) (_n 0))) (_p (_a (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v6)) (_m 8 _v7)) (_m 4 _v1)) (_m 4 _v5)) (_g (_n 4)))))) (_L (_al (_bo (_p (_g _v1)) (_p (_g _v10))) (_bo (_p (_s _v1 (_n 1))) (_bo (_p (_s _v10 (_n 1))) (_p (_s (_n 1) _v10)))))))) (_B 20 (_B 19 (_L (_p (_s (_n 1) _v10))) (_L (_p (_s (_s (_s (_m 2 _v11) _v1) _v5) _v9)))) (_B 21 (_L (_p (_s (_a (_a _v1 _v5) _v9) (_m 2 _v11)))) (_L (_p _v7))))) (_B 26 (_B 24 (_B 23 (_L (_p (_s (_g (_n 1)) (_a (_s (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v1) (_m 20 _v6)) (_m 8 _v7))) (_m 1475712 _v5)) (_m 191351 _v9)) (_m 1477322 _v7)) (_m 2766709 _v8)) (_m 56791 _v3)) (_m 224671 _v4)) (_m 1003588 _v0)) (_m 279000 _v10)) (_n 0))))) (_L _0)) (_B 25 (_L _0) (_L _0))) (_B 28 (_B 27 (_L _0) (_L _0)) (_B 29 (_L _0) (_L _0)))))) (_J 17 (_J 14 (_V 11 0xddd70a183d41103840441d80e5c3d411039102eb770e605a2b2838e2a37750e281342403891684800e200db67c3870116) (_J 15 (_Z 14 15) (_J 15 (_E _v6 0 (_V 4 0x14190811080e0109) (_V 11 0x1897d5c12641bbae038622e3380e15ea0880384220ec00e5c5d6ee038d0151bba8122c4b5f54389b424000e206db3e03870816)) (_J 15 (_V 11 0xddd70a181342403850f50440e0c11076039704d0900e3cd9f8d838e02eb770e34a8ddd438a24f6300e200db67c3870116) (_V 11 0xddd70a1839c6c03850f50440e0c11076039704d0900e3e0e1cd838e02eb770e34a8ddd438a1684800e200db67c3870116))))) (_J 14 (_J 16 (_E _v11 0 (_V 5 0x21a0111010c01080113) (_E _v6 (-1) (_E _v11 1 (_V 7 0x101c141b080c0109080808150813) (_E _v2 1 (_V 13 0x2d09000e74b4240039cddd70a189753103831684800e00110760392196ff70e645a2b2838e2a37750e281342403891684800e500db67c3870116) (_V 12 0x26848039dddd70a1829fed038304d0900e0411076039204d0900e400baddc399168aca0e38a8ddd438a1684800e200db67c3870116))) (_V 11 0x604b400e6f775c2860f50440e0c1107603982684800e440baddc3993d0f4a0e38a8ddd438a1684800e200db67c3870116))) (_V 11 0xddd70a183d41103830441d80e484d090039104d0900e400baddc399168aca0e38a8ddd438a0342400e200db67c3870116)) (_J 16 (_J 15 (_Z 14 15) (_J 15 (_E _v5 1 (_E _v11 1 (_E _v0 0 (_V 11 0xf50440e73775c2860441d80e604d090039104d0900e3c0baddc38d168aca0e2c4eb2ac38a0342400e200db67c3870116) (_E _v6 0 (_V 7 0x141d0e1b01100719080e07080713) (_V 11 0x1897d5c12741bbae03867a82200e0c883b003929d65580e445d6ee038d0151bba8122c4b5f54389b424000e206db3e03870816))) (_V 12 0x9a120039b1000000e6b775c2860f50440e0c11076039204d0900e3c58b6dc38d168aca0e2c4eb2ac38a1342400e500db67c3870116)) (_V 10 0x5a120039addd70a183d41103830441d80e480baddc38d168aca0e2c4eb2ac38a04d0900e240db67c3870116)) (_J 15 (_V 11 0xddd70a183d41103830441d80e6013424039104d0900e3cd9f8d838e02eb770e34a8ddd438a24f6300e200db67c3870116) (_V 11 0xddd70a183d41103830441d80e6039c6c039104d0900e3e0e1cd838e02eb770e34a8ddd438a1684800e200db67c3870116)))) (_E _v5 1 (_E _v11 1 (_E _v0 0 (_V 11 0xf50440e73775c2860441d80e604d090039104d0900e400baddc38d168aca0e2c4eb2ac38a0342400e200db67c3870116) (_E _v6 0 (_V 11 0x604b400e7440000039addd70a183d41103830441d80e482684803900ff9b60e380baddc38d2a37750e280db67c3870116) (_V 11 0x1897d5c12741bbae03867a82200e0c883b003929d65580e445d6ee038d0151bba8122c4b5f54389b424000e206db3e03870816))) (_V 12 0x9a120039b1000000e6b775c2860f50440e0c11076039204d0900e4058b6dc38d168aca0e2c4eb2ac38a1342400e500db67c3870116)) (_V 10 0x5a120039addd70a183d41103830441d80e480baddc38d168aca0e2c4eb2ac38a04d0900e240db67c3870116))))) 23 ⟨⟨⟨⟨f3.1,⟨f3.2,f4.1⟩⟩,⟨⟨f4.2,f5⟩,⟨f7,f9⟩⟩⟩,⟨⟨⟨f10,f13⟩,⟨f14,f15⟩⟩,⟨⟨f16,f18.1⟩,⟨f18.2,f19⟩⟩⟩⟩,⟨⟨⟨f20,⟨f23,f25⟩⟩,⟨⟨f26,f111.1⟩,⟨f111.2,f112⟩⟩⟩,⟨⟨⟨bad,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Vx1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:True):
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((wci 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)-16:=by clear*-d;omega
 have f15:0 <= (wci 1 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 1 τ)-τ+1:=by unfold wci ucQ;split_ifs<;>omega
 have f17:0 <= 1-τ\/0 <= τ-3\/0 <= (wci 1 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f18:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f19:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= a-1/\0 <= -(a-1):=by clear*-sim;omega
 have f98:0 <= (wci 1 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f117:0 <= -τ\/0 <= τ-2\/0 <= -ρ\/0 <= ρ-2\/0 <= H-1:=by
  obtain ⟨θ,γ,u,B⟩:=s.node63 (by decide)
  have wr:=B.middle_wronskian_contact
  norm_num [ubQ.uhx] at wr
  have eq:=B.wronskian_order
  have odd:=B.middle_high_odd_contact (by decide)
  by_contra! q
  have sy:y=1:=hy.trans (if_pos (by omega))
  have hu:u<0:=by omega
  have ct:=(B.unique_minimum_contact (a+3+y+4*ρ-8*τ)
    (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  norm_num [ubQ.ufX] at ct
  omega
 have f102:0 <= 1-τ\/0 <= τ-3\/0 <= (wci 1 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((wci 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928):=by clear*-bad64;omega
 exact _go 120 (_B 5 (_B 2 (_B 1 (_L (a%2)) (_L (i))) (_B 3 (_L (m)) (_B 4 (_L (H)) (_L (a))))) (_B 7 (_B 6 (_L (ρ)) (_L (τ))) (_B 8 (_L (((wci 1 τ)))) (_B 9 (_L (y)) (_L (t)))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L (_p _v0)) (_L (_p (_s (_n 1) _v0)))) (_B 3 (_L (_p _v1)) (_B 4 (_L (_p _v2)) (_L (_p _v3))))) (_B 7 (_B 6 (_L (_p (_s (_s (_a (_m 8 _v4) (_m 20 _v5)) (_m 8 _v6)) (_n 16)))) (_L (_p _v7))) (_B 8 (_L (_p (_a (_s _v7 _v6) (_n 1)))) (_B 9 (_L (_al (_p (_s (_n 1) _v6)) (_al (_p (_s _v6 (_n 3))) (_p (_s _v7 _v6))))) (_L (_p _v8)))))) (_B 15 (_B 12 (_B 11 (_L (_p (_s (_n 1) _v8))) (_L (_al (_bo (_p (_g _v6)) (_p (_g _v8))) (_bo (_p (_s _v6 (_n 1))) (_p (_s _v8 (_n 1))))))) (_B 13 (_L (_p (_s _v4 (_n 1)))) (_B 14 (_L (_p (_g (_s _v4 (_n 1))))) (_L (_p (_s (_s (_s (_m 2 _v9) _v4) _v3) _v8)))))) (_B 17 (_B 16 (_L (_p (_s (_a (_a _v4 _v3) _v8) (_m 2 _v9)))) (_L (_al (_p (_g _v6)) (_al (_p (_s _v6 (_n 2))) (_al (_p (_g _v5)) (_al (_p (_s _v5 (_n 2))) (_p (_s _v3 (_n 1))))))))) (_B 18 (_L (_p (_s (_g (_n 1)) (_s (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v4) (_m 20 _v5)) (_m 8 _v6))) (_m 1475712 _v3)) (_m 191351 _v8)) (_m 1477322 _v6)) (_m 2766709 _v7)) (_m 56791 _v1)) (_m 224671 _v2)) (_m 1003588 _v0)) (_n 3936928))))) (_B 19 (_L _0) (_L _0)))))) (_J 11 (_V 9 0xddd70a083d411038102eb770e485a2b2838b2a37750e181342403851684800e100db67c3830111) (_J 16 (_Z 16 11) (_J 16 (_J 8 (_Z 16 8) (_J 8 (_V 9 0xddd70a083d411038102eb770e284eb2ac3882a37750e1c1342403851684800e100db67c3830111) (_V 9 0xddd70a083d411038102eb770e28a8ddd438804d0900e145a120038413acab0e400db67c3830111))) (_J 16 (_V 4 0x80d080b01051410) (_J 16 (_V 10 0x1bbae03827a82200e0675956038c175bb80e280546eea048712d7d50e16d0900038401897d5c12406db3e03830811) (_E _v9 1 (_V 5 0x213010c01120110010e) (_V 11 0x2d09000e4f775c2820f50440e045a120038d196ff70e285a2b2838713acab0e181342403851684800e3c0db67c3830111))))))) 18 ⟨⟨⟨⟨f4.1,f4.2⟩,⟨f9,⟨f10,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18.1⟩⟩⟩⟩,⟨⟨⟨f18.2,f19⟩,⟨f21.1,⟨f21.2,f111.1⟩⟩⟩,⟨⟨f111.2,f117⟩,⟨bad,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem FiQ {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:True):
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((wci 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= (τ)-2*(τ/2)/\0 <= 1-(τ)+2*(τ/2):=by omega
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0 <= (wci 1 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 1 τ)-τ+1:=by unfold wci ucQ;split_ifs<;>omega
 have f17:0 <= 1-τ\/0 <= τ-3\/0 <= (wci 1 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f18:0 <= y/\0 <= 1-y:=by clear*-yl yh;omega
 have f19:0 <= -τ\/0 <= -y:=by clear*-yu;omega
 have f20:0 <= τ-1\/0 <= -(a%2)\/0 <= (8*a+20*ρ-8*τ)-1:=by have hn70:=s.ht;clear*-do0 hn70;omega
 have f21:0 <= (8*a+20*ρ-8*τ)-a+3*y\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H:=by clear*-pol;omega
 have f23:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-1\/0 <= -(a%2)\/0 <= -ρ-2/\0 <= 3*a-8*τ:=by clear*-pos d;omega
 have f29:0 <= (8*a+20*ρ-8*τ)-1\/0 <= τ-1\/0 <= -a:=by have hn70:=s.ht;clear*-d e0 hn70;omega
 have f30:0 <= (8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0 <= (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0 <= (8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-ext0;omega
 have f98:0 <= (wci 1 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f102:0 <= 1-τ\/0 <= τ-3\/0 <= (wci 1 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-191351*(y)-1477322*(τ)+2766709*((wci 1 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0):=by clear*-bad64;omega
 obtain hh0|hh0:=lt_or_ge y 1
 ·obtain hh1|hh1:=lt_or_ge (a+y+ρ-2*τ) 0
  ·obtain hh2|hh2:=lt_or_ge τ 1
   ·linarith only[bad,f10,f13,f14,f15,f18,f5,f9,hh1,hh2]
   ·obtain hh3|hh3:=lt_or_ge ρ 1
    ·obtain f21|f21:=f21
     ·obtain f17|f17|f17:=f17
      ·linarith only[f17,f18,f21,hh1,hh3]
      ·linarith only[bad,f10,f13,f14,f16,f17,f4,f9,hh0]
      ·linarith only[bad,f10,f13,f14,f17,f4,f9,hh0,hh2]
     ·obtain f23|f23|f23|f23:=f23
      ·linarith only[f23,hh2]
      ·obtain f17|f17|f17:=f17
       ·linarith only[f17,f18,f23,hh1,hh3]
       ·linarith only[bad,f10,f13,f16,f17,f23,f4,f9,hh0]
       ·linarith only[bad,f10,f13,f17,f23,f4,f9,hh0,hh2]
      ·first | linarith only[bad,f10,f14,f15,f21,f23,f9,hh0,hh2,hh3] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
      ·linarith only[bad,f10,f13,f14,f16,f18,f23,f4,f9,hh1]
    ·linarith only[bad,f10,f13,f14,f16,f5,f7,f9,hh0,hh3]
  ·obtain f21|f21:=f21
   ·obtain f20|f20|f20:=f20
    ·obtain f30|f30|f30:=f30
     ·linarith only[bad,f10,f13,f15,f20,f30,f4,f9,hh0,hh1]
     ·linarith only[bad,f10,f13,f15,f20,f30,f4,f9,hh0,hh1]
     ·linarith only[bad,f10,f13,f15,f20,f30,f4,f9,hh0,hh1]
    ·obtain f29|f29|f29:=f29
     ·obtain f30|f30|f30:=f30
      ·linarith only[bad,f10,f13,f15,f20,f29,f30,f9,hh0,hh1]
      ·linarith only[bad,f10,f13,f15,f20,f29,f30,f9,hh0,hh1]
      ·linarith only[bad,f10,f13,f15,f20,f29,f30,f9,hh0,hh1]
     ·obtain f30|f30|f30:=f30
      ·linarith only[bad,f10,f13,f15,f20,f29,f30,f9,hh0,hh1]
      ·linarith only[bad,f10,f13,f15,f20,f29,f30,f9,hh0,hh1]
      ·linarith only[bad,f10,f13,f15,f20,f29,f30,f9,hh0,hh1]
     ·linarith only[bad,f10,f13,f14,f15,f20,f29,f9,hh0,hh1]
    ·obtain hh4|hh4:=lt_or_ge a 1
     ·linarith only[bad,f10,f13,f15,f20,f5,f9,hh0,hh1,hh4]
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·linarith only[f13,f18,f6,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge τ 1
       ·obtain f30|f30|f30:=f30
        ·linarith only[bad,f10,f15,f21,f30,f4,f6,f9,hh0,hh5,hh6]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·linarith only[bad,f10,f15,f20,f3,f4,f6,f9,hh0,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (ρ/2) 0
          ·obtain hh10|hh10:=lt_or_ge t 2
           ·linarith only[f112,f12,f13,f18,f20,f6,hh10,hh9]
           ·linarith only[bad,f10,f13,f15,f21,f4,f6,f9,hh0,hh10,hh6]
          ·linarith only[bad,f10,f12,f13,f15,f3,f4,f9,hh0,hh6,hh8,hh9]
        ·linarith only[bad,f10,f112,f13,f15,f30,f4,f6,f9,hh0,hh5]
       ·obtain f30|f30|f30:=f30
        ·linarith only[bad,f10,f13,f15,f30,f4,f9,hh0,hh1,hh6]
        ·linarith only[bad,f10,f13,f15,f30,f4,f9,hh0,hh1,hh6]
        ·linarith only[bad,f10,f13,f15,f30,f4,f9,hh0,hh1,hh6]
   ·obtain f20|f20|f20:=f20
    ·linarith only[bad,f10,f13,f15,f20,f21,f4,f9,hh0,hh1]
    ·linarith only[bad,f10,f13,f14,f15,f20,f21,f9,hh0,hh1]
    ·obtain hh4|hh4:=lt_or_ge a 1
     ·linarith only[bad,f10,f13,f15,f20,f5,f9,hh0,hh1,hh4]
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·linarith only[f13,f18,f6,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge τ 1
       ·linarith only[bad,f10,f15,f20,f21,f4,f6,f9,hh0,hh5,hh6]
       ·linarith only[bad,f10,f13,f15,f21,f4,f9,hh0,hh1,hh6]
 ·obtain hh1|hh1:=lt_or_ge t 1
  ·linarith only[f13,f6,f7,hh0,hh1]
  ·obtain f19|f19:=f19
   ·obtain f20|f20|f20:=f20
    ·linarith only[f19,f20]
    ·obtain f29|f29|f29:=f29
     ·linarith only[bad,f10,f13,f15,f18,f19,f20,f29,f9]
     ·linarith only[f19,f29]
     ·linarith only[bad,f10,f14,f15,f18,f19,f20,f29,f6,f9,hh1]
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 2
     ·linarith only[bad,f10,f15,f19,f20,f5,f6,f9,hh0,hh1,hh4]
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       ·obtain hh7|hh7:=lt_or_ge a 3
        ·linarith only[f112,f20,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·linarith only[f20,hh8]
         ·linarith only[bad,f10,f13,f15,f18,f19,f4,f9,hh8]
       ·linarith only[f12,hh5,hh6]
      ·linarith only[bad,f10,f15,f18,f19,f4,f6,f7,f9,hh1,hh5]
   ·linarith only[f19,hh0]
theorem Vnz {j:ℕ} (lev:True):
 zj9 ⟨315536,1475712,0,-191351,-1477322,2766709,0⟩ wpv 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=VdT s div info lev
  norm_num [wpv,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=VgS s div info lev
  norm_num [wpv,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=FvZ s div info lev
  by_cases ap:(1:ℤ) <= a<;>norm_num [wpv,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢<;>linarith only[v]
 ·have v:=Vx1 s div info lev
  norm_num [wpv,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=FiQ s div info lev
  norm_num [wpv,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
def wgS:Rate:=⟨6226243,3014490,3936928,1003588,56791,283376,224671⟩
private theorem VsG {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:2 <= j):
 0  <=  217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((wci 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6226243:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by omega
 have f13:0 <= H+1:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)+12:=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f17:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+16\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+20:=by clear*-hp;omega
 have f22:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+13:=by clear*-pol;omega
 have f23:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-a\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear*-pol;omega
 have f27:0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f28:0 <= ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0 <= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have f29:0 <= (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0 <= 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f32:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f33:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f34:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f36:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)+t\/0 <= 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f37:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= ((a+y+ρ-2*τ+t)/2)\/0 <= 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97:0 <= 1-τ\/0 <= τ-3\/0 <= 1-t\/0 <= t-3\/0 <= 3-a-y\/0 <= a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <= -y-1\/0 <= y-2:=by have q0:=info.zfI lev;clear*-q0;by_contra! bad;apply q0<;>omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f114:0 <= t-2*(t/2)/\0 <= 2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((wci 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+6226243):=by clear*-bad64;omega
 exact _go 120 (_B 8 (_B 4 (_B 2 (_B 1 (_L (a%2)) (_L (a))) (_B 3 (_L (t)) (_L (H)))) (_B 6 (_B 5 (_L (y)) (_L (i))) (_B 7 (_L (m)) (_L (τ))))) (_B 12 (_B 10 (_B 9 (_L (τ/2)) (_L (ρ))) (_B 11 (_L (ρ/2)) (_L (((wci 2 τ)))))) (_B 14 (_B 13 (_L ((a+y+ρ-2*τ+t)/2)) (_L ((a+y+ρ-2*τ+t)/4))) (_B 15 (_L ((a+y+ρ-2*τ)/2)) (_L (t/2)))))) (_B 21 (_B 10 (_B 5 (_B 2 (_B 1 (_L (_p _v0)) (_L (_p (_s (_n 1) _v0)))) (_B 3 (_L (_p (_s _v1 _v0))) (_B 4 (_L (_p (_s (_s (_s (_m 2 _v2) _v1) _v3) _v4))) (_L (_p (_g (_s (_s (_s (_m 2 _v2) _v1) _v3) _v4))))))) (_B 7 (_B 6 (_L (_p _v1)) (_L (_p _v5))) (_B 8 (_L (_p _v6)) (_B 9 (_L (_p (_s _v7 (_m 2 _v8)))) (_L (_p (_g (_s _v7 (_m 2 _v8))))))))) (_B 15 (_B 12 (_B 11 (_L (_p (_s _v9 (_m 2 _v10)))) (_L (_p (_a (_s (_n 1) _v9) (_m 2 _v10))))) (_B 13 (_L (_p (_a _v3 (_n 1)))) (_B 14 (_L (_p (_a (_s (_a (_m 8 _v1) (_m 20 _v9)) (_m 8 _v7)) (_n 12)))) (_L (_p _v11))))) (_B 18 (_B 16 (_L (_p (_a (_s _v11 _v7) (_n 2)))) (_B 17 (_L (_al (_p (_s (_n 3) _v7)) (_al (_p (_s _v7 (_n 5))) (_p (_s _v11 _v7))))) (_L (_p _v4)))) (_B 19 (_L (_p (_s (_n 1) _v4))) (_B 20 (_L (_al (_bo (_p (_g _v7)) (_p (_g _v4))) (_bo (_p (_s _v7 (_n 1))) (_p (_s _v4 (_n 1)))))) (_L (_al (_p (_g _v7)) (_al (_p (_a (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v9)) (_m 8 _v7)) (_m 4 _v3)) (_m 4 _v1)) (_n 16))) (_al (_p (_a (_s (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v9)) (_m 8 _v7)) _v1) (_m 16 _v7)) (_m 3 _v3)) (_n 13))) (_p (_a (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v9)) (_m 8 _v7)) (_m 3 _v1)) (_m 32 _v7)) (_n 20)))))))))))) (_B 31 (_B 26 (_B 23 (_B 22 (_L (_al (_p (_g _v7)) (_al (_p (_s (_s (_a (_m 8 _v1) (_m 20 _v9)) (_m 8 _v7)) _v1)) (_p (_a (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v9)) (_m 8 _v7)) (_m 4 _v1)) (_m 4 _v3)) (_n 16)))))) (_L (_p (_s (_a (_s (_a (_a _v1 _v4) _v9) (_m 2 _v7)) _v2) (_m 2 _v12))))) (_B 24 (_L (_p (_a (_s (_n 1) (_a (_s (_a (_a _v1 _v4) _v9) (_m 2 _v7)) _v2)) (_m 2 _v12)))) (_B 25 (_L (_p (_s _v12 (_m 2 _v13)))) (_L (_p (_a (_s (_n 1) _v12) (_m 2 _v13))))))) (_B 28 (_B 27 (_L (_al (_p (_g _v7)) (_al (_p (_s (_g _v2) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v1) _v9) (_m 6 _v7))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v1) (_m 3 _v4)) (_m 4 _v9)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v2 (_m 4 _v7)) _v4)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v2 (_m 4 _v7)) _v4) (_s (_a (_a _v1 _v4) _v9) (_m 2 _v7)))) (_n 1))) (_al (_p (_a (_s (_a (_a _v1 _v4) _v9) (_m 2 _v7)) _v2)) (_p (_s (_s (_m 2 _v12) (_s (_a (_a _v1 _v4) _v9) (_m 2 _v7))) _v2)))))))))) (_L (_p (_s (_s (_a (_a _v1 _v4) _v9) (_m 2 _v7)) (_m 2 _v14))))) (_B 29 (_L (_p (_s (_m 2 _v14) (_s (_a (_a _v1 _v4) _v9) (_m 2 _v7))))) (_B 30 (_L (_p (_s _v2 (_m 2 _v15)))) (_L (_p (_s (_m 2 _v15) _v2))))))) (_B 36 (_B 33 (_B 32 (_L (_p (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 _v1) (_m 20 _v9)) (_m 8 _v7))) (_m 2257344 _v3)) (_m 255312 _v4)) (_m 2257169 _v7)) (_m 2906816 _v11)) (_m 56791 _v5)) (_m 224671 _v6)) (_m 1003588 _v0)) (_n 6226243))))) (_L _0)) (_B 34 (_L _0) (_B 35 (_L _0) (_L _0)))) (_B 39 (_B 37 (_L _0) (_B 38 (_L _0) (_L _0))) (_B 40 (_L _0) (_B 41 (_L _0) (_L _0))))))) (_J 19 (_V 9 0xddd70a183d411038103e5500e8089c4443932c5ac00e380d4ba038d2271c00e300db67c387011f) (_E _v8 0 (_V 3 0x22101130109) (_E _v14 (-2) (_E _v9 0 (_J 16 (_V 6 0xc23102208200810010d081c) (_J 16 (_J 21 (_Z 19 21) (_J 21 (_V 10 0x109e8803a30610e10e19acc7703811a97400e546d14c03925ffb090e4004d9ed0048ff11c400e305ffd64387071f) (_V 10 0x109e8803a3ddd70a183d411038106a5d00e540f95403922480ef0e40b16b0038f07da800e300db67c387011f))) (_V 10 0x4f4d783a1ddd70a183d411038103e5500e48b16b003900352e80e3489c70038c09e9af0e200db67c387011f))) (_E _v8 1 (_V 11 0x7a10a20e9109e8803a3ddd70a182d1bf03850f50440e080f95403922c5ac00e3889c70038c3d08510e240db67c387011f) (_J 16 (_V 3 0x22401100108) (_J 16 (_E _v8 2 (_V 3 0x22501100109) (_E _v10 0 (_J 21 (_Z 19 21) (_J 21 (_V 12 0x213d1003a6bff6120e941843843866b31dc0e046a5d003951b45300e4804d9ed0048ff11c400e3109e88038b5ffb090e205ffd64387071f) (_V 12 0x213d1003a64901de0e97775c2860f50440e041a974039503e5500e48b16b0038f07da800e3109e88038b2480ef0e200db67c387011f))) (_E _v14 (-5) (_E _v7 6 (_V 11 0x10ad910ea213d1003a6ddd70a182d1bf03850f50440e080f95403922c5ac00e3c89c70038c427a200e280db67c387011f) (_E _v8 3 (_V 3 0x12802290109) (_J 21 (_Z 19 21) (_J 21 (_V 11 0x13d35e0ea7775c2860352e80e082ff5703810352e80e540f95403922c5ac00e3c89c70038c09e9af0e200db67c387011f) (_V 11 0x13d35e0ea7775c2860d4ba00e080812903810352e80e540f95403922c5ac00e3c54988038c09e9af0e200db67c387011f))))) (_V 12 0x856c883a7e88d5e0e9806eeb838605e0670e147a82203821878310e4962d60038f44e3800e31d11abc38a10ad910e6c1b6cf8387021f)))) (_V 10 0x31906b03a306eeb80e193d35e03822b34a80e047caa003920162d600124042b64438d01138e0012306db3e0387081f))))) (_E _v13 (-1) (_J 26 (_Z 19 26) (_J 26 (_V 5 0x1050103021a0120010c) (_J 26 (_V 6 0x2221021011a0112011b0808) (_J 26 (_V 6 0x8221021011a0112041b0808) (_J 26 (_V 13 0x84f4400e88100c28784a1ddd70a18dccc903830f50440e09b9992039a7d92940e48b16b0038e59a4e40e3109e88039b0201850f12200db67c387011f) (_J 26 (_V 13 0x161c0d01288100c28784a1ddd70a18dccc903830f50440e09b9992039a7d92940e48b16b0038e59a4e40e32c381a039b0201850f12200db67c387011f) (_J 26 (_V 4 0x423011a02190117) (_V 15 0x1b99920128c058703404a28fd7de0e87775c2863733240e0c3d41103826e66480e6b7332403990f2c4c0e48b16b0038e59a4e40e32c381a039b47ebef0e200db67c387011f)))))))) (_E _v9 (-1) (_J 21 (_Z 19 21) (_J 21 (_J 20 (_Z 19 20) (_J 20 (_V 10 0x109e8803a4ddd70a183d411038106a5d00e500f954039207d9d10e3c9203bc38e07da800e300db67c387011f) (_J 20 (_V 11 0x427a200e9006979e484a10610e10e19acc7703811a97400e506d14c039201367b4012380503880048cd2f3c90e205ffd64387071f) (_V 11 0xc76e600e9017b3c3584a10455330e193245503811a97400e504dea40392ddc5c00e3ab0e30038c02f6786b122044906c387051f)))) (_V 10 0x109e8803a4ddd70a183d411038106a5d00e540f954039207d9d10e3c9203bc38e07da800e300db67c387011f))) (_E _v1 1 (_V 14 0x1247fc03a50109e880128e3f5f783a1ddd70a1884f4403840f50440e0613d100398427a200e599e72003922c5ac00e3804d2c038c47ebef0e200db67c387011f) (_E _v15 0 (_V 6 0x426012501030120010c021e) (_V 14 0x1c2a2683a67446af0e910ad9103a301bbae0e189203bc3841ea0880e04856c8839810ad910e58f3e48039258b5800e3c818a4438c38544d0e741b6cf8387021f)))))))) 32 ⟨⟨⟨⟨⟨f4.1,f4.2⟩,⟨f5,⟨f6.1,f6.2⟩⟩⟩,⟨⟨f7,f9⟩,⟨f10,⟨f11.1,f11.2⟩⟩⟩⟩,⟨⟨⟨f12.1,f12.2⟩,⟨f13,⟨f14,f15⟩⟩⟩,⟨⟨f16,⟨f17,f19.1⟩⟩,⟨f19.2,⟨f20,f21⟩⟩⟩⟩⟩,⟨⟨⟨⟨f23,f27.1⟩,⟨f27.2,⟨f29.1,f29.2⟩⟩⟩,⟨⟨f36,f113.1⟩,⟨f113.2,⟨f114.1,f114.2⟩⟩⟩⟩,⟨⟨⟨bad,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Vjy {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:2 <= j):
 0  <=  217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((wci 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3014490:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have te:=info.floor.secondEven lev
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f13:0 <= H+1:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f17:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f18:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+12\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-hp;omega
 have f22:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+11:=by clear*-pol;omega
 have f26:0 <= (8*a+20*ρ-8*τ)+7\/0 <= H-a-1/\0 <= τ-1:=by clear*-d pos;omega
 have f31:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have f32:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-te;omega
 have f33:0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f34:0 <= ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0 <= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have f35:0 <= (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0 <= 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f38:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f39:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f40:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f42:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)+t\/0 <= 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f43:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= ((a+y+ρ-2*τ+t)/2)\/0 <= 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97:0 <= 1-τ\/0 <= τ-3\/0 <= 1-t\/0 <= t-3\/0 <= 3-a-y\/0 <= a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <= -y-1\/0 <= y-2:=by have q0:=info.zfI lev;clear*-q0;by_contra! bad;apply q0<;>omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f114:0 <= t-2*(t/2)/\0 <= 2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((wci 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+3014490):=by clear*-bad64;omega
 exact _go 120 (_B 8 (_B 4 (_B 2 (_B 1 (_L (a%2)) (_L (a))) (_B 3 (_L (a/2)) (_L (t)))) (_B 6 (_B 5 (_L (H)) (_L (y))) (_B 7 (_L (τ)) (_L (i))))) (_B 12 (_B 10 (_B 9 (_L (m)) (_L (τ/2))) (_B 11 (_L (ρ)) (_L (((wci 2 τ)))))) (_B 14 (_B 13 (_L ((a+y+ρ-2*τ)/2)) (_L (t/2))) (_B 15 (_L ((a+y+ρ-2*τ+t)/2)) (_L ((a+y+ρ-2*τ+t)/4)))))) (_B 27 (_B 13 (_B 6 (_B 3 (_B 1 (_L (_p (_a (_s _v0 _v1) (_m 2 _v2)))) (_B 2 (_L (_p (_g (_a (_s _v0 _v1) (_m 2 _v2))))) (_L (_p _v0)))) (_B 4 (_L (_p (_s (_n 1) _v0))) (_B 5 (_L (_p (_s _v1 _v0))) (_L (_p (_s (_s (_s (_m 2 _v3) _v1) _v4) _v5)))))) (_B 9 (_B 7 (_L (_p (_g (_s (_s (_s (_m 2 _v3) _v1) _v4) _v5)))) (_B 8 (_L (_p _v1)) (_L (_p _v6)))) (_B 11 (_B 10 (_L (_p _v7)) (_L (_p _v8))) (_B 12 (_L (_p (_s _v6 (_m 2 _v9)))) (_L (_p (_g (_s _v6 (_m 2 _v9))))))))) (_B 20 (_B 16 (_B 14 (_L (_p (_a _v4 (_n 1)))) (_B 15 (_L (_p (_a (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_n 8)))) (_L (_p _v11)))) (_B 18 (_B 17 (_L (_p (_a (_s _v11 _v6) (_n 2)))) (_L (_al (_p (_s (_n 3) _v6)) (_al (_p (_s _v6 (_n 5))) (_p (_s _v11 _v6)))))) (_B 19 (_L (_al (_p (_s (_n 7) _v6)) (_al (_p (_s _v6 (_n 9))) (_p (_s _v11 _v6))))) (_L (_p _v5))))) (_B 23 (_B 21 (_L (_p (_s (_n 1) _v5))) (_B 22 (_L (_al (_bo (_p (_g _v6)) (_p (_g _v5))) (_bo (_p (_s _v6 (_n 1))) (_p (_s _v5 (_n 1)))))) (_L (_al (_p (_g _v6)) (_al (_p (_a (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_m 4 _v4)) (_m 4 _v1)) (_n 12))) (_al (_p (_a (_s (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) _v1) (_m 16 _v6)) (_m 3 _v4)) (_n 11))) (_p (_a (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_m 3 _v1)) (_m 32 _v6)) (_n 15))))))))) (_B 25 (_B 24 (_L (_al (_p (_s _v6 (_n 1))) (_p (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) _v1) (_n 11))))) (_L (_al (_p (_a (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_n 7))) (_bo (_p (_s (_s _v4 _v1) (_n 1))) (_p (_s _v6 (_n 1))))))) (_B 26 (_L (_p (_s (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) (_m 2 _v12)))) (_L (_p (_g (_s (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) (_m 2 _v12)))))))))) (_B 41 (_B 34 (_B 30 (_B 28 (_L (_p (_s _v3 (_m 2 _v13)))) (_B 29 (_L (_p (_g (_s _v3 (_m 2 _v13))))) (_L (_p (_s (_a (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) _v3) (_m 2 _v14)))))) (_B 32 (_B 31 (_L (_p (_a (_s (_n 1) (_a (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) _v3)) (_m 2 _v14)))) (_L (_p (_s _v14 (_m 2 _v15))))) (_B 33 (_L (_p (_a (_s (_n 1) _v14) (_m 2 _v15)))) (_L (_al (_p (_g _v6)) (_al (_p (_s (_g _v3) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v1) _v10) (_m 6 _v6))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v1) (_m 3 _v5)) (_m 4 _v10)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v3 (_m 4 _v6)) _v5)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v3 (_m 4 _v6)) _v5) (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)))) (_n 1))) (_al (_p (_a (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) _v3)) (_p (_s (_s (_m 2 _v14) (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6))) _v3))))))))))))) (_B 37 (_B 35 (_L (_al (_p (_g _v6)) (_al (_p (_s (_g _v3) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v1) _v10) (_m 6 _v6))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v1) (_m 3 _v5)) (_m 4 _v10)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v3 (_m 4 _v6)) _v5)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v3 (_m 4 _v6)) _v5) (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)))) (_n 1))) (_al (_p _v14) (_p (_s (_m 2 _v15) _v14)))))))))) (_B 36 (_L (_al (_p (_s (_n 1) _v6)) (_al (_p (_s _v6 (_n 3))) (_al (_p (_s (_n 1) _v3)) (_al (_p (_s _v3 (_n 3))) (_al (_p (_s (_s (_n 3) _v1) _v5)) (_al (_p (_s (_a _v1 _v5) (_n 5))) (_al (_p (_s _v10 (_n 1))) (_al (_p (_s (_g _v10) (_n 1))) (_al (_p (_s (_g _v5) (_n 1))) (_p (_s _v5 (_n 2))))))))))))) (_L (_p (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6))) (_m 2257344 _v4)) (_m 255312 _v5)) (_m 2257169 _v6)) (_m 2906816 _v11)) (_m 56791 _v7)) (_m 224671 _v8)) (_m 1003588 _v0)) (_n 3014490))))))) (_B 39 (_B 38 (_L _0) (_L _0)) (_B 40 (_L _0) (_L _0))))) (_B 48 (_B 44 (_B 42 (_L _0) (_B 43 (_L _0) (_L _0))) (_B 46 (_B 45 (_L _0) (_L _0)) (_B 47 (_L _0) (_L _0)))) (_B 51 (_B 49 (_L _0) (_B 50 (_L _0) (_L _0))) (_B 53 (_B 52 (_L _0) (_L _0)) (_B 54 (_L _0) (_L _0))))))) (_E _v3 (-1) (_V 5 0x225010701050113010d) (_J 21 (_J 24 (_E _v10 (-1) (_E _v1 1 (_V 4 0x828142708080118) (_E _v3 0 (_V 5 0x229012801050113010d) (_E _v13 0 (_V 3 0x22a0129011c) (_J 23 (_Z 21 23) (_E _v14 1 (_V 13 0x72d0800eaff25e003aaddd70a2489c7003860f50440e0ce5a10039e7e4bc00e6c18c6e03987e4b110e544c44c03932c5ac00e3c0db67c38a0124) (_E _v15 0 (_V 3 0x22c012b0120) (_E _v2 1 (_V 13 0x89c7000ea9138e003adddd70a2489c70038631c2040e0d138e0039b2271c00e000d4ba03982657100e9889c4443952c5ac00e3c0db67c38a0124) (_E _v1 4 (_V 13 0x89c7000ea8c708103ae1ea0880eb7775c2892271c00e19138e0039b0f50440e040d4ba03982657100e9889c4443952c5ac00e3c0db67c38a0124) (_E _v12 1 (_V 6 0x282f0c2e141a011820151413) (_E _v10 (-3) (_E _v2 3 (_E _v13 1 (_V 8 0x4320130022f02080105021c0119010d) (_V 14 0x2271c003b294a9400ec613d1003afddd70a251fafbc3882271c00e1966939038344e3800e6d09e8803994a54a00e01a344c03a62c5ac00e3c0db67c38a0124)) (_E _v3 3 (_V 7 0x23202310105010201010113010d) (_E _v15 1 (_V 14 0xf8ca1404b301c7749412c96f86603b10299850e259d550038601f194281283e3285039e2df0cc0e0459a4e439801f5635312561713903938510400e3c29237438a0324) (_E (_s (_a (_m 2 _v1) (_m 5 _v10)) (_m 2 _v6)) (-1) (_V 12 0x2e6f1c03b444e3800ec87a82203b1ddd70a2489c7003860f50440e04c708103972657100e9889c4443952c5ac00e3c0db67c38a0124) (_E _v13 2 (_E _v10 (-4) (_V 8 0x1436203508080805101c01180813080d) (_V 11 0x427a200ed8d4ba003b1ddd70a242d1bf03821a97400e040f95403a63d08510e54b16b0038f2271c00e340db67c38a0124)) (_V 12 0x352e803b5ddd70a240d4ba03860f50440e0c1a974039b0352e80e5c1ce0e03a62271110e54b16b0038f1f1ed80e340db67c38a0124)))))) (_V 11 0x27e2e00ec0d4ba003afddd70a243d41103831a97400e6479f2403a607d9d10e54b16b0038f2271c00e340db67c38a0124))))))))))) (_V 10 0x109e8803a7ddd70a242d1bf03870f50440e100f95403a63d08510e54b16b0038f2271c00e340db67c38a0124)) (_Z 21 39)) (_J 24 (_E _v9 0 (_V 3 0x2270115010c) (_E _v10 0 (_J 22 (_Z 21 22) (_J 22 (_E _v13 0 (_V 9 0x2029142810270805101c01180826080d080b) (_E (_s (_a (_m 2 _v1) (_m 5 _v10)) (_m 2 _v6)) (-2) (_V 2 0x42a0118) (_E _v1 1 (_V 5 0x82b142810270118080b) (_E _v2 0 (_V 4 0x22c012b01030100) (_E (_s (_a (_m 2 _v1) (_m 5 _v10)) (_m 2 _v6)) (-1) (_E _v12 (-1) (_E _v6 2 (_V 6 0xc2b202f282e141a01181426) (_E _v9 1 (_V 3 0x230012f010c) (_V 12 0x18790803a84901de0ec03ed4003aeddd70a243d411038307da800e682271c039603f5300e98b16b003902480ef0e2c0db67c38a0124))) (_V 12 0x1cb47783a772d0800eb88285803adddd70a243d41103833968400e642271c03963d4d900e50b16b0038f3968ef0e2c0db67c38a0124)) (_J 35 (_V 3 0x2270123010b) (_J 35 (_E _v9 1 (_V 3 0x22e0123010c) (_J 17 (_V 3 0x22e0111010b) (_J 17 (_V 10 0x109e8803a8ddd70a243d411038306a5d00e580f95403942480ef0e44b16b0039007da800e340db67c38a0124) (_V 10 0x4f4d783aeddd70a243d41103830352e80e600f95403942c5ac00e4489c70038d09e9af0e2c0db67c38a0124)))) (_J 35 (_V 3 0x2290123011b) (_J 35 (_E _v13 1 (_V 3 0x22e0123011c) (_V 12 0xd4ba003aeddd70a24352e803860f50440e0c6a5d0039b0352e80e5844c3c03942271110e4027a6bc38f07da800e340db67c38a0124)) (_J 35 (_V 13 0x1ea0880eb2271c003a90d4ba00eb4c708103a3ddd70a2489c70038644e3800e6c3d41103810b6af40e9889c44439009e9af0e3c0db67c38a0124) (_J 35 (_E _v2 1 (_V 5 0x22e0123010301000114) (_E _v12 0 (_E (_s (_a _v3 (_m 4 _v6)) _v5) 10 (_V 9 0x830282f282e04051402141a140101161026) (_E _v4 0 (_E _v3 2 (_E _v6 2 (_V 9 0x20330431282f202e1002141a100101161426) (_E _v9 1 (_V 3 0x2340133010c) (_V 7 0x142810340832040501160426080b))) (_E _v10 (-1) (_V 6 0x10330431082f041a01160426) (_J 17 (_V 11 0x427a200eccd4ba003b2ddd70a246a5d003860f50440e0c79f24039410ad910e44b16b0039007da800e340db67c38a0124) (_J 17 (_V 10 0x109e8803a8ddd70a243d411038306a5d00e580f95403942480ef0e44b16b0039007da800e340db67c38a0124) (_V 11 0xc641ac0ece7a6bc03ae06eeb80e24acd2a03834f4d780e0442b6443981f2a800e50058b580049101138e0012346db3e038a0824))))) (_V 11 0x1526200ec46a5d003aeddd70a240812903830d4ba00e040d4ba039603e5500e5089c44439009e9af0e3c0db67c38a0124))) (_E _v3 2 (_V 13 0x8fd7de0e9d3f17003b084f4400ebf775c28927e2e00e143d4110383427a200e6479f2403942c5ac00e3d29528038d47ebef0e2c0db67c38a0124) (_E _v13 1 (_V 3 0x2310130011c) (_V 12 0xd4ba003b1ddd70a24352e803860f50440e0c6a5d0039b0352e80e5844c3c03942271110e4027a6bc38f07da800e340db67c38a0124))))) (_J 35 (_Z 35 40) (_J 35 (_E _v3 3 (_V 7 0x1027082e1423040501160426080b) (_V 11 0x1a97400ebb775c2890d4ba00e183d41103830352e80e5844c3c03942271110e4027a6bc38f07da800e340db67c38a0124)) (_J 35 (_Z 19 35) (_Z 20 35))))))))))))))) (_J 22 (_E _v3 2 (_V 8 0xe29142830270705011607260a0d180b) (_V 12 0x1a97403a9257ade0e9f775c2890352e80e183d41103830352e80e581ce0e03942c5ac00e3ca45e4038d12bd6f0e2c0db67c38a0124)) (_V 11 0xc76e600ea017b3c3584a70455330e253245503831a97400e584dea40394ddc5c00e3eb0e30038d02f6786b122c44906c38a0524)))) (_E _v15 (-1) (_J 34 (_Z 21 34) (_J 34 (_Z 34 37) (_J 34 (_V 5 0x1280c2701070122060b) (_J 34 (_V 4 0x428040701220326) (_J 34 (_V 5 0x827012501220114040b) (_J 34 (_V 6 0x1280427012501070122020b) (_J 34 (_V 3 0x22901220120) (_J 33 (_Z 21 33) (_J 33 (_Z 33 37) (_J 33 (_V 4 0x128010701210615) (_J 33 (_V 4 0x428040701210326) (_J 33 (_V 8 0x42901280225010702220121011e0215) (_J 33 (_V 5 0x1280125010701210215) (_J 33 (_V 4 0x42902220121011e) (_E _v9 1 (_V 9 0x42a0429012801250107022201210126020c) (_J 17 (_V 3 0x22a0111010b) (_J 17 (_E _v9 2 (_V 3 0x22b0111010c) (_E _v12 (-5) (_E _v15 (-3) (_J 18 (_V 8 0x502d14250c0728221421011814262012) (_J 18 (_E _v9 4 (_V 3 0x22e0112010c) (_E _v10 3 (_J 22 (_Z 21 22) (_J 22 (_V 11 0x427a200ebd2407783aeddd70a243d411038306a5d00e580f95403942c5ac00e401f6a0038d2480ef0e2c0db67c38a0124) (_J 22 (_V 11 0x427a200ebc104b78484ae0610e10e25acc7703831a97400e586d14c039401367b4012400503880048d02096f09122c5ffd6438a0724) (_V 11 0xc76e600ebc1ea1f1584ae0455330e253245503831a97400e584dea40394ddc5c00e42b0e30038d03d43e2b122c44906c38a0524)))) (_J 22 (_Z 21 22) (_J 22 (_V 10 0x31906b03af06eeb80e25ea088038405e0670e602b34a83961f2a800e50058b5800490e859580e346db3e038a0824) (_J 22 (_V 10 0x4faa5ab04af75da380e24208a908048499e8a90e60acd2a03960211d28012505e40d80049012ce0bf812340748f1e048a8824) (_V 10 0x17343f704af22a9980e2409922a8048434875d0e6018b0603969bd4800e501bb8b8004900561c600123624836038a2824)))))) (_V 10 0x4f4d783abddd70a243d41103830352e80e600f95403942c5ac00e4889c70038d09e9af0e2c0db67c38a0124))) (_J 18 (_V 14 0x44e38004adfc97800eb3775c2892271c00e183d411038389c7000e7d138e0039d7e4bc00e6818c6e03981311300e9947c1443922c5ac00e400db67c38a0124) (_J 18 (_J 22 (_Z 21 22) (_J 22 (_V 13 0x213d10012b42d0fac389427a200e1b1c4dd03830109e880127e13d10039d248ff80e5be84dc0394015597e3124809026f00490eb0cc00e34b2444c38a0d24) (_J 22 (_V 10 0x3775c2890352e80e1c3d41103830352e80e580f95403943f182f0e48b16b003902c6a780e340db67c38a0124) (_V 13 0x31db98012b456a7fc38963b7300e1805fb5a90483018edcc0127f1db98039d491ff00e58063229804940b5ae71712481153730049002f96490123556d21c38a1924)))) (_V 10 0x4f4d783abddd70a243d41103830352e80e600f95403942c5ac00e4889c70038d09e9af0e2c0db67c38a0124)))) (_E _v3 0 (_V 13 0x4fc5c00eb613d1003ace88d5e0eaf775c28927e2e00e143d4110383427a200e6479f2403942c5ac00e4129528038d7446af0e2c0db67c38a0124) (_E _v13 0 (_V 3 0x22e012d011c) (_J 22 (_Z 21 22) (_J 22 (_E _v12 (-4) (_V 13 0x18c835812bc2480ef004ae1bbae00e2409203bc048601ea0880120c1240778049bc641ac0e69d11abc39601fe77441250162d6000490350e540e35b6cf8038a2024) (_E _v2 1 (_V 13 0x4fc5c00ec213d1003afe88d5e0eaf775c2893733240e0d09e88039927e2e00e01197dc03942c5ac00e4089c70038d7446af0e2c0db67c38a0124) (_V 12 0x285cd03a81ea0880ec02f03383abddd70a243d411038102d1bf0e580f95403942c5ac00e405cab1038d05e0670e2c0db67c38a0124))) (_J 22 (_V 13 0xd4ba00eb9f8c1783abddd70a240d4ba03860f50440e0c1a974039b0352e80e581ce0e03942c5ac00e40a45e4038d3f182f0e2c0db67c38a0124) (_V 13 0x27e2e00ebba235783abddd70a2427e2e03860f50440e0c4fc5c039b0352e80e583778203942c5ac00e4061e42038d7446af0e2c0db67c38a0124)))))))) (_V 10 0x31906b03a806eeb80e253d35e03842b34a80e0c42b6443981f2a800e50058b580049101138e0012346db3e038a0824)))))))))))))))))) (_E _v3 0 (_V 14 0x248ff803aa0109e88012a63f5f783a7ddd70a249f8b803850f50440e0e13d10039f427a200e7479f2403942c5ac00e3d29528038d47ebef0e2c0db67c38a0124) (_E _v13 0 (_V 3 0x22b012a011c) (_V 14 0x1c2a2683ab42b6440ea5d11abc3a801bbae0e249203bc3861ea0880e0c856c8839f10ad910e74e1513439b3cf9200e5162d6003902062910e341b6cf838a0224)))))) (_E _v13 0 (_V 6 0x42802070105021c01180126) (_V 12 0x1138e003a8ddd70a2444e3803860f50440e0c89c70039b1138e00e605478c03942271110e4027a6bc38f0352e80e380db67c38a0124))))) 37 ⟨⟨⟨⟨⟨f3.1,⟨f3.2,f4.1⟩⟩,⟨f4.2,⟨f5,f6.1⟩⟩⟩,⟨⟨f6.2,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11.1,f11.2⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f15⟩⟩,⟨⟨f16,f17⟩,⟨f18,f19.1⟩⟩⟩,⟨⟨f19.2,⟨f20,f21⟩⟩,⟨⟨f22,f26⟩,⟨f31.1,f31.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨f32.1,⟨f32.2,f33.1⟩⟩,⟨⟨f33.2,f35.1⟩,⟨f35.2,f42⟩⟩⟩,⟨⟨f43,⟨f97,bad⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem FGf {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:2 <= j):
 0  <=  217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((wci 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have te:=info.floor.secondEven lev
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f17:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have f22:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+0:=by clear*-pol;omega
 have f26:0 <= -a/\0 <= -(if (1:ℤ) <= a then (1:ℤ) else 0)\/0 <= a-1/\0 <= (if (1:ℤ) <= a then (1:ℤ) else 0)-1/\0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f27:0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f36:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-te;omega
 have f97:0 <= 1-τ\/0 <= τ-3\/0 <= 1-t\/0 <= t-3\/0 <= 3-a-y\/0 <= a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <= -y-1\/0 <= y-2:=by have q0:=info.zfI lev;clear*-q0;by_contra! bad;apply q0<;>omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f114:0 <= t-2*(t/2)/\0 <= 2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((wci 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-283376*(if (1:ℤ) <= a then (1:ℤ) else 0)+0):=by clear*-bad64;omega
 exact _go 120 (_B 7 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (a/2)))) (_B 5 (_B 4 (_L (t)) (_L (H))) (_B 6 (_L (y)) (_L (i))))) (_B 11 (_B 9 (_B 8 (_L (m)) (_L (ρ))) (_B 10 (_L (τ)) (_L (((wci 2 τ)))))) (_B 13 (_B 12 (_L (((if (1:ℤ) <= a then (1:ℤ) else 0)))) (_L (t/2))) (_B 14 (_L (τ/2)) (_L ((a+y+ρ-2*τ)/2)))))) (_B 19 (_B 9 (_B 4 (_B 2 (_B 1 (_L (_p (_a (_s _v0 _v1) (_m 2 _v2)))) (_L (_p (_g (_a (_s _v0 _v1) (_m 2 _v2)))))) (_B 3 (_L (_p _v0)) (_L (_p (_s (_n 1) _v0))))) (_B 6 (_B 5 (_L (_p (_s _v1 _v0))) (_L (_p (_s (_s (_s (_m 2 _v3) _v1) _v4) _v5)))) (_B 7 (_L (_p (_g (_s (_s (_s (_m 2 _v3) _v1) _v4) _v5)))) (_B 8 (_L (_p _v1)) (_L (_p _v6)))))) (_B 14 (_B 11 (_B 10 (_L (_p _v7)) (_L (_p _v4))) (_B 12 (_L (_p (_s (_a (_m 8 _v1) (_m 20 _v8)) (_m 8 _v9)))) (_B 13 (_L (_p _v10)) (_L (_p (_a (_s _v10 _v9) (_n 2))))))) (_B 16 (_B 15 (_L (_al (_p (_s (_n 3) _v9)) (_al (_p (_s _v9 (_n 5))) (_p (_s _v10 _v9))))) (_L (_p _v5))) (_B 17 (_L (_p (_s (_n 1) _v5))) (_B 18 (_L (_al (_bo (_p (_g _v9)) (_p (_g _v5))) (_bo (_p (_s _v9 (_n 1))) (_p (_s _v5 (_n 1)))))) (_L (_al (_p (_g _v9)) (_al (_p (_a (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v8)) (_m 8 _v9)) (_m 4 _v4)) (_m 4 _v1)) (_g (_n 4)))) (_al (_p (_a (_s (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v8)) (_m 8 _v9)) _v1) (_m 16 _v9)) (_m 3 _v4)) (_n 3))) (_p (_a (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v8)) (_m 8 _v9)) (_m 3 _v1)) (_m 32 _v9)) (_n 5)))))))))))) (_B 28 (_B 23 (_B 21 (_B 20 (_L (_al (_p (_s _v9 (_n 1))) (_p (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v8)) (_m 8 _v9)) _v1) (_n 0))))) (_L (_al (_bo (_p (_g _v1)) (_p (_g _v11))) (_bo (_p (_s _v1 (_n 1))) (_bo (_p (_s _v11 (_n 1))) (_p (_s (_n 1) _v11))))))) (_B 22 (_L (_p (_s (_n 1) _v11))) (_L (_p (_s _v3 (_m 2 _v12)))))) (_B 25 (_B 24 (_L (_p (_g (_s _v3 (_m 2 _v12))))) (_L (_p (_s _v9 (_m 2 _v13))))) (_B 26 (_L (_p (_s (_m 2 _v13) _v9))) (_B 27 (_L (_p (_s (_s (_a (_a _v1 _v5) _v8) (_m 2 _v9)) (_m 2 _v14)))) (_L (_p (_s (_m 2 _v14) (_s (_a (_a _v1 _v5) _v8) (_m 2 _v9))))))))) (_B 33 (_B 30 (_B 29 (_L (_p (_s (_g (_n 1)) (_a (_s (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 _v1) (_m 20 _v8)) (_m 8 _v9))) (_m 2257344 _v4)) (_m 255312 _v5)) (_m 2257169 _v9)) (_m 2906816 _v10)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v0)) (_m 283376 _v11)) (_n 0))))) (_L _0)) (_B 31 (_L _0) (_B 32 (_L _0) (_L _0)))) (_B 35 (_B 34 (_L _0) (_L _0)) (_B 36 (_L _0) (_B 37 (_L _0) (_L _0))))))) (_J 20 (_J 17 (_V 11 0xddd70a203d41103840452f00e743d411039403e5500e7889c4443912c5ac00e300d4ba038b2271c00e280db67c389011c) (_J 18 (_Z 17 18) (_J 18 (_E _v13 0 (_V 3 0x21f01110119) (_E _v12 0 (_V 6 0x420010701050217011e010a) (_V 13 0x89c7000e83775c2882271c00e183d411038444e3800e58114bc039d31c2040e50995c403902271110e3427a6bc38c0352e80e2c0db67c389011c))) (_J 18 (_V 11 0xddd70a203d41103840452f00e742ff5703940352e80e484af5bc39103e5500e40b16b0038c2c6a780e280db67c389011c) (_V 11 0xddd70a2027e2e03870f50440e0c114bc039d0352e80e491fafbc39103e5500e40b16b0038c2271c00e280db67c389011c))))) (_J 17 (_E _v3 0 (_V 5 0x22001050114010f010a) (_J 19 (_Z 17 19) (_E _v12 0 (_V 3 0x22101200117) (_E (_s (_a (_a _v1 _v5) _v8) (_m 2 _v9)) 2 (_V 13 0x26e68e012881bfc6c004a10b43eb0e2006ff1b00486c713740e0c0dfe36004963836300e5529528039305a398dd1245eff44038f02409bc01230b2444c3890d1c) (_E _v14 1 (_V 14 0x1cb42003a389c7000e87775c2882271c00e183d411038344e3800e58114bc03957e4b110e444c44c038f2c5ac00e3018c6e038b3968400e6c0db67c389011c) (_V 12 0x213d1003a30b43eb0e231c4dd03833836300e549f8b80393751f300e7c0555837449102409bc0123006ff1b0048a427a200e68b2444c3890d1c)))))) (_J 18 (_Z 17 18) (_J 18 (_E _v13 0 (_V 3 0x22001110119) (_E _v2 0 (_E _v12 0 (_V 6 0x422010502170114011f010a) (_E _v8 0 (_V 14 0xac355504a3044e380012881138b4404a106eeb80e20044e380048602a198a8120c089c70004960227168812008a5e003950132b8801240058b580048c3d08510e2c6db3e0389081c) (_E _v13 1 (_V 14 0x856c883a4427a200e8da974003a2ddd70a206a5d003860f50440e0cd4ba003960452f00e5479f2403902c5ac00e341f6a0038a10ad910e640db67c389011c) (_J 14 (_V 3 0x224010e0118) (_J 14 (_V 14 0x2271c003a244e3800e87775c2882271c00e18c7081038344e3800e5889c7003800452f00e54995c4039009e9af0e38b16b0038d0352e80e2c0db67c389011c) (_V 11 0xc641ac0e8c1bbae03887a82200e0c8a5e0039e4f4d780e507caa003900162d600123842b64438b01138e0012286db3e0389081c)))))) (_E _v3 2 (_E _v3 1 (_V 7 0x2230221010501020101011f010a) (_E _v8 0 (_V 7 0x14240822102004050112041f0818) (_J 14 (_E _v13 1 (_V 14 0x856c883a5427a200e905a37e03a31ea0880e87775c2880b46fc0e183d41103810452f00e543cb1303902c5ac00e345cab1038a10ad910e640db67c389011c) (_V 3 0x225010e0118)) (_J 14 (_E _v13 2 (_V 3 0x225010e0119) (_V 14 0x4f4d783a50409480e887a82203a1ddd70a200812903850f50440e04114bc03950352e80e480782b03902c5ac00e345cab1038a09e9af0e600db67c389011c)) (_V 13 0xc641ac0e9159a5403a2f504400e841bbae03882b34a80e15ea08803812297800e543028a039f0162d600123842b64438b013ec2a812286db3e0389081c))))) (_E _v12 1 (_V 3 0x22301220117) (_V 13 0x352e800e8f775c2880d4ba00e183d41103831a97400e58114bc03950352e80e4844c3c03902271110e3427a6bc38c07da800e280db67c389011c))))) (_J 18 (_E _v13 0 (_V 3 0x22001110119) (_V 12 0x95eb783a0ddd70a203d41103830452f00e540d4ba03940352e80e480f95403902c5ac00e30b1a9e038a12bd6f0e600db67c389011c)) (_V 11 0xddd70a203d41103830452f00e7827e2e03940352e80e491fafbc39103e5500e40b16b0038c2271c00e280db67c389011c)))))) 29 ⟨⟨⟨⟨⟨f3.1,f3.2⟩,⟨f4.1,f4.2⟩⟩,⟨⟨f5,f6.1⟩,⟨f6.2,⟨f7,f9⟩⟩⟩⟩,⟨⟨⟨f10,f13⟩,⟨f14,⟨f15,f16⟩⟩⟩,⟨⟨f17,f19.1⟩,⟨f19.2,⟨f20,f21⟩⟩⟩⟩⟩,⟨⟨⟨⟨f22,f26⟩,⟨f27,f36.1⟩⟩,⟨⟨f36.2,f110.1⟩,⟨f110.2,⟨f113.1,f113.2⟩⟩⟩⟩,⟨⟨⟨bad,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem VDG {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:2 <= j):
 0  <=  217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((wci 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have te:=info.floor.secondEven lev
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)-16:=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f22:0 <= a-1/\0 <= -(a-1):=by clear*-sim;omega
 have f25:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-te;omega
 have f97:0 <= 1-τ\/0 <= τ-3\/0 <= 1-t\/0 <= t-3\/0 <= 3-a-y\/0 <= a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <= -y-1\/0 <= y-2:=by have q0:=info.zfI lev;clear*-q0;by_contra! bad;apply q0<;>omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f114:0 <= t-2*(t/2)/\0 <= 2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((wci 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))-3936928):=by clear*-bad64;omega
 exact _go 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (t)) (_L (a)))) (_B 4 (_L (H)) (_B 5 (_L (y)) (_L (i))))) (_B 9 (_B 7 (_L (m)) (_B 8 (_L (τ)) (_L (τ/2)))) (_B 11 (_B 10 (_L (ρ)) (_L (((wci 2 τ))))) (_B 12 (_L (t/2)) (_L ((a+y+ρ-2*τ)/2)))))) (_B 14 (_B 7 (_B 3 (_B 1 (_L (_p _v0)) (_B 2 (_L (_p (_s (_n 1) _v0))) (_L (_p (_s (_s (_s (_m 2 _v1) _v2) _v3) _v4))))) (_B 5 (_B 4 (_L (_p (_g (_s (_s (_s (_m 2 _v1) _v2) _v3) _v4)))) (_L (_p _v5))) (_B 6 (_L (_p _v6)) (_L (_p (_s _v7 (_m 2 _v8))))))) (_B 10 (_B 8 (_L (_p (_g (_s _v7 (_m 2 _v8))))) (_B 9 (_L (_p _v3)) (_L (_p (_s (_s (_a (_m 8 _v2) (_m 20 _v9)) (_m 8 _v7)) (_n 16)))))) (_B 12 (_B 11 (_L (_p _v10)) (_L (_p (_a (_s _v10 _v7) (_n 2))))) (_B 13 (_L (_p _v4)) (_L (_p (_s (_n 1) _v4))))))) (_B 21 (_B 17 (_B 15 (_L (_al (_bo (_p (_g _v7)) (_p (_g _v4))) (_bo (_p (_s _v7 (_n 1))) (_p (_s _v4 (_n 1)))))) (_B 16 (_L (_p (_s _v2 (_n 1)))) (_L (_p (_g (_s _v2 (_n 1))))))) (_B 19 (_B 18 (_L (_p (_s _v1 (_m 2 _v11)))) (_L (_p (_g (_s _v1 (_m 2 _v11)))))) (_B 20 (_L (_p (_s (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)) (_m 2 _v12)))) (_L (_p (_s (_m 2 _v12) (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))))))) (_B 25 (_B 23 (_B 22 (_L (_al (_p (_s (_n 3) _v7)) (_al (_p (_s _v7 (_n 5))) (_p (_s _v10 _v7))))) (_L (_p (_s (_g (_n 1)) (_s (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 _v2) (_m 20 _v9)) (_m 8 _v7))) (_m 2257344 _v3)) (_m 255312 _v4)) (_m 2257169 _v7)) (_m 2906816 _v10)) (_m 56791 _v5)) (_m 224671 _v6)) (_m 1003588 _v0)) (_n 3936928)))))) (_B 24 (_L _0) (_L _0))) (_B 27 (_B 26 (_L _0) (_L _0)) (_B 28 (_L _0) (_L _0)))))) (_E _v1 0 (_V 5 0x2170102010f010c0108) (_J 14 (_V 11 0x44e3800e5f775c2842271c00e0c3d41103812271c00e40995c403982271110e38b16b0038a0352e80e240db67c3850116) (_E _v8 0 (_V 3 0x219010e0107) (_E _v11 0 (_V 3 0x21a01170112) (_E _v12 (-1) (_E _v9 1 (_V 5 0x141c1019081001090806) (_J 21 (_V 12 0x109e88039c89c7000e6b775c2842271c00e0c3d411038144e3800e441f6a003902657100e34b16b0038b10ad910e540db67c3850116) (_J 21 (_V 12 0x2271c0039addd70a1089c7003830f50440e05138e003912271c00e40995c4038d2c5ac00e2c0d4ba038909e9af0e540db67c3850116) (_V 10 0x31906b039c06eeb80e11ea08803814f4d780e3c7caa0038d10ad910e24044e38004880162d60012546db3e03850816)))) (_V 14 0x213d10039b89c7000e6a3f5f78399ddd70a1089c7003830f50440e05138e003914a54a00e41a344c038d2c5ac00e2909e88039347ebef0e180db67c3850116)))))) 23 ⟨⟨⟨⟨f4.1,⟨f4.2,f6.1⟩⟩,⟨⟨f6.2,f9⟩,⟨f10,f11.1⟩⟩⟩,⟨⟨f11.2,⟨f13,f14⟩⟩,⟨⟨f15,f16⟩,⟨f19.1,f19.2⟩⟩⟩⟩,⟨⟨⟨f20,⟨f22.1,f22.2⟩⟩,⟨⟨f25.1,f25.2⟩,⟨f113.1,f113.2⟩⟩⟩,⟨⟨⟨f104,bad⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Vk3 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:2 <= j):
 0  <=  217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((wci 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have te:=info.floor.secondEven lev
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f17:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f18:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-yl yh;omega
 have f20:0 <= -τ\/0 <= -y:=by clear*-yu;omega
 have f22:0 <= (8*a+20*ρ-8*τ)-a+3*y\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H:=by clear*-pol;omega
 have f24:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-1\/0 <= -(a%2)\/0 <= -ρ-2/\0 <= 3*a-8*τ:=by clear*-pos d;omega
 have f31:0 <= (8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0 <= (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0 <= (8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-ext0;omega
 have f33:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have f34:0 <= t-2*(t/2)/\0 <= -(t-2*(t/2)):=by clear*-te;omega
 have f35:0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f36:0 <= ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0 <= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have f37:0 <= (((a+y+ρ-2*τ+t)/2))-2*((a+y+ρ-2*τ+t)/4)/\0 <= 1-(((a+y+ρ-2*τ+t)/2))+2*((a+y+ρ-2*τ+t)/4):=by omega
 have f40:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f41:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f42:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f44:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)+t\/0 <= 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f45:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= ((a+y+ρ-2*τ+t)/2)\/0 <= 2*((a+y+ρ-2*τ+t)/4)-((a+y+ρ-2*τ+t)/2):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).shifted lev |>.1
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f97:0 <= 1-τ\/0 <= τ-3\/0 <= 1-t\/0 <= t-3\/0 <= 3-a-y\/0 <= a+y-5\/0 <= ρ-1\/0 <= -ρ-1\/0 <= -y-1\/0 <= y-2:=by have q0:=info.zfI lev;clear*-q0;by_contra! bad;apply q0<;>omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f114:0 <= t-2*(t/2)/\0 <= 2*(t/2)-t:=by have xx:=info.floor.secondEven lev;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(217832*((8*a+20*ρ-8*τ))+2257344*(H)-255312*(y)-2257169*(τ)+2906816*((wci 2 τ))+56791*(i)+224671*(m)-1003588*((a%2))+0):=by clear*-bad64;omega
 exact _go 120 (_B 8 (_B 4 (_B 2 (_B 1 (_L (a%2)) (_L (a))) (_B 3 (_L (a/2)) (_L (t)))) (_B 6 (_B 5 (_L (H)) (_L (y))) (_B 7 (_L (τ)) (_L (i))))) (_B 12 (_B 10 (_B 9 (_L (m)) (_L (τ/2))) (_B 11 (_L (ρ)) (_L (ρ/2)))) (_B 14 (_B 13 (_L (((wci 2 τ)))) (_L ((a+y+ρ-2*τ)/2))) (_B 15 (_L (t/2)) (_B 16 (_L ((a+y+ρ-2*τ+t)/2)) (_L ((a+y+ρ-2*τ+t)/4))))))) (_B 26 (_B 13 (_B 6 (_B 3 (_B 1 (_L (_p (_a (_s _v0 _v1) (_m 2 _v2)))) (_B 2 (_L (_p (_g (_a (_s _v0 _v1) (_m 2 _v2))))) (_L (_p _v0)))) (_B 4 (_L (_p (_s (_n 1) _v0))) (_B 5 (_L (_p (_s _v1 _v0))) (_L (_p (_s (_s (_s (_m 2 _v3) _v1) _v4) _v5)))))) (_B 9 (_B 7 (_L (_p (_g (_s (_s (_s (_m 2 _v3) _v1) _v4) _v5)))) (_B 8 (_L (_p _v1)) (_L (_p _v6)))) (_B 11 (_B 10 (_L (_p _v7)) (_L (_p _v8))) (_B 12 (_L (_p (_s _v6 (_m 2 _v9)))) (_L (_p (_g (_s _v6 (_m 2 _v9))))))))) (_B 19 (_B 16 (_B 14 (_L (_p (_s _v10 (_m 2 _v11)))) (_B 15 (_L (_p (_a (_s (_n 1) _v10) (_m 2 _v11)))) (_L (_p _v4)))) (_B 17 (_L (_p (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)))) (_B 18 (_L (_p _v12)) (_L (_p (_a (_s _v12 _v6) (_n 2))))))) (_B 22 (_B 20 (_L (_al (_p (_s (_n 3) _v6)) (_al (_p (_s _v6 (_n 5))) (_p (_s _v12 _v6))))) (_B 21 (_L (_al (_p (_s (_n 7) _v6)) (_al (_p (_s _v6 (_n 9))) (_p (_s _v12 _v6))))) (_L (_p _v5)))) (_B 24 (_B 23 (_L (_p (_s (_n 1) _v5))) (_L (_al (_p (_g _v6)) (_p (_g _v5))))) (_B 25 (_L (_al (_p (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) _v1) (_m 3 _v5))) (_p (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_m 4 _v1)) (_m 4 _v4))))) (_L (_al (_p (_g _v6)) (_al (_p (_s (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_n 1))) (_al (_p (_g _v0)) (_bo (_p (_s (_g _v10) (_n 2))) (_p (_s (_m 3 _v1) (_m 8 _v6))))))))))))) (_B 39 (_B 32 (_B 29 (_B 27 (_L (_al (_p (_s (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_m 4 _v4)) (_m 4 _v1)) (_m 4 _v5))) (_al (_p (_s (_s (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_m 3 _v5)) _v1) (_m 16 _v6)) (_m 3 _v4))) (_p (_s (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_m 5 _v5)) (_m 3 _v1)) (_m 32 _v6)))))) (_B 28 (_L (_p (_s (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) (_m 2 _v13)))) (_L (_p (_g (_s (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) (_m 2 _v13))))))) (_B 30 (_L (_p (_s _v3 (_m 2 _v14)))) (_B 31 (_L (_p (_g (_s _v3 (_m 2 _v14))))) (_L (_p (_s (_a (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) _v3) (_m 2 _v15))))))) (_B 35 (_B 33 (_L (_p (_a (_s (_n 1) (_a (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) _v3)) (_m 2 _v15)))) (_B 34 (_L (_p (_s _v15 (_m 2 _v16)))) (_L (_p (_a (_s (_n 1) _v15) (_m 2 _v16)))))) (_B 37 (_B 36 (_L (_al (_p (_s (_n 1) _v6)) (_al (_p (_s _v6 (_n 3))) (_al (_p (_s (_n 1) _v3)) (_al (_p (_s _v3 (_n 3))) (_al (_p (_s (_s (_n 3) _v1) _v5)) (_al (_p (_s (_a _v1 _v5) (_n 5))) (_al (_p (_s _v10 (_n 1))) (_al (_p (_s (_g _v10) (_n 1))) (_al (_p (_s (_g _v5) (_n 1))) (_p (_s _v5 (_n 2))))))))))))) (_L (_p (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_s (_s (_a (_m 217832 (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6))) (_m 2257344 _v4)) (_m 255312 _v5)) (_m 2257169 _v6)) (_m 2906816 _v12)) (_m 56791 _v7)) (_m 224671 _v8)) (_m 1003588 _v0)) (_n 0)))))) (_B 38 (_L _0) (_L _0))))) (_B 45 (_B 42 (_B 40 (_L _0) (_B 41 (_L _0) (_L _0))) (_B 43 (_L _0) (_B 44 (_L _0) (_L _0)))) (_B 48 (_B 46 (_L _0) (_B 47 (_L _0) (_L _0))) (_B 50 (_B 49 (_L _0) (_L _0)) (_B 51 (_L _0) (_L _0))))))) (_E _v5 0 (_J 24 (_E _v1 0 (_E (_s (_a _v3 (_m 4 _v6)) _v5) 0 (_V 11 0x44e2220e9d60443c3a6419b910e941bbae03892271110e15ea08803840162d60012446a5d003900135ff11123c6db3e038a0824) (_E (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) (-1) (_E _v13 (-1) (_E _v10 0 (_V 10 0xac355504aa018e0aa812987caa003a506eeb80e25ea08803840162d6001244f4214439001138e00123c6db3e038a0824) (_E _v6 1 (_V 10 0xf421443ab427a200ea80f95403a5ddd70a242d1bf03870f50440e10b16b003912271c00e3c0db67c38a0124) (_E _v13 (-2) (_E _v6 2 (_V 6 0x22d022c012a0107011c0115) (_E _v9 1 (_V 3 0x12d022e010c) (_J 19 (_V 3 0x22e0113010b) (_J 19 (_E _v9 2 (_V 3 0x22f0113010c) (_E _v10 2 (_V 5 0x8261430102f0110080b) (_E (_s (_a _v3 (_m 4 _v6)) _v5) 26 (_V 11 0x215b220ec4084f44004b02fd8110e941bbae03896ae5710e1c42b6443857a82200e10058b580049201243b91123c6db3e038a0824) (_E (_s (_a (_m 2 _v1) (_m 5 _v10)) (_m 2 _v6)) 1 (_E _v9 3 (_V 11 0x215b220ecd09e8803b003e5500e97775c2890b46fc0e1c3d41103842c5ac00e4889c70038f10ad910e300db67c38a0124) (_J 20 (_V 3 0x2330114010b) (_J 20 (_V 10 0x3d41103a603e5500e97775c2890f50440e1027a6bc3942c5ac00e480d4ba03902271c00e3c0db67c38a0124) (_V 10 0x4f4d783b303e5500e97775c2890f50440e0cb16b003940352e80e4089c70038f09e9af0e2c0db67c38a0124)))) (_V 11 0x846bcf0e99a974003b213d35e0ec45503443a506eeb80e2427a6bc3867a82200e10058b58004920109a451123c6db3e038a0824))))) (_V 10 0x4f4d783ae03e5500e97775c2890f50440e0cb16b003930352e80e4089c70038f09e9af0e2c0db67c38a0124))))) (_V 11 0x84f4400eb11fafbc3ab3733240e99197dc03a5ddd70a243d4110384427a200e6cb16b003912271c00e3c0db67c38a0124)))) (_V 11 0x561aaa812a40e1d55304a6032d7f5412946eeb8038901ea088012100ac3555049b058b580012451fafbc390044e3800123db6cf8038a2024)) (_V 11 0x213d10012a23f5f783a70201850f129807ac3e444a506eeb80e251fafbc3867a82200e10058b5800491cba2110e3c6db3e038a0824))) (_E _v3 0 (_V 5 0x227012601050115010f) (_E _v14 0 (_V 3 0x2280127011e) (_E (_s (_a (_m 2 _v1) (_m 5 _v10)) (_m 2 _v6)) 0 (_V 12 0x1f1ed803a989c7000ea236b1403a5ddd70a2489c7003860f50440e0d138e0039d2271c00e6089c44439209e9af0e440db67c38a0124) (_J 26 (_J 35 (_V 12 0xd4ba003a803e5500e9489c4443a3ddd70a24352e803860f50440e0c6a5d0039d0352e80e68b16b0039107da800e3c0db67c38a0124) (_J 35 (_E _v9 1 (_V 3 0x22a0123010c) (_J 19 (_V 3 0x22a0113010b) (_J 19 (_E _v9 2 (_V 3 0x22b0113010c) (_V 13 0x352e800ea04f4d783ab03e5500e97775c2890d4ba00e183d41103831a97400e740d4ba039a2c5ac00e481f6a0038f09e9af0e2c0db67c38a0124)) (_V 10 0x4f4d783aa03e5500e97775c2890f50440e0cb16b003930352e80e4089c70038f09e9af0e2c0db67c38a0124)))) (_J 35 (_V 3 0x2280123011d) (_J 35 (_E _v14 1 (_V 3 0x22a0123011e) (_V 12 0xd4ba003aa03e5500e97775c2890d4ba00e183d41103831a97400e740d4ba039a2271110e4827a6bc39107da800e3c0db67c38a0124)) (_J 35 (_E _v3 2 (_E _v2 0 (_V 13 0x44e3800eae271c003a82657100e97775c2892271c00e18c7081038344e3800e7489c7003802271110e4827a6bc3910352e80e400db67c38a0124) (_E (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) (-2) (_E _v1 2 (_V 13 0x1ea0880eae271c003a831c2040eb4995c403a5ddd70a2489c70038644e3800e743d41103812271110e4827a6bc3910352e80e400db67c38a0124) (_E _v15 (-1) (_J 19 (_V 8 0x2828282e0d2d1420141d011811152013) (_J 19 (_V 12 0x15262003a803e5500e941f6a003a3ddd70a245498803860f50440e0ca9310039d0352e80e6827a6bc3932c5ac00e480db67c38a0124) (_V 13 0x368542812a006320d604ae2d5c880e946eeb8038976f4340e1807a82200483c641ac0e8006d0a85049d058b5800124dd11abc39003d743cc123db6cf8038a2024))) (_E (_s (_a _v3 (_m 4 _v6)) _v5) 12 (_V 6 0x82f142d142c0405011a1415) (_E _v10 0 (_V 7 0x82a1030042d042c0405011a0c15) (_V 13 0x70a89a0ea1d11abc3b0215b220eb8f3e4803a501bbae0e249203bc3861ea0880e0c42b64439f38544d0e7562d6003922062910e3c1b6cf838a0224))))) (_E _v13 (-1) (_V 3 0x22d012c011c) (_E _v15 0 (_V 6 0x228022e022d0120011d011b) (_E (_s (_a _v3 (_m 4 _v6)) _v5) 7 (_V 12 0x65d10884a82271110ebcc819443a51f6a000e8c0ddd703895498800e18f50440383cba2110e74352e8039ab16b000e4436d9f038a0424) (_V 13 0x197442212a11fafbc3af0213d10012b4c819443a501295280128c0ddd7038989c7000e18f50440383cba2110e740427a20049bb16b000e4436d9f038a0424)))))) (_V 11 0x2a4c400ea80f95403a507da800e8f775c2891526200e183d41103830352e80e6889c44439209e9af0e440db67c38a0124)) (_J 35 (_E _v14 1 (_V 5 0x42a01230105021e010f) (_V 12 0xd4ba003aa03e5500e97775c2890d4ba00e183d41103831a97400e740d4ba039a2271110e4827a6bc39107da800e3c0db67c38a0124)) (_J 35 (_J 19 (_V 12 0x1a974003a81e7c900e9509e8803a3ddd70a246a5d003860f50440e0cd4ba0039d10ad910e4cb16b0039207da800e3c0db67c38a0124) (_J 19 (_E _v9 2 (_V 3 0x22a0113010c) (_V 13 0x13d35e0ea8d4ba003a803e5500e97775c2890d4ba00e183d41103831a97400e740d4ba039a2c5ac00e481f6a0038f09e9af0e2c0db67c38a0124)) (_V 11 0x9e9af00e9db9dfe03a5c641ac0e8c1bbae03894f4d780e19ea08803830162d600124c42b644390c440880e3c6db3e038a0824))) (_J 35 (_V 10 0x109e8803a3ddd70a243d411038306a5d00e685ac7c039507d9d10e489203bc39107da800e3c0db67c38a0124) (_J 35 (_Z 21 35) (_Z 22 35)))))))))) (_J 26 (_E _v2 1 (_V 13 0x522f200eaac6a7803a83a48800e97775c28912bd6f0e20b1a9e03863867d40e0d6353c039d0352e80e68a45e403802c5ac00e440db67c38a0124) (_V 11 0x6a5d000eab7782003a50ddd700e26ff57003832271110e68d4ba0038112bd6f0e600b16b000491028e6f33123cdb67c038a1024)) (_V 12 0x9f8b803a81e7c900e97775c28947ebef0e2027e2e03860f50440e0c4fc5c039d0352e80e68b16b003911879080e3c0db67c38a0124))))))) (_E _v1 0 (_E (_s (_a _v3 (_m 4 _v6)) _v5) 0 (_V 11 0x44e2220e9d60443c3a6419b910e941bbae03892271110e15ea08803840162d60012446a5d003900135ff11123c6db3e038a0824) (_E (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) (-1) (_E _v13 (-1) (_E _v10 0 (_V 10 0xac355504aa018e0aa812987caa003a506eeb80e25ea08803840162d6001244f4214439001138e00123c6db3e038a0824) (_E _v6 1 (_V 10 0xf421443ab427a200ea80f95403a5ddd70a242d1bf03870f50440e10b16b003912271c00e3c0db67c38a0124) (_E _v13 (-2) (_E _v6 2 (_V 6 0x22d022c012a0107011c0115) (_E _v9 1 (_V 3 0x12d022e010c) (_J 19 (_V 3 0x22e0113010b) (_J 19 (_E _v9 2 (_V 3 0x22f0113010c) (_E _v10 2 (_V 5 0x8261430102f0110080b) (_E (_s (_a _v3 (_m 4 _v6)) _v5) 26 (_V 11 0x215b220ec4084f44004b02fd8110e941bbae03896ae5710e1c42b6443857a82200e10058b580049201243b91123c6db3e038a0824) (_E (_s (_a (_m 2 _v1) (_m 5 _v10)) (_m 2 _v6)) 1 (_E _v9 3 (_V 11 0x215b220ecd09e8803b003e5500e97775c2890b46fc0e1c3d41103842c5ac00e4889c70038f10ad910e300db67c38a0124) (_J 20 (_V 3 0x2330114010b) (_J 20 (_V 10 0x3d41103a603e5500e97775c2890f50440e1027a6bc3942c5ac00e480d4ba03902271c00e3c0db67c38a0124) (_V 10 0x4f4d783b303e5500e97775c2890f50440e0cb16b003940352e80e4089c70038f09e9af0e2c0db67c38a0124)))) (_V 11 0x846bcf0e99a974003b213d35e0ec45503443a506eeb80e2427a6bc3867a82200e10058b58004920109a451123c6db3e038a0824))))) (_V 10 0x4f4d783ae03e5500e97775c2890f50440e0cb16b003930352e80e4089c70038f09e9af0e2c0db67c38a0124))))) (_V 11 0x84f4400eb11fafbc3ab3733240e99197dc03a5ddd70a243d4110384427a200e6cb16b003912271c00e3c0db67c38a0124)))) (_V 11 0x561aaa812a40e1d55304a6032d7f5412946eeb8038901ea088012100ac3555049b058b580012451fafbc390044e3800123db6cf8038a2024)) (_V 11 0x213d10012a23f5f783a70201850f129807ac3e444a506eeb80e251fafbc3867a82200e10058b5800491cba2110e3c6db3e038a0824))) (_E _v3 0 (_V 5 0x227012601050115010f) (_J 25 (_V 11 0x1a97400e9c44c3c03a5ddd70a24352e803860f50440e0c89c4443990352e80e60b16b0039107da800e3c0db67c38a0124) (_J 25 (_E _v14 0 (_V 3 0x2280127011e) (_E _v1 1 (_V 12 0x89c7003a989c7000ea0995c403a5ddd70a2489c7003860f50440e0d138e0039d0352e80e6489c44439209e9af0e440db67c38a0124) (_E _v2 0 (_V 4 0x22a012901030100) (_E (_s (_a (_m 2 _v1) (_m 5 _v10)) (_m 2 _v6)) 0 (_V 2 0x42b0119) (_J 35 (_V 12 0xd4ba003a81130f00e9489c4443a3ddd70a24352e803860f50440e0c6a5d0039d0352e80e60b16b0039107da800e3c0db67c38a0124) (_J 35 (_E _v9 1 (_V 3 0x22c0123010c) (_J 19 (_V 3 0x22c0113010b) (_J 19 (_E _v9 2 (_V 3 0x22d0113010c) (_V 13 0x352e800ea04f4d783ad1130f00e97775c2890d4ba00e183d41103831a97400e740d4ba03982c5ac00e481f6a0038f09e9af0e2c0db67c38a0124)) (_V 10 0x4f4d783ac03e5500e97775c2890f50440e0c0d4ba03992c5ac00e4c89c70038f09e9af0e2c0db67c38a0124)))) (_J 35 (_V 3 0x2280123011d) (_J 35 (_E _v2 2 (_V 12 0x3ed4003ac190b700e94a931003a3ddd70a24549880386172ac40e0c1f6a003800352e80e6089c44439209e9af0e440db67c38a0124) (_V 11 0x1a97400eb00f95403a5ddd70a240812903830d4ba00e040d4ba03982271110e4827a6bc3911526200e3c0db67c38a0124)) (_J 35 (_E (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) (-2) (_E _v1 2 (_V 13 0x1ea0880eaa271c003a831c2040eb4995c403a5ddd70a2489c70038644e3800e743d41103810352e80e6489c44439209e9af0e440db67c38a0124) (_E _v15 (-1) (_J 19 (_V 8 0x2828282e0c2d1420141d011914152013) (_J 19 (_V 12 0x15262003a81130f00e941f6a003a3ddd70a245498803860f50440e0ca9310039d0352e80e6027a6bc3932c5ac00e480db67c38a0124) (_V 13 0x368542812a006320d604ae2d5c880e946eeb8038976f4340e1807a82200483c641ac0e8006d0a85049d7446af0e64162d600049303d743cc123db6cf8038a2024))) (_E (_s (_a _v3 (_m 4 _v6)) _v5) 12 (_V 6 0x82f142d142c040501181015) (_E _v10 0 (_V 10 0x27d1d443b02480ef0eb4d0d7bc3ac01bbae0e247a82203831138e00e60b1ad3c39558b5800e481b6cf838a0224) (_V 13 0x70a89a0ea1d11abc3b0215b220eb8f3e4803a501bbae0e249203bc3861ea0880e0c42b64439f38544d0e7562d6003922062910e3c1b6cf838a0224))))) (_E _v2 1 (_E _v13 (-1) (_V 3 0x22e012c011c) (_E _v15 0 (_V 6 0x228022f022e0120011d011b) (_E (_s (_a _v3 (_m 4 _v6)) _v5) 7 (_V 13 0x197442212a089c4443b03ed4000eb61a7b443a503775c0e255262003865cab100e0f2e884439d1f6a000e00352e80398b16b000e4436d9f038a0424) (_V 14 0x65d10884a847ebef0ec0084f44004ae0252a50012b4056d63444a503775c0e26271c0038601669390120f2e884439d0109e880126c04a54a00480b16b000e4436d9f038a0424)))) (_V 5 0x22d0123010201010115))) (_J 35 (_E _v3 2 (_V 4 0x22c01230105010f) (_E _v14 1 (_V 3 0x22d012c011e) (_V 12 0xd4ba003ad1130f00e97775c2890d4ba00e183d41103831a97400e740d4ba03982271110e4827a6bc39107da800e3c0db67c38a0124))) (_J 35 (_J 19 (_V 13 0x1ea0880ea8b46fc03a80f2c4c0e9509e8803a3ddd70a242d1bf0386168df80e743d411038110ad910e4cb16b00392172ac40e3c0db67c38a0124) (_J 19 (_E _v9 2 (_V 3 0x22c0113010c) (_V 13 0x352e800ea04f4d783ac1130f00e97775c2890d4ba00e183d41103831a97400e740d4ba03982c5ac00e481f6a0038f09e9af0e2c0db67c38a0124)) (_V 11 0x9e9af00ea87caa003a5c641ac0e8c1bbae03892b34a80e0d3d35e038110ad910e64058b580049301138e00123c6db3e038a0824))) (_J 35 (_V 10 0xf95403a5427a200e8f775c2890f50440e0c1a974039807d9d10e489203bc39107da800e3c0db67c38a0124) (_J 35 (_Z 21 35) (_Z 22 35)))))))))))))) (_J 25 (_E _v2 0 (_V 4 0x228012601000119) (_E _v14 0 (_V 3 0x2290127011e) (_J 35 (_V 12 0xd4ba003a91130f00e9489c4443a3ddd70a24352e803861a97400e743d41103990352e80e60b16b0039107da800e3c0db67c38a0124) (_J 35 (_E _v9 1 (_V 3 0x22a0123010c) (_V 13 0x13d35e0ea8d4ba003a91130f00e97775c2890d4ba00e186a5d0039d0f50440e640d4ba03982c5ac00e481f6a0038f09e9af0e2c0db67c38a0124)) (_J 35 (_V 3 0x2290123011d) (_J 35 (_V 11 0x1130f00e946a5d003a3ddd70a24352e803860f50440e640d4ba03982271110e4827a6bc39107da800e3c0db67c38a0124) (_J 35 (_E (_s (_a (_m 2 _v1) (_m 5 _v10)) (_m 2 _v6)) 0 (_V 12 0xfb5003aa44e3800ea45478c03a5ddd70a2444e3803862271c00e743d4110399044e380e6089c44439209e9af0e440db67c38a0124) (_E _v1 2 (_V 12 0x89c7003ab89c7000ea4995c403a5ddd70a2489c70038644e3800e743d41103992271110e4827a6bc3910352e80e400db67c38a0124) (_E _v2 1 (_V 4 0x12b022c01000119) (_V 5 0x22c0123010201010115)))) (_J 35 (_E _v2 2 (_V 5 0x22a0125012301000119) (_V 11 0x1a97400ea80f95403a5ddd70a24352e803810204a40e640d4ba03982271110e4827a6bc3911526200e3c0db67c38a0124)) (_J 35 (_V 12 0x9203bc04a9b12e3c0e971906b03a306eeb80e26480ef0386012407781275ea088039910ad910e60058b58004923ed4000e3c6db3e038a0824) (_J 35 (_V 10 0xf95403a5427a200e8f775c2890f50440e641a974039807d9d10e489203bc39107da800e3c0db67c38a0124) (_J 35 (_Z 21 35) (_Z 22 35)))))))))))) (_V 10 0xf95403a5ddd70a243d4110383427a200e641a974039807d9d10e489203bc39107da800e3c0db67c38a0124))))))) (_E _v3 0 (_V 5 0x226012501070105010f) (_J 23 (_E _v14 0 (_V 3 0x2270126011e) (_J 26 (_V 12 0xd4ba003a7ddd70a24352e803860f50440e0c6a5d0039d0352e80e6889c44439703e5500e58b16b0039107da800e3c0db67c38a0124) (_J 26 (_E _v2 1 (_E _v16 0 (_V 14 0x39684003a9fc97800e9c4c44c03a5ddd70a2489c7003860f50440e0dcb42003a23968400e81f92f0039d7e4b110e5cb16b003910631b80e400db67c38a0124) (_E _v11 (-1) (_E _v1 2 (_V 5 0x82b282a08080110140e) (_E _v13 1 (_V 6 0x282c0c2b1425141c20170110) (_V 12 0x213d1003ac4fc5c00ea3775c28947ebef0e20dccc90383427a200e6c9f8b80380465f700e58b16b003912271c00e3c0db67c38a0124))) (_V 12 0x213d1003aa168df80e9b775c2890b46fc0e183d41103843d08510e5c3cb1303962c5ac00e445cab1038f427a200e340db67c38a0124))) (_E _v3 2 (_V 7 0x22902280125010501020101010f) (_E _v14 1 (_V 3 0x22a0129011e) (_E _v10 (-3) (_E _v11 (-2) (_E _v2 3 (_V 6 0x142b102d0808080308000110) (_V 11 0x6a5d00eb7775c28912bd6f0e202ff5703830352e80e680d4ba03810dde080e58b16b003912c6a780e3c0db67c38a0124)) (_V 3 0x22c012b010d)) (_V 13 0x427a200eacb46fc03aa1ea0880ea3775c2890b46fc0e185a37e039d0f50440e04f421443970f2c4c0e58b16b00391172ac40e3c0db67c38a0124))))) (_E _v11 (-1) (_E _v13 1 (_V 7 0x102918280825081c081701100c0e) (_V 11 0x84f4400ea41154cc38901679bab1221324550383427a200e6c352e8039a986ed00e5b771700391ac38c00e3c44906c38a0524)) (_V 12 0x213d1003a8168df80e9b775c2890b46fc0e183d41103843d08510e5c3cb1303962c5ac00e445cab1038f427a200e340db67c38a0124))))) (_Z 23 37)))) 37 ⟨⟨⟨⟨⟨f3.1,⟨f3.2,f4.1⟩⟩,⟨f4.2,⟨f5,f6.1⟩⟩⟩,⟨⟨f6.2,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11.1,f11.2⟩⟩⟩⟩,⟨⟨⟨f12.1,⟨f12.2,f13⟩⟩,⟨f14,⟨f15,f16⟩⟩⟩,⟨⟨f17,⟨f18,f19.1⟩⟩,⟨⟨f19.2,f20⟩,⟨f22,f24⟩⟩⟩⟩⟩,⟨⟨⟨⟨f31,⟨f33.1,f33.2⟩⟩,⟨f34.1,⟨f34.2,f35.1⟩⟩⟩,⟨⟨f35.2,⟨f37.1,f37.2⟩⟩,⟨⟨f97,bad⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem zKo {j:ℕ} (lev:2<=j):
 zj9 ⟨217832,2257344,0,-255312,-2257169,2906816,0⟩ wgS 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=VsG s div info lev
  norm_num [wgS,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=Vjy s div info lev
  norm_num [wgS,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=FGf s div info lev
  by_cases ap:(1:ℤ) <= a<;>norm_num [wgS,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢<;>linarith only[v]
 ·have v:=VDG s div info lev
  norm_num [wgS,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=Vk3 s div info lev
  norm_num [wgS,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
def whz:Rate:=⟨6291243,3014490,3936928,1003588,56791,274000,224671⟩
private theorem Vft {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=1):
 0  <=  316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((wci 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have floor0:=info.floor.second lev
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f13:0 <= H+1:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)+12:=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f22:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+13:=by clear*-pol;omega
 have f23:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-a\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear*-pol;omega
 have f26:0 <= (t)-2*(t/2)/\0 <= 1-(t)+2*(t/2):=by omega
 have f27:0 <= φ+t-2*(t/2):=by clear*-floor0;omega
 have f28:0 <= φ+1:=by clear*-floor0;omega
 have f33:0 <= (3*a+1)-(3*a+1)/\0 <= -((3*a+1)-(3*a+1)):=by omega
 have f34:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f35:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f36:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f39:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0 <= φ+(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f116:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+16\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+20:=by
  have hp0 (h:0<τ):=s.uv5 (by decide) h
  norm_num [ubQ.uhx,ubQ.ufX] at hp0
  clear*-hp0;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((wci 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+6291243):=by clear*-bad64;omega
 exact _go 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (t)))) (_B 4 (_L (H)) (_B 5 (_L (y)) (_L (τ))))) (_B 9 (_B 7 (_L (i)) (_B 8 (_L (m)) (_L (τ/2)))) (_B 11 (_B 10 (_L (ρ)) (_L (t/2))) (_B 12 (_L (φ)) (_L (((wci 2 τ)))))))) (_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p _v0)) (_L (_p (_s (_n 1) _v0)))) (_B 3 (_L (_p (_s _v1 _v0))) (_L (_p (_s (_s (_s (_m 2 _v2) _v1) _v3) _v4))))) (_B 6 (_B 5 (_L (_p (_g (_s (_s (_s (_m 2 _v2) _v1) _v3) _v4)))) (_L (_p _v1))) (_B 7 (_L (_p _v5)) (_L (_p _v6))))) (_B 12 (_B 10 (_B 9 (_L (_p _v7)) (_L (_p (_s _v5 (_m 2 _v8))))) (_B 11 (_L (_p (_g (_s _v5 (_m 2 _v8))))) (_L (_p (_a _v3 (_n 1)))))) (_B 14 (_B 13 (_L (_p (_a (_s (_a (_m 8 _v1) (_m 20 _v9)) (_m 8 _v5)) (_n 12)))) (_L (_p _v4))) (_B 15 (_L (_p (_s (_n 1) _v4))) (_L (_al (_bo (_p (_g _v5)) (_p (_g _v4))) (_bo (_p (_s _v5 (_n 1))) (_p (_s _v4 (_n 1)))))))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L (_al (_p (_s _v5 (_n 1))) (_p (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v9)) (_m 8 _v5)) _v1) (_n 13))))) (_L (_al (_p (_g _v5)) (_al (_p (_s (_s (_a (_m 8 _v1) (_m 20 _v9)) (_m 8 _v5)) _v1)) (_p (_a (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v9)) (_m 8 _v5)) (_m 4 _v1)) (_m 4 _v3)) (_n 16))))))) (_B 19 (_L (_p (_s _v2 (_m 2 _v10)))) (_L (_p (_a (_s (_n 1) _v2) (_m 2 _v10)))))) (_B 22 (_B 21 (_L (_p (_s (_a _v11 _v2) (_m 2 _v10)))) (_L (_p (_a _v11 (_n 1))))) (_B 23 (_L (_al (_p (_g _v5)) (_al (_p (_s (_g _v2) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v1) _v9) (_m 6 _v5))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v1) (_m 3 _v4)) (_m 4 _v9)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v2 (_m 4 _v5)) _v4)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v2 (_m 4 _v5)) _v4) (_s (_a (_a _v1 _v4) _v9) (_m 2 _v5)))) (_n 1))) (_al (_p (_s (_a (_a _v1 _v4) _v9) (_m 2 _v5))) (_al (_p (_s (_a (_a (_a (_m 2 _v11) (_m 2 (_s (_a (_a _v1 _v4) _v9) (_m 2 _v5)))) (_m 2 _v2)) (_n 3)) (_a (_m 3 _v1) (_n 1)))) (_al (_p (_s (_a (_a (_a (_m 2 _v11) (_m 2 (_s (_a (_a _v1 _v4) _v9) (_m 2 _v5)))) (_m 2 _v2)) (_n 3)) (_a (_a (_a (_m 4 _v1) (_m 3 _v4)) (_m 4 _v9)) (_n 1)))) (_al (_p (_s (_a (_a (_a _v11 (_s (_a (_a _v1 _v4) _v9) (_m 2 _v5))) _v2) (_n 1)) (_s (_a _v2 (_m 4 _v5)) _v4))) (_al (_p (_s (_a (_a (_a _v11 (_s (_a (_a _v1 _v4) _v9) (_m 2 _v5))) _v2) (_n 1)) (_a (_s (_a _v2 (_m 4 _v5)) _v4) (_s (_a (_a _v1 _v4) _v9) (_m 2 _v5))))) (_p (_a _v11 (_s (_a (_a _v1 _v4) _v9) (_m 2 _v5)))))))))))))))) (_L (_p _v12))))) (_B 28 (_B 26 (_B 25 (_L (_al (_p (_g _v5)) (_al (_p (_a (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v9)) (_m 8 _v5)) (_m 4 _v3)) (_m 4 _v1)) (_n 16))) (_al (_p (_a (_s (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v9)) (_m 8 _v5)) _v1) (_m 16 _v5)) (_m 3 _v3)) (_n 13))) (_p (_a (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v9)) (_m 8 _v5)) (_m 3 _v1)) (_m 32 _v5)) (_n 20))))))) (_L (_al (_p (_s (_n 3) _v5)) (_al (_p (_s _v5 (_n 5))) (_p (_s _v12 _v5)))))) (_B 27 (_L (_p (_s (_g (_n 1)) (_a (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 _v1) (_m 20 _v9)) (_m 8 _v5))) (_m 1470912 _v3)) (_m 315511 _v4)) (_m 1472734 _v5)) (_m 5000 _v12)) (_m 1562000 _v11)) (_m 56791 _v6)) (_m 224671 _v7)) (_m 1003588 _v0)) (_n 6291243))))) (_L _0))) (_B 30 (_B 29 (_L _0) (_L _0)) (_B 31 (_L _0) (_L _0)))))) (_E _v10 (-1) (_V 6 0x41b010501030213010d010b) (_J 15 (_J 16 (_Z 15 16) (_E _v9 (-2) (_E _v2 1 (_V 7 0x101e141d08060803080d010c080b) (_E _v10 0 (_V 3 0x21f011e0113) (_V 13 0x134ba00e7f775c28704d2e80e103d41103810e2fc00e5426974039404d2e80e4009c429c1678de0e3c467b6038b036d9f0e204e20297011a))) (_V 13 0x88273c0e757d590039b01bbae0e1c5f56403841ea0880e08beac803940e34a20e718d9f5038f02d70d0e305437c038b06db3e0e209c40297021a))) (_J 22 (_Z 15 22) (_J 22 (_V 5 0x10501030216011c010b) (_J 22 (_V 4 0xc051416800f010c) (_J 22 (_V 5 0xc0505160f1c080f010c) (_J 22 (_V 6 0x10501030216080f010e010b) (_J 22 (_V 7 0x16050a0314160a1c300f010c0a0b) (_J 22 (_E _v8 0 (_V 3 0x21d010f010a) (_J 17 (_Z 15 17) (_J 17 (_J 24 (_Z 24 15) (_J 24 (_V 11 0xddd700e1fd41100381e0b8ac0e5805f564004952afbb00e464ec4f038e010b427c122c5bd98439836d9f00e2004e200397101a) (_J 24 (_V 11 0x5a1f580e1c18e26e804810303d100125826bb0a00495018a33dd1244043c82a048e09ecdf69122d138c8c3980164889812201fbd00397681a) (_V 11 0xddd700e1fd4110038184df280e5805f5640049541f2110e44df5ee038e01671c00122c125eb439836d9f00e2004e200397101a)))) (_V 12 0x80f31039dddd70a1c3d4110381181e880e585f5640395039e2e0e444d384438e07f9080e2c407988389036d9f0e204e20297011a)))) (_J 22 (_J 17 (_Z 15 17) (_J 17 (_V 12 0x3775c2870beac80e1034a9d03820225d00e042fab2039603a1d40e443ea68838f1eefe10e382a1be038b036d9f0e204e20297011a) (_V 12 0x3775c2870beac80e103d41103820beac80e5805c7a43910fa9a20e3c7bbf8438e022feb0e3012fd5038b036d9f0e204e20297011a))) (_J 22 (_V 12 0x3775c2870beac80e100988a03820cee1c0e042fab2039604d0770e708aeb8838f0603fc0e302a1be038b036d9f0e204e20297011a) (_J 22 (_J 17 (_Z 15 17) (_J 17 (_V 11 0xb43eb0e1f1c4dd0381607a200e5b5578c039539e2e00e47e088e838f825e350e38048f1b0048b2c91130e23f7a02970d1a) (_V 11 0xddd70a1c3d411038117d5900e580e4cf03916effe20e3cab6aa438e0e980a3020934038b036d9f0e204e20297011a))) (_J 22 (_V 10 0x3775c2870f50440e045f564039648dd620e3c4c146438e04d2e80e3059c70038b036d9f0e204e20297011a) (_J 17 (_Z 15 17) (_J 17 (_J 25 (_V 11 0xb43eb0e1f1c4dd0381607a200e5b5578c039539e2e00e4487905438e0123c6c0122e2719183992c91130e23f7a02970d1a) (_J 25 (_J 24 (_Z 24 15) (_J 24 (_V 11 0x299850e1cb7c3303814780b00e58e980291390f4b0e3862a34038b0aab1c0e60bbf3983990a48dd0e20ea60297031a) (_J 24 (_V 11 0xb43eb0e1f1c4dd0381607a200e5b5578c039521e4150e380745bd8048b39e2e00e600c519ee84992c91130e23f7a02970d1a) (_V 11 0x455330e1d324550381607a200e585ac6c03954867cd0e39c0e30038b134ba00e600a4dd2a849911241b0e2186a0297051a)))) (_J 24 (_Z 24 15) (_J 24 (_V 11 0xddd700e1fd41100381e0b8ac0e5a7281503952afbb00e464ec4f038e010b427c122c5bd98439836d9f00e2004e200397101a) (_J 24 (_V 11 0x5a1f580e1c18e26e804810303d10012581aabc600495018a33dd1244043c82a048e09ecdf69122d138c8c3980164889812201fbd00397681a) (_V 11 0xddd700e1fd4110038184df280e5be1e76039541f2110e44df5ee038e01671c00122c125eb439836d9f00e2004e200397101a)))))) (_V 11 0xddd70a1ce9802820f15e40e045f564039603a1d40e443ea68838f1305190e381fa9c038b036d9f0e204e20297011a)))))))))))))))) 27 ⟨⟨⟨⟨⟨f4.1,f4.2⟩,⟨f5,f6.1⟩⟩,⟨⟨f6.2,f7⟩,⟨f8,f9⟩⟩⟩,⟨⟨⟨f10,f11.1⟩,⟨f11.2,f13⟩⟩,⟨⟨f14,f19.1⟩,⟨f19.2,f20⟩⟩⟩⟩,⟨⟨⟨⟨f22,f23⟩,⟨f26.1,f26.2⟩⟩,⟨⟨f27,f28⟩,⟨f39,f98⟩⟩⟩,⟨⟨⟨f116,f104⟩,⟨bad,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem FMV {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=1):
 0  <=  316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((wci 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3014490:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by omega
 have f13:0 <= H+1:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+12\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-hp;omega
 have f23:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-a\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have f24:0 <= (8*a+20*ρ-8*τ)-a+11\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have f26:0 <= (8*a+20*ρ-8*τ)+7\/0 <= H-a-1/\0 <= τ-1:=by clear*-d pos;omega
 have f27:0 <= (8*a+20*ρ-8*τ)-(-3)\/0 <= (-5)-(8*a+20*ρ-8*τ)\/0 <= τ-(1)\/0 <= (-1)-τ\/0 <= a-(8)\/0 <= (6)-a\/0 <= H-5:=by clear*-first;omega
 have f31:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have f32:0 <= (t)-2*(t/2)/\0 <= 1-(t)+2*(t/2):=by omega
 have f33:0 <= φ+t-2*(t/2):=by clear*-floor0;omega
 have f34:0 <= φ+1:=by clear*-floor0;omega
 have f39:0 <= (3*a+1)-(3*a+1)/\0 <= -((3*a+1)-(3*a+1)):=by omega
 have f40:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f41:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f42:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f45:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0 <= φ+(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((wci 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+3014490):=by clear*-bad64;omega
 obtain hh0|hh0:=lt_or_ge t 0
 ·linarith only[f13,f19,f6,f7,hh0]
 ·obtain f20|f20:=f20
  ·obtain hh2|hh2:=lt_or_ge (t/2) 0
   ·linarith only[f32,hh0,hh2]
   ·obtain f26|f26:=f26
    ·obtain hh4|hh4:=lt_or_ge ρ 0
     ·obtain hh5|hh5:=lt_or_ge (ρ/2) 0
      ·obtain hh6|hh6:=lt_or_ge φ 0
       ·obtain hh7|hh7:=lt_or_ge a 2
        ·linarith only[f26,f8,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
         ·linarith only[f19,f20,f26,f31,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 1
          ·obtain hh10|hh10:=lt_or_ge ρ (-1)
           ·obtain f24|f24:=f24
            ·obtain hh12|hh12:=lt_or_ge t 2
             ·linarith only[f13,f19,f26,f6,f8,hh10,hh12]
             ·obtain hh13|hh13:=lt_or_ge (t/2) 1
              ·linarith only[f32,hh12,hh13]
              ·obtain hh14|hh14:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
               ·linarith only[f26,hh14]
               ·obtain hh15|hh15:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                ·linarith only[f19,f20,f26,f31,hh10,hh15]
                ·obtain hh16|hh16:=lt_or_ge (ρ/2) (-1)
                 ·obtain f27|f27|f27|f27|f27|f27|f27:=f27
                  ·obtain hh18|hh18:=lt_or_ge (a/2) 4
                   ·linarith only[f12,f27,f3,f4,f8,hh16,hh18]
                   ·obtain hh19|hh19:=lt_or_ge t 4
                    ·linarith only[f13,f19,f3,f4,f6,hh18,hh19]
                    ·obtain hh20|hh20:=lt_or_ge (t/2) 2
                     ·linarith only[f32,hh19,hh20]
                     ·obtain hh21|hh21:=lt_or_ge (a/2) 5
                      ·linarith only[bad,f98,f10,f20,f27,f3,f33,f4,f6,f9,hh20,hh21,hh6]
                      ·obtain hh22|hh22:=lt_or_ge H 0
                       ·obtain hh23|hh23:=lt_or_ge (a/2) 6
                        ·obtain hh24|hh24:=lt_or_ge ρ (-4)
                         ·linarith only[f27,f3,f4,f8,hh23,hh24]
                         ·linarith only[bad,f98,f10,f20,f3,f33,f6,f9,hh20,hh21,hh22,hh24,hh6]
                        ·linarith only[f24,f3,f4,hh23,hh9]
                       ·linarith only[bad,f98,f10,f19,f20,f24,f3,f34,f4,f9,hh21,hh22]
                  ·linarith only[f27,hh14]
                  ·linarith only[f20,f27]
                  ·linarith only[f27,f8]
                  ·obtain hh18|hh18:=lt_or_ge (a/2) 4
                   ·linarith only[f27,f3,f4,hh18]
                   ·obtain hh19|hh19:=lt_or_ge (t/2) 2
                    ·linarith only[f13,f19,f27,f32,f6,hh19]
                    ·obtain hh20|hh20:=lt_or_ge ρ (-4)
                     ·linarith only[f24,f8,hh20,hh9]
                     ·linarith only[bad,f98,f10,f20,f24,f33,f4,f6,f9,hh19,hh20,hh6]
                  ·linarith only[f12,f26,f27,f8,hh16]
                  ·linarith only[bad,f98,f10,f19,f20,f26,f27,f34,f4,f9]
                 ·linarith only[bad,f98,f10,f12,f13,f20,f31,f34,f4,f8,f9,hh15,hh16]
            ·first | linarith only[bad,f98,f10,f19,f24,f26,f34,f4,f8,f9,hh10] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
           ·linarith only[bad,f98,f10,f13,f20,f31,f34,f4,f8,f9,hh10,hh8]
          ·linarith only[bad,f98,f10,f13,f19,f20,f34,f4,f9,hh9]
       ·obtain hh7|hh7:=lt_or_ge a 2
        ·linarith only[f26,f8,hh4,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[f13,f19,f6,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·linarith only[f3,f4,hh7,hh9]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
           ·linarith only[bad,f98,f10,f19,f20,f26,f3,f31,f6,f9,hh10,hh6,hh8,hh9]
           ·obtain hh11|hh11:=lt_or_ge (a/2) 2
            ·linarith only[bad,f98,f10,f13,f20,f3,f31,f4,f8,f9,hh10,hh11,hh6]
            ·obtain hh12|hh12:=lt_or_ge t 2
             ·linarith only[f13,f19,f3,f4,f6,hh11,hh12]
             ·obtain f24|f24:=f24
              ·obtain hh14|hh14:=lt_or_ge (t/2) 1
               ·linarith only[f32,hh12,hh14]
               ·obtain hh15|hh15:=lt_or_ge a 5
                ·linarith only[bad,f98,f10,f20,f26,f3,f6,f9,hh11,hh12,hh15,hh6]
                ·obtain hh16|hh16:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
                 ·linarith only[f19,f20,f26,f31,hh15,hh16]
                 ·obtain hh17|hh17:=lt_or_ge (2*a+5*ρ-2*τ) 0
                  ·obtain f27|f27|f27|f27|f27|f27|f27:=f27
                   ·linarith only[f27,hh17]
                   ·linarith only[f20,f24,f27,f31,f8,hh16]
                   ·linarith only[f20,f27]
                   ·linarith only[f27,f8]
                   ·linarith only[f24,f27,hh17]
                   ·linarith only[bad,f98,f10,f13,f20,f27,f31,f4,f8,f9,hh16,hh6]
                   ·linarith only[bad,f98,f10,f19,f20,f26,f27,f4,f9,hh6]
                  ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh17,hh6]
              ·linarith only[bad,f98,f10,f19,f20,f24,f26,f3,f6,f9,hh11,hh12,hh6]
      ·linarith only[f12,hh4,hh5]
     ·linarith only[bad,f98,f10,f20,f34,f4,f6,f7,f9,hh0,hh4]
    ·linarith only[f20,f26]
  ·obtain f26|f26:=f26
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f20,hh3]
    ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
     ·linarith only[f20,f45]
     ·linarith only[f45,hh0]
     ·linarith only[f11,f26,f45,f7,hh3]
     ·linarith only[f11,f20,f26,f45,f7,hh3]
     ·linarith only[f11,f19,f45,hh0,hh3]
     ·linarith only[f11,f26,f45,f7,hh0,hh3]
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·linarith only[bad,f98,f10,f11,f13,f19,f34,f4,f45,f6,f9,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f32,hh5,hh6]
       ·obtain f23|f23|f23:=f23
        ·linarith only[f20,f23]
        ·obtain hh8|hh8:=lt_or_ge a 4
         ·linarith only[bad,f98,f10,f11,f19,f33,f4,f45,f6,f9,hh3,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 2
          ·linarith only[f3,f4,hh8,hh9]
          ·obtain f21|f21|f21|f21:=f21
           ·linarith only[f20,f21]
           ·obtain hh11|hh11:=lt_or_ge t 3
            ·linarith only[bad,f98,f10,f13,f19,f21,f3,f33,f45,f6,f9,hh11,hh6,hh9]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
             ·obtain hh13|hh13:=lt_or_ge t 4
              ·obtain hh14|hh14:=lt_or_ge ρ 0
               ·linarith only[f13,f20,f23,f31,f6,hh12,hh13,hh14]
               ·linarith only[bad,f98,f10,f13,f19,f34,f4,f45,f6,f9,hh11,hh14]
              ·linarith only[bad,f98,f10,f19,f21,f23,f34,f4,f45,f6,f9,hh13]
             ·linarith only[bad,f98,f10,f11,f13,f19,f21,f31,f34,f4,f9,hh12,hh3]
           ·first | linarith only[bad,f98,f10,f11,f13,f21,f33,f34,f4,f6,f9,hh3,hh6] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
           ·linarith only[bad,f98,f10,f11,f13,f19,f21,f3,f33,f4,f6,f9,hh3,hh6,hh9]
        ·obtain hh8|hh8:=lt_or_ge a 4
         ·linarith only[bad,f98,f10,f11,f19,f33,f4,f45,f6,f9,hh3,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 2
          ·linarith only[f3,f4,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge t 3
           ·linarith only[bad,f98,f10,f13,f19,f23,f3,f33,f45,f6,f9,hh10,hh6,hh9]
           ·obtain hh11|hh11:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
            ·obtain hh12|hh12:=lt_or_ge τ 3
             ·linarith only[bad,f98,f10,f20,f23,f3,f31,f34,f9,hh11,hh12,hh8,hh9]
             ·obtain hh13|hh13:=lt_or_ge (τ/2) 2
              ·linarith only[f11,hh12,hh13]
              ·linarith only[bad,f98,f10,f11,f13,f19,f23,f34,f4,f45,f9,hh13]
            ·linarith only[bad,f98,f10,f11,f13,f19,f23,f31,f34,f4,f9,hh11,hh3]
     ·obtain hh5|hh5:=lt_or_ge ρ 1
      ·obtain f23|f23|f23:=f23
       ·linarith only[f20,f23]
       ·linarith only[bad,f98,f10,f11,f13,f19,f23,f4,f45,f6,f9,hh3,hh5]
       ·obtain hh7|hh7:=lt_or_ge φ 2
        ·linarith only[bad,f98,f10,f11,f19,f26,f4,f45,f6,f9,hh3,hh5,hh7]
        ·first | linarith only[bad,f98,f10,f11,f20,f23,f26,f4,f9,hh3,hh5,hh7] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
      ·linarith only[bad,f98,f10,f13,f19,f26,f45,f5,f6,f7,f9,hh5]
     ·linarith only[bad,f98,f10,f11,f13,f20,f26,f4,f45,f6,f9,hh0,hh3]
     ·obtain f24|f24:=f24
      ·obtain f23|f23|f23:=f23
       ·linarith only[f20,f23]
       ·linarith only[bad,f98,f10,f11,f13,f19,f23,f34,f4,f45,f9,hh3]
       ·linarith only[bad,f98,f10,f11,f13,f19,f23,f24,f4,f45,f9,hh3]
      ·linarith only[bad,f98,f10,f11,f13,f19,f24,f26,f4,f45,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f13,f19,f26,f4,f45,f9,hh3]
     ·obtain f23|f23|f23:=f23
      ·linarith only[f20,f23]
      ·obtain hh6|hh6:=lt_or_ge (2*a+5*ρ-2*τ) 1
       ·linarith only[bad,f98,f10,f11,f13,f19,f23,f4,f45,f9,hh3,hh6]
       ·obtain f21|f21|f21|f21:=f21
        ·linarith only[f20,f21]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 2
         ·obtain hh9|hh9:=lt_or_ge t 2
          ·linarith only[bad,f98,f10,f11,f13,f19,f4,f45,f6,f9,hh3,hh6,hh9]
          ·linarith only[bad,f98,f10,f11,f19,f23,f3,f4,f45,f6,f9,hh3,hh8,hh9]
         ·obtain hh9|hh9:=lt_or_ge ρ 0
          ·linarith only[bad,f98,f10,f11,f20,f21,f23,f34,f4,f9,hh3,hh9]
          ·linarith only[bad,f98,f10,f13,f19,f23,f3,f4,f45,f9,hh8,hh9]
        ·linarith only[bad,f98,f10,f11,f13,f19,f21,f34,f4,f45,f9,hh3]
        ·linarith only[bad,f98,f10,f11,f13,f19,f21,f34,f4,f45,f9,hh3]
      ·obtain hh6|hh6:=lt_or_ge H 0
       ·obtain hh7|hh7:=lt_or_ge a 1
        ·linarith only[bad,f98,f10,f11,f13,f19,f26,f45,f5,f9,hh3,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[f13,f20,f6,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 1
          ·linarith only[f19,f3,f4,f6,hh6,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge a 3
           ·linarith only[bad,f98,f10,f11,f13,f19,f23,f3,f45,f9,hh10,hh3,hh9]
           ·obtain hh11|hh11:=lt_or_ge t 2
            ·linarith only[f13,f20,f6,hh10,hh11]
            ·obtain hh12|hh12:=lt_or_ge (a/2) 2
             ·linarith only[f19,f3,f4,f6,hh11,hh12,hh6]
             ·obtain hh13|hh13:=lt_or_ge t 3
              ·linarith only[bad,f98,f10,f11,f13,f19,f23,f3,f45,f6,f9,hh12,hh13,hh3]
              ·linarith only[bad,f98,f10,f19,f23,f34,f4,f45,f6,f9,hh13,hh6]
       ·obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
        ·linarith only[f26,hh7]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·linarith only[bad,f98,f10,f11,f19,f26,f3,f4,f45,f9,hh3,hh6,hh8]
         ·linarith only[bad,f98,f10,f11,f19,f23,f3,f4,f45,f9,hh3,hh6,hh8]
   ·obtain hh3|hh3:=lt_or_ge (τ/2) 1
    ·linarith only[f11,f20,hh3]
    ·obtain f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45|f45:=f45
     ·linarith only[f20,f45]
     ·linarith only[f45,hh0]
     ·linarith only[f11,f14,f45,f7,hh3]
     ·linarith only[f11,f14,f20,f45,f7,hh3]
     ·linarith only[f11,f19,f26,f45,f6,f7,hh3]
     ·linarith only[f11,f14,f20,f26,f45,f6,f7,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f34,f4,f45,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f45,f5,f6,f7,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f20,f26,f4,f45,f6,f7,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f4,f45,f7,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f4,f45,f7,f9,hh3]
     ·linarith only[bad,f98,f10,f11,f14,f19,f26,f4,f45,f7,f9,hh3]
private theorem VdI {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=1):
 0  <=  316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((wci 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-274000*(if (1:ℤ) <= a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have f22:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+0:=by clear*-pol;omega
 have f26:0 <= -a/\0 <= -(if (1:ℤ) <= a then (1:ℤ) else 0)\/0 <= a-1/\0 <= (if (1:ℤ) <= a then (1:ℤ) else 0)-1/\0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f27:0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f28:0 <= (8*a+20*ρ-8*τ)-1\/0 <= -τ\/0 <= H-a-1:=by clear*-pos d;omega
 have f35:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have f36:0 <= (t)-2*(t/2)/\0 <= 1-(t)+2*(t/2):=by omega
 have f37:0 <= φ+t-2*(t/2):=by clear*-floor0;omega
 have f38:0 <= φ+1:=by clear*-floor0;omega
 have f39:0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f40:0 <= ((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)/\0 <= -(((a+y+ρ-2*τ+t)/2)-((a+y+ρ-2*τ+t)/2)):=by omega
 have f42:0 <= (((a+y+ρ-2*τ+t)/2)+t)-2*(((a+y+ρ-2*τ+t)/2+t)/2)/\0 <= 1-(((a+y+ρ-2*τ+t)/2)+t)+2*(((a+y+ρ-2*τ+t)/2+t)/2):=by omega
 have f43:0 <= (3*a+1)-(3*a+1)/\0 <= -((3*a+1)-(3*a+1)):=by omega
 have f44:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f45:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f46:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f48:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)+t\/0 <= 2*((a+y+ρ-2*τ+t)/2)-(a+y+ρ-2*τ)-t:=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).parity.2
   simp only[zz,wd1] at law
   omega
  unfold uiu ufA at eq
  omega
 have f49:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0 <= φ+(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((wci 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-274000*(if (1:ℤ) <= a then (1:ℤ) else 0)+0):=by clear*-bad64;omega
 exact _go 120 (_B 9 (_B 4 (_B 2 (_B 1 (_L (a%2)) (_L (a))) (_B 3 (_L (a/2)) (_L (t)))) (_B 6 (_B 5 (_L (H)) (_L (y))) (_B 7 (_L (τ)) (_B 8 (_L (i)) (_L (m)))))) (_B 13 (_B 11 (_B 10 (_L (τ/2)) (_L (ρ))) (_B 12 (_L (((if (1:ℤ) <= a then (1:ℤ) else 0)))) (_L ((a+y+ρ-2*τ)/2)))) (_B 15 (_B 14 (_L (t/2)) (_L (φ))) (_B 16 (_L ((a+y+ρ-2*τ+t)/2)) (_B 17 (_L (((a+y+ρ-2*τ+t)/2+t)/2)) (_L (((wci 2 τ))))))))) (_B 26 (_B 13 (_B 6 (_B 3 (_B 1 (_L (_p (_a (_s _v0 _v1) (_m 2 _v2)))) (_B 2 (_L (_p (_g (_a (_s _v0 _v1) (_m 2 _v2))))) (_L (_p _v0)))) (_B 4 (_L (_p (_s (_n 1) _v0))) (_B 5 (_L (_p (_s _v1 _v0))) (_L (_p (_s (_s (_s (_m 2 _v3) _v1) _v4) _v5)))))) (_B 9 (_B 7 (_L (_p (_g (_s (_s (_s (_m 2 _v3) _v1) _v4) _v5)))) (_B 8 (_L (_p _v1)) (_L (_p _v6)))) (_B 11 (_B 10 (_L (_p _v7)) (_L (_p _v8))) (_B 12 (_L (_p (_s _v6 (_m 2 _v9)))) (_L (_p (_g (_s _v6 (_m 2 _v9))))))))) (_B 19 (_B 16 (_B 14 (_L (_p _v4)) (_B 15 (_L (_p (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)))) (_L (_p _v5)))) (_B 17 (_L (_p (_s (_n 1) _v5))) (_B 18 (_L (_al (_bo (_p (_g _v6)) (_p (_g _v5))) (_bo (_p (_s _v6 (_n 1))) (_p (_s _v5 (_n 1)))))) (_L (_al (_p (_g _v6)) (_al (_p (_a (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_m 4 _v4)) (_m 4 _v1)) (_g (_n 4)))) (_al (_p (_a (_s (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) _v1) (_m 16 _v6)) (_m 3 _v4)) (_n 3))) (_p (_a (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_m 3 _v1)) (_m 32 _v6)) (_n 5)))))))))) (_B 22 (_B 20 (_L (_al (_p (_s _v6 (_n 1))) (_p (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) _v1) (_n 0))))) (_B 21 (_L (_al (_bo (_p (_g _v1)) (_p (_g _v11))) (_bo (_p (_s _v1 (_n 1))) (_bo (_p (_s _v11 (_n 1))) (_p (_s (_n 1) _v11)))))) (_L (_p (_s (_n 1) _v11))))) (_B 24 (_B 23 (_L (_al (_p (_s (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6)) (_n 1))) (_al (_p (_g _v6)) (_p (_s (_s _v4 _v1) (_n 1)))))) (_L (_p (_s (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) (_m 2 _v12))))) (_B 25 (_L (_p (_g (_s (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) (_m 2 _v12))))) (_L (_p (_s _v3 (_m 2 _v13))))))))) (_B 39 (_B 32 (_B 29 (_B 27 (_L (_p (_a (_s (_n 1) _v3) (_m 2 _v13)))) (_B 28 (_L (_p (_s (_a _v14 _v3) (_m 2 _v13)))) (_L (_p (_a _v14 (_n 1)))))) (_B 30 (_L (_p (_s (_a (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) _v3) (_m 2 _v15)))) (_B 31 (_L (_p (_a (_s (_n 1) (_a (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) _v3)) (_m 2 _v15)))) (_L (_p (_s (_a _v15 _v3) (_m 2 _v16))))))) (_B 35 (_B 33 (_L (_p (_a (_s (_n 1) (_a _v15 _v3)) (_m 2 _v16)))) (_B 34 (_L (_al (_p (_g _v6)) (_al (_p (_s (_g _v3) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v1) _v10) (_m 6 _v6))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v1) (_m 3 _v5)) (_m 4 _v10)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v3 (_m 4 _v6)) _v5)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v3 (_m 4 _v6)) _v5) (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)))) (_n 1))) (_al (_p (_a (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) _v3)) (_p (_s (_s (_m 2 _v15) (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6))) _v3)))))))))) (_L (_al (_p (_g _v6)) (_al (_p (_s (_g _v3) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v1) _v10) (_m 6 _v6))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v1) (_m 3 _v5)) (_m 4 _v10)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v3 (_m 4 _v6)) _v5)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v3 (_m 4 _v6)) _v5) (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)))) (_n 1))) (_al (_p (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6))) (_al (_p (_s (_a (_a (_a (_m 2 _v14) (_m 2 (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)))) (_m 2 _v3)) (_n 3)) (_a (_m 3 _v1) (_n 1)))) (_al (_p (_s (_a (_a (_a (_m 2 _v14) (_m 2 (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)))) (_m 2 _v3)) (_n 3)) (_a (_a (_a (_m 4 _v1) (_m 3 _v5)) (_m 4 _v10)) (_n 1)))) (_al (_p (_s (_a (_a (_a _v14 (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6))) _v3) (_n 1)) (_s (_a _v3 (_m 4 _v6)) _v5))) (_al (_p (_s (_a (_a (_a _v14 (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6))) _v3) (_n 1)) (_a (_s (_a _v3 (_m 4 _v6)) _v5) (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6))))) (_p (_a _v14 (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)))))))))))))))))) (_B 37 (_B 36 (_L (_p _v17)) (_L (_p (_s (_g (_n 1)) (_a (_s (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 _v1) (_m 20 _v10)) (_m 8 _v6))) (_m 1470912 _v4)) (_m 315511 _v5)) (_m 1472734 _v6)) (_m 5000 _v17)) (_m 1562000 _v14)) (_m 56791 _v7)) (_m 224671 _v8)) (_m 1003588 _v0)) (_m 274000 _v11)) (_n 0)))))) (_B 38 (_L _0) (_L _0))))) (_B 46 (_B 42 (_B 40 (_L _0) (_B 41 (_L _0) (_L _0))) (_B 44 (_B 43 (_L _0) (_L _0)) (_B 45 (_L _0) (_L _0)))) (_B 49 (_B 47 (_L _0) (_B 48 (_L _0) (_L _0))) (_B 51 (_B 50 (_L _0) (_L _0)) (_B 52 (_L _0) (_L _0))))))) (_J 20 (_E _v14 (-1) (_E _v13 (-1) (_V 6 0x42701070105021a010f010d) (_J 17 (_V 14 0x1671c003a7150df00e9b775c2891671c00e183d41103842ce3800e6c10b9403a525c2040e504685243a81678de0e44134ba038e036d9f0e284e202a30124) (_E _v9 0 (_V 3 0x2290111010c) (_J 34 (_Z 17 34) (_J 34 (_V 5 0x107010502220128010d) (_J 34 (_V 5 0x4002a90c071422010e800b) (_J 34 (_V 6 0x10290c0705220f28010e080b) (_J 34 (_V 7 0x829022701260122011b0110040b) (_J 34 (_V 8 0x6029282714260c071422141b010e300b) (_J 34 (_V 15 0x107c84412a5671c003a7150df00e9b775c2891671c00e1981e8803a20f50440e0cb38e0039b042e500e95415280394721b690e420f908838b036d9f0e284e202a30124) (_J 34 (_V 14 0x7b5fd504a96945b00e981154cc3890d35ac0e1dc0e3003864c91540e11c0e3003a214e7900e9404e25fb44900ce5a80e3bdafea838b11241b0e2986a02a30524) (_J 34 (_V 14 0xd526d504a96945b00e981154cc3891671c00e1dc0e3003867038c00e8932455038314e7900e9460494c3a82357680e3806a936a848b11241b0e2986a02a30524) (_J 34 (_V 15 0x40b994412a5671c003a77588100e9b775c2891671c00e1981e8803a20f50440e0cb38e0039b042e500e95415280394d295890e400817328848b036d9f0e284e202a30124) (_J 34 (_V 5 0x829012601220110040b) (_V 15 0x107c84412a5671c003a77588100e9b775c2891671c00e1981e8803a20f50440e0cb38e0039b042e500e95415280394721b690e420f908838b036d9f0e284e202a30124))))))))))))))) (_J 17 (_V 12 0x5f56403a6ddd70a243d4110384042e500e943d41103941678de0e441341dc38f04d2e80e3859c70038d036d9f0e284e202a30124) (_J 22 (_J 18 (_Z 17 18) (_J 18 (_E _v3 0 (_V 5 0x228010701050127010d) (_E _v6 1 (_V 13 0x1678de0ea4b38e003a817d5900e9b775c2891671c00e183d411038404d2e80e5810b9403a525c2040e50468524390036d9f0e284e202a30124) (_J 34 (_Z 17 34) (_J 34 (_Z 34 40) (_J 34 (_V 4 0x80290c0714220116) (_J 34 (_V 5 0x8290c07052201160f27) (_J 34 (_V 4 0x429012801220110) (_J 34 (_V 5 0x302914280c0714220116) (_J 34 (_V 13 0x83e4220ea4b38e003a817d5900e9b775c2891671c00e1981e8803a20f50440e0c10b9403a55054a00e51c86da4390036d9f0e284e202a30124) (_J 34 (_E _v15 (-1) (_J 33 (_Z 17 33) (_J 33 (_Z 33 40) (_J 33 (_V 4 0x80290c0714210116) (_J 33 (_V 5 0x8290c07052101160f27) (_J 33 (_V 4 0x429012801210110) (_J 33 (_V 5 0x302914280c0714210116) (_J 33 (_V 13 0xf6bfaa0ea5dcaf403a60455330e25c0e3003864c91540e1381c6003a10ce5a80e58539e403a501437494125004e25fb449011241b0e2986a02a30524) (_E _v12 (-2) (_V 14 0x5437c004a8013940a812ac3775c038901671c00121bd41100384beac800e8a72815039841f2110e590b94003a5a6eff40e5007eb34f049036d9f00e2804e2003a31024) (_V 14 0x20f90883a92ce3800ea303d1003ab17d5900e9b775c2891671c00e183d4110384607a200e5c10b9403a55fa4e40e51c86da4390036d9f0e284e202a30124))))))))) (_V 14 0x7038c004aaf6bfaa0ea5dcaf403a60455330e25c0e3003864c91540e1381c60039d0ce5a80e58539e403a501437494125004e25fb449011241b0e2986a02a30524)) (_J 34 (_V 13 0x22bae20ea45437c03a8ddd70a2459c7003860beac80e883d41103830603fc0e5810b9403a50824d00e5016da04390036d9f0e284e202a30124) (_J 34 (_V 13 0x6effe20ea4b38e003a8ddd70a2459c70038617d5900e883d411038303a1d40e5810b9403a524beb00e510531a4390036d9f0e284e202a30124) (_J 34 (_V 13 0x48dd620ea4b38e003a8ddd70a2459c70038617d5900e883d411038304d2e80e5810b9403a51671c00e50a5db64390036d9f0e284e202a30124) (_V 13 0xfa9a20ea4b38e003a8ddd70a2459c70038617d5900e883d411038303a1d40e5810b9403a524beb00e50a5db64390036d9f0e284e202a30124)))))))))))))) (_J 18 (_V 12 0x5f56403a6ddd70a24134ba03870f50440e0c10b9403a504d2e80e481341dc3a736b5a20e4493a9e038d036d9f0e284e202a30124) (_V 12 0x5f56403a6ddd70a2439e2e03870f50440e0c10b9403a504d2e80e481341dc3a783e4220e4459c70038d036d9f0e284e202a30124)))) (_J 22 (_Z 17 22) (_E _v10 0 (_V 4 0x142808140811010e) (_J 34 (_Z 17 34) (_J 34 (_V 5 0x107010502220127010d) (_J 34 (_V 4 0x128010701220611) (_J 34 (_V 4 0x428040701220327) (_J 34 (_V 13 0x181e88012a17d59003a603775c0e27cfcc383871e880f0e14f504403843d101e0e89e13c3c39610b9400e942d18cc3900db67c0e2938802a30424) (_J 34 (_V 7 0x228040701050222011601270411) (_J 34 (_V 12 0x107c8443a817d5900e9b775c2890f30ad0e1c3d41103841e880f0e8859c700396042e500e9466de60390036d9f0e284e202a30124) (_J 34 (_E (_s (_a _v3 (_m 4 _v6)) _v5) 8 (_V 13 0xd64fe0ea4048a49004a803775c0e2652733838728f8a10e18f504403842fab200e88c3397c39610b9400e9609c80c3900db67c0e2938802a30424) (_E _v14 0 (_V 13 0xd64fe0eaa0f90883a801bbae0e24f3a5a43871e880f0e187a82203841e880f0e88396dc4396085ca00e9547dcfc39006db3e0e289c402a30224) (_E _v6 2 (_V 12 0xf440783ab17d5900ea981e8803a8ddd70a245d1bf03870f50440e1010b9403a504d0770e9c59c70038d036d9f0e284e202a30124) (_V 13 0xfa9a20eaf775c28904bf540e1c2fab203860f50440e102fab203a20a86f80e5810b9403a51eefe10e400e875038e036d9f0e284e202a30124)))) (_J 34 (_V 13 0x15b4cd412a00ddd70389814ef80e1cbeac803863d41100e10beac803a22a1be00e5842e5003a51341dc0e9c1ac9fc38e0db67c0e2938802a30424) (_J 34 (_V 12 0x40b99444a828f8a10e980a66143896aa2250e1cb7c3303841e880f0e890d55003960c8af00e94ba7ae43900a48dd0e28ea602a30324) (_J 34 (_V 12 0x303d1003a81123110e9806eeb83895b71780e1c7a82203841e880f0e88b38e00396085ca00e94539c8439006db3e0e289c402a30224) (_V 12 0x27281503a803775c0e2487e2e03873d41100e117d59003a259c7000e5842e5003a54c14640e401ac9fc38e0db67c0e2938802a30424))))))))))))))))) (_E _v3 0 (_V 5 0x22701050114010f010d) (_J 17 (_E _v12 0 (_V 6 0x282914180c142011140f010e) (_E _v1 2 (_V 14 0x14152803aac0f4400ea4b38e003a7ddd70a260f90883881671c00e183d411038317d5900e7181e880397042e500e55c86da43a8036d9f0e284e202a30124) (_E _v3 1 (_V 5 0x22b012a0105010f010d) (_E _v13 0 (_V 3 0x22c012b011a) (_J 19 (_Z 17 19) (_E _v2 1 (_V 15 0x2ce3800eb4beac803ac150df00eaf775c2891671c00e1897081038317d5900e6c59c700380042e500e544685243a81678de0e44134ba038e036d9f0e284e202a30124) (_E (_s (_a (_a _v1 _v5) _v10) (_m 2 _v6)) 3 (_V 15 0x1c022d012b806389ba04ad026bb0a012b02d0fac3899aec280e1804d7614049bc713740e04d96840395551dec0e4c0fc49f184910163ccb3123e236a6038d2c91130e2bf7a02a30d24) (_E (_s (_a (_m 2 _v1) (_m 5 _v10)) (_m 2 _v6)) 1 (_V 5 0x52e0d2f080803130528) (_E _v16 2 (_V 16 0x6b426c04ae8f01600eb008b9b5004b00299850e24062eb198488ada8a00e14045cda804a02df0cc0e0e2e6d4039e4780b00e6c322bc039565545b0ea3c3f78038d0a48dd0e28ea602a30324) (_E _v2 2 (_V 17 0x2cb06e012b00a65dfa04b101a516c012c033fe643890150aa40121b4a2d8039f02326ff0120da516c039d01658370126c0532efd04803eb6b00e550c60703930171b8f712a2a29608391336c510e280493e03a30f24) (_E _v3 3 (_V 14 0x53eae03b21ea0880ec7775c2890a7d5c0e145f564039c0f50440e0410b94039504d2e80e4c59e3783910f4dd30e3c83bc7038d036d9f0e284e202a30124) (_E _v2 3 (_V 14 0x8cf6c03b32ce3800ecb775c2891671c00e1883bc7038317d5900e70467b60380042e500e54134ba039311a1490ea059e378391036d9f0e284e202a30124) (_E _v3 4 (_V 14 0x53eae03b41ea0880ecf775c2890a7d5c0e145f564039c0f50440e0410b94039504d2e80e4c59e3783910f4dd30e3c83bc7038d036d9f0e284e202a30124) (_V 13 0x9a5d00ed3775c28904d2e80e183d411038317d5900e7010b94039504d2e80e4c09c42a81678de0e44467b6038d036d9f0e284e202a30124)))))))))))))) (_J 22 (_J 18 (_Z 17 18) (_J 18 (_E _v9 0 (_V 3 0x2290111010c) (_J 34 (_Z 17 34) (_J 34 (_Z 34 39) (_J 34 (_V 5 0x4002a9142201160c14800b) (_J 34 (_V 6 0x1029052201160c140f28080b) (_J 34 (_V 5 0x829012701220110040b) (_J 34 (_V 8 0x60290a0514221a1401120a28060d300b) (_J 34 (_E _v2 0 (_V 14 0x1cf17003aa0107c84412a7775c289607a200e8924cc9038317d5900e70e78b80380042e500e556ea6a43901671c00e360f908838b036d9f0e284e202a30124) (_E _v16 0 (_V 10 0x82b062a0305022204200302021e03010328030d) (_E _v1 2 (_V 14 0x124cc903ac1ea0880ea8041f21104a9ddd70a2581e8803a217d5900e703d4110381042e500e556ea6a43901671c00e360f908838b036d9f0e284e202a30124) (_E _v13 0 (_V 6 0x12c042d0105021a0128010d) (_V 14 0x867d503ac017d4ef012b43775c03895f53bc0e1b82e2b03a2f504400e0efac62039cbea7780e6d0b940039541f2110e4bcc13e039036d9f00e2804e2003a31024))))) (_J 34 (_E _v16 0 (_J 33 (_Z 17 33) (_J 33 (_Z 33 39) (_J 33 (_V 9 0x80a83014d08440802078f0500c4850a00500291) (_J 33 (_V 9 0x102a060504210820041e161401121628020d) (_J 33 (_V 5 0x829012701210110040b) (_J 33 (_V 7 0xa0514211a1401120a283011060d) (_J 33 (_E _v3 1 (_V 14 0x232fcc03ab0107c84412a7775c2891622880e142fab203a248a4900e843d4110383042e500e55161c843902c94480e360f908838b036d9f0e284e202a30124) (_V 15 0x326bffc12ac09ca05404aa0ddd700e24059c7000486beac800e8804e502a04a0f504400e0e72815039e41f2110e590b94003a64e144c0e5007eb34f049036d9f00e2804e2003a31024)) (_E _v6 2 (_E _v12 (-1) (_V 6 0x202b282c141801160c141428) (_V 17 0x9a5d000ea8041f21104a9010e22c012b3775c28939e2e00e149a5d003a14d2e800e803d411038317d5900e721c4580397042e500e54871b243905054a00e360f908838b036d9f0e284e202a30124)) (_V 15 0x8b97ba0eae8037003aa0b43eb0e257b9c003869aec280e88a00dc03a15006e00e831c4dd0383365a100e9806535c604943137f00e4804b897544902c91130e2bf7a02a30d24))))))))) (_E _v10 0 (_V 14 0xc89bf03ab4772740ea7775c2890beac80e182fab203a20f50440e0c0e0824396042e500e540a86f83921eefe10e408ee4e838b036d9f0e284e202a30124) (_V 15 0x107c84412adcb6e203aa03775c0e25671c003862eb4ad0e88e5b71039f3d41100e0c72db8839d01ece60e7042e5003955293cb0e530295803900db67c0e2938802a30424))) (_J 34 (_V 14 0x115d7103a9ddd70a242fab203860beac80e883d411038303623e0e5810b9403950ce9200e500a86f839204d0770ea08aeb8838b036d9f0e284e202a30124) (_J 34 (_V 13 0xddffc40ea7775c28917d5900e883d4110383042e500e54e98029403a1d40e48ab6aa439007ea700e35bbff8838b036d9f0e284e202a30124) (_J 34 (_V 13 0x91bac40ea7775c28917d5900e883d4110383042e500e544d2e8039404d2e80e484c14643900326200e3523758838b036d9f0e284e202a30124) (_V 13 0x1f53440ea7775c28917d5900e883d4110383042e500e54e98029403a1d40e484c146439007ea700e343ea68838b036d9f0e284e202a30124))))))))))))) (_J 18 (_V 12 0x3775c2890f50440e0c5f564039c042e500e54134ba039404d2e80e481341dc3a836b5a20e4493a9e038d036d9f0e284e202a30124) (_V 12 0x3775c2890f50440e0c5f564039c042e500e5439e2e039404d2e80e481341dc3a883e4220e4459c70038d036d9f0e284e202a30124)))) (_J 22 (_Z 17 22) (_E _v9 0 (_V 3 0x2290111010c) (_J 34 (_Z 17 34) (_J 34 (_Z 34 39) (_J 34 (_V 5 0x4002a914220c14010e800b) (_J 34 (_V 6 0x102905220c140f28010e080b) (_J 34 (_V 7 0x102901050222011602140110080b) (_J 34 (_V 8 0x60290a0514220a1620140a28010e300b) (_J 34 (_V 13 0x4ac2440ea7775c2892568400e883d411038317d5900e7059c700396042e500e54825f2439002f4180e3895848838b036d9f0e284e202a30124) (_J 34 (_E _v10 0 (_V 14 0xc89bf03aa4772740ea7775c2890beac80e182fab203a20f50440e0c2a1be0396042e500e547bbf843900623c70e388ee4e838b036d9f0e284e202a30124) (_V 13 0x9ca0540ea80ddd703892fab200e18beac803a23d41100e0ca86f8039610b9400e563b93a03947bbf840e401ac9fc38e0db67c0e2938802a30424)) (_J 34 (_V 14 0x115d7103a9ddd70a242fab203860beac80e883d41103830a86f80e5810b9403a60ce9200e501341dc3a80603fc0e388aeb8838b036d9f0e284e202a30124) (_J 34 (_V 13 0xddffc40ea7775c28917d5900e883d41103831671c00e5810b9403950824d00e50ab6aa439003a1d40e39bbff8838b036d9f0e284e202a30124) (_J 34 (_V 13 0x91bac40ea7775c28917d5900e883d41103831671c00e5810b9403951671c00e504c146439004d2e80e3923758838b036d9f0e284e202a30124) (_V 13 0x1f53440ea7775c28917d5900e883d41103831671c00e5810b9403950824d00e504c146439003a1d40e383ea68838b036d9f0e284e202a30124)))))))))))))))))) 37 ⟨⟨⟨⟨⟨f3.1,⟨f3.2,f4.1⟩⟩,⟨f4.2,⟨f5,f6.1⟩⟩⟩,⟨⟨f6.2,⟨f7,f8⟩⟩,⟨⟨f9,f10⟩,⟨f11.1,f11.2⟩⟩⟩⟩,⟨⟨⟨f13,⟨f14,f19.1⟩⟩,⟨f19.2,⟨f20,f21⟩⟩⟩,⟨⟨f22,⟨f26,f27⟩⟩,⟨⟨f28,f35.1⟩,⟨f35.2,f36.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨f36.2,⟨f37,f38⟩⟩,⟨f39.1,⟨f39.2,f42.1⟩⟩⟩,⟨⟨f42.2,⟨f48,f49⟩⟩,⟨⟨f98,bad⟩,⟨_r0,_r0⟩⟩⟩⟩,⟨⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem Fxg {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=1):
 0  <=  316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((wci 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have floor0:=info.floor.second lev
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)-16:=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f22:0 <= a-1/\0 <= -(a-1):=by clear*-sim;omega
 have f27:0 <= φ+1:=by clear*-floor0;omega
 have f32:0 <= (3*a+1)-(3*a+1)/\0 <= -((3*a+1)-(3*a+1)):=by omega
 have f33:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f34:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f35:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f38:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0 <= φ+(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((wci 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))-3936928):=by clear*-bad64;omega
 exact _go 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (t)) (_L (a)))) (_B 4 (_L (H)) (_B 5 (_L (y)) (_L (i))))) (_B 9 (_B 7 (_L (m)) (_B 8 (_L (τ)) (_L (τ/2)))) (_B 11 (_B 10 (_L (ρ)) (_L (φ))) (_B 12 (_L (((wci 2 τ)))) (_L ((a+y+ρ-2*τ)/2)))))) (_B 13 (_B 6 (_B 3 (_B 1 (_L (_p _v0)) (_B 2 (_L (_p (_s (_n 1) _v0))) (_L (_p (_s (_s (_s (_m 2 _v1) _v2) _v3) _v4))))) (_B 4 (_L (_p (_g (_s (_s (_s (_m 2 _v1) _v2) _v3) _v4)))) (_B 5 (_L (_p _v5)) (_L (_p _v6))))) (_B 9 (_B 7 (_L (_p (_s _v7 (_m 2 _v8)))) (_B 8 (_L (_p (_g (_s _v7 (_m 2 _v8))))) (_L (_p _v3)))) (_B 11 (_B 10 (_L (_p (_s (_s (_a (_m 8 _v2) (_m 20 _v9)) (_m 8 _v7)) (_n 16)))) (_L (_p _v4))) (_B 12 (_L (_p (_s (_n 1) _v4))) (_L (_al (_bo (_p (_g _v7)) (_p (_g _v4))) (_bo (_p (_s _v7 (_n 1))) (_p (_s _v4 (_n 1)))))))))) (_B 20 (_B 16 (_B 14 (_L (_p (_s _v2 (_n 1)))) (_B 15 (_L (_p (_g (_s _v2 (_n 1))))) (_L (_p (_a _v10 (_n 1)))))) (_B 18 (_B 17 (_L (_al (_p (_g _v7)) (_al (_p (_s (_g _v1) (_n 1))) (_al (_p (_s (_s (_s (_n 1) _v2) _v9) (_m 6 _v7))) (_al (_p (_s (_g (_a (_a (_a (_m 4 _v2) (_m 3 _v4)) (_m 4 _v9)) (_n 1))) (_n 1))) (_al (_p (_s (_g (_s (_a _v1 (_m 4 _v7)) _v4)) (_n 1))) (_al (_p (_s (_g (_a (_s (_a _v1 (_m 4 _v7)) _v4) (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))) (_n 1))) (_al (_p (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7))) (_al (_p (_s (_a (_a (_a (_m 2 _v10) (_m 2 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))) (_m 2 _v1)) (_n 3)) (_a (_m 3 _v2) (_n 1)))) (_al (_p (_s (_a (_a (_a (_m 2 _v10) (_m 2 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))) (_m 2 _v1)) (_n 3)) (_a (_a (_a (_m 4 _v2) (_m 3 _v4)) (_m 4 _v9)) (_n 1)))) (_al (_p (_s (_a (_a (_a _v10 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7))) _v1) (_n 1)) (_s (_a _v1 (_m 4 _v7)) _v4))) (_al (_p (_s (_a (_a (_a _v10 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7))) _v1) (_n 1)) (_a (_s (_a _v1 (_m 4 _v7)) _v4) (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7))))) (_p (_a _v10 (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))))))))))))))) (_L (_p _v11))) (_B 19 (_L (_p (_s (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)) (_m 2 _v12)))) (_L (_p (_s (_m 2 _v12) (_s (_a (_a _v2 _v4) _v9) (_m 2 _v7)))))))) (_B 23 (_B 21 (_L (_p (_s (_g (_n 1)) (_s (_s (_a (_a (_a (_a (_s (_a (_a (_m 316136 (_s (_a (_m 8 _v2) (_m 20 _v9)) (_m 8 _v7))) (_m 1470912 _v3)) (_m 315511 _v4)) (_m 1472734 _v7)) (_m 5000 _v11)) (_m 1562000 _v10)) (_m 56791 _v5)) (_m 224671 _v6)) (_m 1003588 _v0)) (_n 3936928))))) (_B 22 (_L _0) (_L _0))) (_B 25 (_B 24 (_L _0) (_L _0)) (_B 26 (_L _0) (_L _0)))))) (_E _v1 0 (_V 5 0x2150102010d010a0108) (_J 12 (_V 12 0xb38e00395ddd70a1059c7003830f50440e045f564038f1671c00e384685243961678de0e30134ba0389036d9f0e144e202910114) (_E _v8 0 (_V 3 0x217010c0107) (_J 16 (_Z 12 16) (_J 16 (_Z 16 21) (_J 16 (_V 5 0x40029714100c0d01098006) (_J 16 (_V 6 0x101705100c0d0f1601090806) (_J 16 (_V 5 0x81701150110010b0406) (_J 16 (_V 6 0x6017141514100c0d01093006) (_J 16 (_V 12 0x41f2110497ddd70a103d4110381607a200e405f564038f39e2e00e396ea6a438b1671c00e220f9088386036d9f0e144e202910114) (_J 16 (_E _v3 0 (_E _v12 (-1) (_E _v9 1 (_V 5 0x141a1017080e01090806) (_V 12 0x272815039a03775c0e10beac803833d41100e04beac8039064c9080e35eefe1038b06b27f0e24a86f803880db67c0e1538802910414)) (_V 13 0xc0f4400e64041f2110497ddd70a103d411038117d5900e3ce78b8038e5ba9a90e2c59c700388607a200e4a0f9088386036d9f0e144e202910114)) (_E _v1 1 (_V 5 0x21901180102010d0116) (_E _v12 (-1) (_V 13 0x13940a8126805437c004990ddd700e10059c7000483f504400e06fab2003904e144c0e3407eb34f048b41f2110e2672815039336d9f00e1404e2003911014) (_V 14 0x303d10039a2ce3800e64041f2110497ddd70a1059c7003830f50440e045f564038f5054a00e39c86da438b607a200e4a0f9088386036d9f0e144e202910114)))) (_J 16 (_V 13 0x4575c40e5f775c2840beac80e0c3d41103810beac80e400988a038d04d0770e58180ff03890a86f80e208aeb88386036d9f0e144e202910114) (_J 16 (_V 12 0x377ff10397ddd70a103d411038117d5900e403933c038e2adaa90e2c0e87503891671c00e21bbff88386036d9f0e144e202910114) (_J 16 (_V 11 0x91bac40e5f775c2840f50440e045f56403901305190e2c134ba03891671c00e21237588386036d9f0e144e202910114) (_E _v12 (-1) (_E _v9 1 (_V 5 0x14191017080e01090806) (_V 11 0x9ca0540e640ddd703843d41100e057d59003900572c80e3530519038b06b27f0e25671c003880db67c0e1538802910414)) (_V 13 0xc0f4400e60041f2110497ddd70a103d411038117d5900e3ce78b8038e5ba9a90e2c59c700388607a200e4a0f9088386036d9f0e144e202910114)))))))))))))))) 21 ⟨⟨⟨⟨f4.1,⟨f4.2,f6.1⟩⟩,⟨f6.2,⟨f9,f10⟩⟩⟩,⟨⟨f11.1,⟨f11.2,f13⟩⟩,⟨⟨f14,f19.1⟩,⟨f19.2,f20⟩⟩⟩⟩,⟨⟨⟨f22.1,⟨f22.2,f27⟩⟩,⟨⟨f38,f98⟩,⟨f113.1,f113.2⟩⟩⟩,⟨⟨bad,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem FfJ {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(2:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:j=1):
 0  <=  316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((wci 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have floor0:=info.floor.second lev
 have ze:=info.floor.firstEven (by omega)
 unfold zz at ze
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= τ-2*(τ/2)/\0 <= -(τ-2*(τ/2)):=by clear*-dv;omega
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0 <= (wci 2 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 2 τ)-τ+2:=by unfold wci ucQ;split_ifs<;>omega
 have f19:0 <= y/\0 <= 1-y:=by clear*-yl yh;omega
 have f20:0 <= -τ\/0 <= -y:=by clear*-yu;omega
 have f22:0 <= (8*a+20*ρ-8*τ)-a+3*y\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H:=by clear*-pol;omega
 have f24:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-1\/0 <= -(a%2)\/0 <= -ρ-2/\0 <= 3*a-8*τ:=by clear*-pos d;omega
 have f28:0 <= τ-(2)\/0 <= (0)-τ\/0 <= (8*a+20*ρ-8*τ)-(5)\/0 <= (3)-(8*a+20*ρ-8*τ)\/0 <= H-1:=by clear*-e1 mh;omega
 have f30:0 <= (8*a+20*ρ-8*τ)-1\/0 <= τ-1\/0 <= -a:=by have hn70:=s.ht;clear*-d e0 hn70;omega
 have f31:0 <= (8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0 <= (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0 <= (8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-ext0;omega
 have f33:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= -((a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)):=by clear*-ze;omega
 have f34:0 <= (t)-2*(t/2)/\0 <= 1-(t)+2*(t/2):=by omega
 have f35:0 <= φ+t-2*(t/2):=by clear*-floor0;omega
 have f36:0 <= φ+1:=by clear*-floor0;omega
 have f37:0 <= ((a+y+ρ-2*τ)+t)-2*((a+y+ρ-2*τ+t)/2)/\0 <= 1-((a+y+ρ-2*τ)+t)+2*((a+y+ρ-2*τ+t)/2):=by omega
 have f41:0 <= (3*a+1)-(3*a+1)/\0 <= -((3*a+1)-(3*a+1)):=by omega
 have f42:0 <= (4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)/\0 <= -((4*a+3*y+4*ρ+1)-(4*a+3*y+4*ρ+1)):=by omega
 have f43:0 <= (t+4*τ-y)-(t+4*τ-y)/\0 <= -((t+4*τ-y)-(t+4*τ-y)):=by omega
 have f44:0 <= (t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))/\0 <= -((t+4*τ-y+(a+y+ρ-2*τ))-(t+4*τ-y+(a+y+ρ-2*τ))):=by omega
 have f47:0 <= -τ\/0 <= -t-1\/0 <= 1-a-ρ-6*τ\/0 <= -(4*a+3*y+4*ρ+1)-1\/0 <= -(t+4*τ-y)-1\/0 <= -(t+4*τ-y+(a+y+ρ-2*τ))-1\/0 <= (a+y+ρ-2*τ)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(3*a+1)\/0 <= 2*φ+2*(a+y+ρ-2*τ)+2*t+3-(4*a+3*y+4*ρ+1)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y)\/0 <= φ+(a+y+ρ-2*τ)+t+1-(t+4*τ-y+(a+y+ρ-2*τ))\/0 <= φ+(a+y+ρ-2*τ):=by
  clear*-info lev ha;by_cases eq:uiu a ρ τ y t
  ·have law:=(info.law eq).second lev
   simp only[zz,wd1,wfi,ufA] at law
   omega
  unfold uiu ufA at eq
  omega
 have f98:0 <= (wci 2 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f110:0 <= τ-2*(τ/2)/\0 <= 2*(τ/2)-τ:=by clear*-dv;omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f113:0 <= (a+y+ρ-2*τ)-2*((a+y+ρ-2*τ)/2)/\0 <= 2*((a+y+ρ-2*τ)/2)-(a+y+ρ-2*τ):=by have xx:=info.floor.firstEven (by omega);unfold zz at xx;clear*-xx;omega
 have f104:0 <= 3-τ\/0 <= τ-5\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f108:0 <= 7-τ\/0 <= τ-9\/0 <= (wci 2 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(316136*((8*a+20*ρ-8*τ))+1470912*(H)+315511*(y)-1472734*(τ)+5000*((wci 2 τ))+1562000*(φ)+56791*(i)+224671*(m)-1003588*((a%2))+0):=by clear*-bad64;omega
 obtain hh0|hh0:=lt_or_ge φ 0
 ·obtain hh1|hh1:=lt_or_ge (t/2) 0
  ·linarith only[f13,f19,f34,f6,f7,hh1]
  ·obtain f30|f30|f30:=f30
   ·obtain hh3|hh3:=lt_or_ge ((a+y+ρ-2*τ)/2) 1
    ·obtain hh4|hh4:=lt_or_ge (2*a+5*ρ-2*τ) 2
     ·obtain hh5|hh5:=lt_or_ge τ 1
      ·linarith only[f19,f30,f33,f7,hh3,hh5]
      ·obtain f20|f20:=f20
       ·linarith only[f20,hh5]
       ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
        ·linarith only[f47,hh5]
        ·linarith only[f13,f19,f47,f6,f7]
        ·linarith only[bad,f98,f10,f20,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·linarith only[bad,f98,f10,f19,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·linarith only[f20,f35,f47,hh0,hh1,hh5]
        ·linarith only[bad,f98,f10,f20,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·obtain f22|f22:=f22
         ·obtain f31|f31|f31:=f31
          ·obtain hh10|hh10:=lt_or_ge (τ/2) 1
           ·linarith only[f11,hh10,hh5]
           ·linarith only[f11,f20,f22,f47,hh10,hh4]
          ·linarith only[bad,f98,f10,f13,f20,f31,f36,f4,f47,f9,hh5]
          ·linarith only[bad,f98,f10,f13,f20,f31,f36,f4,f47,f9,hh5]
         ·obtain hh9|hh9:=lt_or_ge (τ/2) 1
          ·linarith only[f11,hh5,hh9]
          ·linarith only[bad,f98,f10,f11,f20,f22,f36,f4,f47,f9,hh4,hh9]
        ·linarith only[bad,f98,f10,f20,f30,f35,f47,f5,f6,f9,hh0,hh1,hh5]
        ·linarith only[bad,f98,f10,f19,f30,f4,f47,f5,f6,f9,hh0,hh5]
        ·linarith only[f20,f33,f47,hh0,hh3,hh5]
        ·linarith only[f20,f47,hh0,hh5]
        ·linarith only[f33,f47,hh0,hh3]
     ·obtain f20|f20:=f20
      ·linarith only[f19,f20,f30,f33,f7,hh3]
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[f19,f30,f33,f47,f7,hh3]
       ·linarith only[f13,f19,f47,f6,f7]
       ·linarith only[bad,f98,f10,f13,f19,f35,f36,f4,f47,f6,f9,hh1,hh4]
       ·linarith only[bad,f98,f10,f19,f35,f4,f47,f5,f6,f9,hh0,hh1,hh4]
       ·linarith only[bad,f98,f10,f13,f20,f35,f36,f4,f47,f9,hh1,hh4]
       ·linarith only[bad,f98,f10,f13,f20,f35,f36,f4,f47,f6,f9,hh1,hh4]
       ·obtain hh7|hh7:=lt_or_ge (τ/2) 1
        ·linarith only[f11,f19,f30,f33,f7,hh3,hh7]
        ·obtain f31|f31|f31:=f31
         ·obtain hh9|hh9:=lt_or_ge t 3
          ·obtain hh10|hh10:=lt_or_ge (a/2) 2
           ·linarith only[bad,f98,f10,f11,f13,f20,f3,f36,f4,f47,f9,hh10,hh7]
           ·linarith only[bad,f98,f10,f11,f13,f20,f3,f36,f47,f6,f9,hh10,hh7,hh9]
          ·linarith only[bad,f98,f10,f11,f20,f31,f36,f4,f47,f6,f9,hh7,hh9]
         ·linarith only[bad,f98,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh7]
         ·linarith only[bad,f98,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh7]
       ·linarith only[bad,f98,f10,f13,f20,f35,f4,f47,f6,f9,hh0,hh1,hh4]
       ·linarith only[bad,f98,f10,f13,f19,f35,f36,f4,f47,f6,f9,hh1,hh4]
       ·linarith only[bad,f98,f10,f20,f33,f35,f4,f47,f6,f9,hh0,hh1,hh3,hh4]
       ·linarith only[bad,f98,f10,f20,f33,f35,f4,f47,f6,f9,hh0,hh1,hh3,hh4]
       ·linarith only[f33,f47,hh0,hh3]
    ·obtain hh4|hh4:=lt_or_ge (2*a+5*ρ-2*τ) 2
     ·obtain hh5|hh5:=lt_or_ge t 2
      ·linarith only[bad,f98,f10,f13,f19,f33,f36,f4,f6,f8,f9,hh3,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[f34,hh5,hh6]
       ·obtain f31|f31|f31:=f31
        ·linarith only[bad,f98,f10,f30,f31,f33,f35,f36,f4,f6,f7,f9,hh3,hh6]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·linarith only[f30,hh8]
         ·obtain hh9|hh9:=lt_or_ge ρ (-1)
          ·obtain hh10|hh10:=lt_or_ge a 6
           ·linarith only[f30,f8,hh10,hh9]
           ·obtain hh11|hh11:=lt_or_ge (a+y+ρ-2*τ) 5
            ·linarith only[f13,f31,f8,hh10,hh11,hh4]
            ·obtain hh12|hh12:=lt_or_ge ((a+y+ρ-2*τ)/2) 3
             ·linarith only[f13,f31,f33,f8,hh10,hh12,hh4]
             ·linarith only[f13,f19,f31,f33,f8,hh12,hh4]
          ·linarith only[bad,f98,f10,f19,f31,f35,f4,f6,f9,hh0,hh4,hh6,hh9]
        ·linarith only[bad,f98,f10,f13,f19,f31,f35,f4,f6,f8,f9,hh0,hh6]
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain hh6|hh6:=lt_or_ge a 4
       ·linarith only[f8,hh4,hh5,hh6]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·linarith only[f3,f4,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge t 3
         ·linarith only[bad,f98,f10,f13,f19,f3,f36,f6,f9,hh4,hh5,hh7,hh8]
         ·obtain hh9|hh9:=lt_or_ge (a/2) 3
          ·obtain f20|f20:=f20
           ·linarith only[bad,f98,f10,f13,f20,f3,f36,f4,f6,f9,hh4,hh8,hh9]
           ·linarith only[bad,f98,f10,f20,f3,f33,f36,f4,f6,f9,hh3,hh4,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge t 4
           ·obtain f31|f31|f31:=f31
            ·linarith only[bad,f98,f10,f19,f3,f31,f36,f6,f9,hh10,hh5,hh6,hh9]
            ·linarith only[bad,f98,f10,f13,f19,f3,f31,f36,f6,f9,hh10,hh4,hh9]
            ·linarith only[bad,f98,f10,f13,f19,f3,f31,f36,f6,f9,hh10,hh4,hh9]
           ·obtain hh11|hh11:=lt_or_ge (a/2) 4
            ·obtain f20|f20:=f20
             ·linarith only[bad,f98,f10,f13,f20,f3,f36,f4,f6,f9,hh10,hh11,hh4]
             ·obtain f31|f31|f31:=f31
              ·first | linarith only[bad,f98,f10,f19,f3,f30,f31,f36,f4,f9,hh5,hh9] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
              ·linarith only[bad,f98,f10,f20,f3,f31,f36,f4,f6,f9,hh10,hh11,hh4]
              ·linarith only[bad,f98,f10,f20,f3,f31,f36,f4,f6,f9,hh10,hh11,hh4]
            ·obtain f22|f22:=f22
             ·obtain f20|f20:=f20
              ·linarith only[bad,f98,f10,f13,f20,f22,f3,f36,f4,f9,hh11,hh4]
              ·obtain f31|f31|f31:=f31
               ·first | linarith only[bad,f98,f10,f19,f3,f30,f31,f36,f4,f9,hh11,hh5] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
               ·linarith only[bad,f98,f10,f13,f20,f22,f3,f31,f36,f4,f9,hh11]
               ·linarith only[bad,f98,f10,f13,f20,f22,f3,f31,f36,f4,f9,hh11]
             ·first | linarith only[bad,f98,f10,f19,f22,f3,f30,f36,f4,f9,hh11,hh5] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
      ·linarith only[bad,f98,f10,f13,f19,f33,f36,f4,f8,f9,hh3,hh5]
   ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
    ·linarith only[f30,f47]
    ·linarith only[f13,f19,f47,f6,f7]
    ·linarith only[f14,f30,f47,f7]
    ·linarith only[f14,f19,f30,f47,f7]
    ·linarith only[f13,f19,f30,f47,f6,f7]
    ·linarith only[f14,f30,f35,f47,f7,hh0,hh1]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain hh5|hh5:=lt_or_ge (τ/2) 1
      ·linarith only[f11,f30,hh5]
      ·obtain hh6|hh6:=lt_or_ge (t/2) 1
       ·linarith only[bad,f98,f10,f11,f13,f20,f34,f36,f4,f47,f6,f9,hh5,hh6]
       ·obtain f22|f22:=f22
        ·obtain f31|f31|f31:=f31
         ·linarith only[bad,f98,f10,f11,f20,f31,f35,f36,f4,f47,f6,f9,hh5,hh6]
         ·linarith only[bad,f98,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh5]
         ·linarith only[bad,f98,f10,f11,f13,f20,f31,f36,f4,f47,f9,hh5]
        ·linarith only[bad,f98,f10,f11,f20,f22,f35,f36,f4,f47,f6,f9,hh5,hh6]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·linarith only[bad,f98,f10,f14,f20,f30,f4,f47,f6,f7,f9,hh0]
    ·linarith only[bad,f98,f10,f14,f19,f30,f4,f47,f6,f7,f9,hh0]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f36,f4,f47,f9]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f36,f4,f47,f9]
    ·linarith only[f19,f30,f47,hh0]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f36,f4,f47,f9]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f36,f4,f47,f9]
   ·obtain f20|f20:=f20
    ·linarith only[bad,f98,f10,f14,f19,f20,f30,f35,f5,f6,f9,hh0,hh1]
    ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[f13,f19,f47,f6,f7]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f19,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
     ·linarith only[bad,f98,f10,f14,f20,f30,f35,f47,f5,f6,f9,hh0,hh1]
 ·obtain f22|f22:=f22
  ·obtain f30|f30|f30:=f30
   ·obtain hh3|hh3:=lt_or_ge a 1
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[bad,f98,f10,f13,f19,f30,f47,f5,f9,hh0,hh3]
       ·linarith only[f13,f19,f47,f6,f7]
       ·linarith only[f19,f30,f33,f47,f7,hh5]
       ·linarith only[f19,f30,f33,f47,f7,hh5]
       ·linarith only[f13,f19,f30,f33,f47,f6,f7,hh5]
       ·linarith only[f13,f19,f30,f33,f47,f6,f7,hh5]
       ·linarith only[f47,hh4]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f30,f5,f9,hh0,hh3]
        ·first
         | (clear*-bad f98 ha ht mn hn tt0 mh yl yh yu dv d mi hh0 hh3 hh4 hh5 f20 f30 f47 ze;omega)
         | linarith only[bad,f98,f8,f9,f10,f11,f19,f20,f30,f47,ze,hh0,hh3,hh4,hh5]
         | (clear*-bad f98 ha ht mn hn tt0 mh yl yh yu dv d mi hh0 hh3 hh4 hh5 f20 f30 f47 ze
            obtain hτ|hτ:=lt_or_ge (τ/2) 3<;>omega)
       ·linarith only[bad,f98,f10,f13,f19,f30,f33,f47,f5,f6,f7,f9,hh5]
       ·linarith only[bad,f98,f10,f13,f19,f30,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f98,f10,f13,f19,f30,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f98,f10,f13,f19,f30,f33,f47,f5,f9,hh3,hh5]
      ·linarith only[f33,hh4,hh5]
     ·obtain f20|f20:=f20
      ·linarith only[bad,f98,f10,f13,f19,f20,f30,f5,f9,hh0,hh3]
      ·linarith only[bad,f98,f10,f13,f20,f30,f5,f9,hh0,hh3,hh4]
    ·obtain hh4|hh4:=lt_or_ge t 1
     ·linarith only[f13,f19,f6,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       ·obtain hh7|hh7:=lt_or_ge (a%2) 1
        ·obtain f20|f20:=f20
         ·linarith only[bad,f98,f10,f13,f19,f20,f30,f9,hh0,hh7]
         ·obtain f31|f31|f31:=f31
          ·linarith only[bad,f98,f10,f13,f19,f22,f31,f9,hh0,hh5,hh7]
          ·linarith only[bad,f98,f10,f13,f20,f22,f31,f9,hh0,hh5,hh7]
          ·linarith only[bad,f98,f10,f13,f20,f22,f31,f9,hh0,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge y 1
         ·obtain hh9|hh9:=lt_or_ge t 2
          ·linarith only[f13,f19,f30,f6,f8,hh5,hh9]
          ·obtain f31|f31|f31:=f31
           ·first | linarith only[bad,f98,f10,f19,f30,f31,f4,f9,hh0,hh3,hh5] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
           ·linarith only[bad,f98,f10,f13,f22,f31,f4,f6,f9,hh0,hh8,hh9]
           ·linarith only[bad,f98,f10,f13,f22,f31,f4,f6,f9,hh0,hh8,hh9]
         ·obtain hh9|hh9:=lt_or_ge (t/2) 1
          ·linarith only[f13,f30,f34,f6,f8,hh5,hh8,hh9]
          ·obtain hh10|hh10:=lt_or_ge ((a+y+ρ-2*τ)/2) 2
           ·obtain f20|f20:=f20
            ·linarith only[f20,f30,f33,hh10,hh5,hh8]
            ·linarith only[f20,hh8]
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 1
            ·linarith only[f19,f22,f33,f8,hh10,hh11]
            ·obtain f20|f20:=f20
             ·linarith only[bad,f98,f10,f13,f20,f4,f9,hh0,hh11,hh8]
             ·linarith only[f20,hh8]
       ·linarith only[f12,hh5,hh6]
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[bad,f98,f10,f13,f19,f4,f47,f9,hh0,hh3,hh5]
       ·linarith only[f47,hh4]
       ·linarith only[bad,f98,f10,f13,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·linarith only[f19,f47,hh3,hh5]
       ·linarith only[bad,f98,f10,f13,f19,f4,f47,f6,f9,hh0,hh3,hh5]
       ·linarith only[bad,f98,f10,f13,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·linarith only[bad,f98,f10,f13,f20,f4,f47,f6,f9,hh0,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·linarith only[f30,hh8]
         ·linarith only[bad,f98,f10,f20,f4,f47,f6,f9,hh3,hh4,hh5,hh8]
       ·linarith only[bad,f98,f10,f13,f30,f4,f47,f6,f9,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·linarith only[bad,f98,f10,f20,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·linarith only[bad,f98,f10,f20,f4,f47,f6,f9,hh0,hh3,hh4,hh5]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f9,hh0,hh3,hh5]
        ·obtain f31|f31|f31:=f31
         ·linarith only[bad,f98,f10,f13,f20,f31,f4,f47,f6,f9,hh4,hh5]
         ·linarith only[bad,f98,f10,f13,f20,f31,f4,f47,f6,f9,hh4,hh5]
         ·linarith only[bad,f98,f10,f13,f20,f31,f4,f47,f6,f9,hh4,hh5]
   ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
    ·linarith only[f30,f47]
    ·linarith only[f13,f19,f47,f6,f7]
    ·linarith only[f14,f30,f47,f7]
    ·linarith only[f14,f19,f30,f47,f7]
    ·linarith only[f13,f19,f30,f47,f6,f7]
    ·linarith only[f13,f14,f19,f30,f47,f6,f7]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
    ·obtain hh4|hh4:=lt_or_ge (τ/2) 1
     ·linarith only[f11,f30,hh4]
     ·obtain f20|f20:=f20
      ·linarith only[f20,f30]
      ·linarith only[bad,f98,f10,f11,f13,f14,f20,f4,f47,f5,f6,f9,hh4]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·linarith only[bad,f98,f10,f13,f20,f22,f30,f4,f47,f5,f6,f9]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f98,f10,f13,f20,f22,f30,f31,f4,f47,f9]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f9,hh0]
    ·linarith only[bad,f98,f10,f13,f14,f19,f30,f4,f47,f9]
    ·obtain f20|f20:=f20
     ·linarith only[f20,f30]
     ·obtain f31|f31|f31:=f31
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f47,f5,f9]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f5,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f31,f4,f5,f9,hh0]
   ·obtain hh3|hh3:=lt_or_ge (t+4*τ-y) 1
    ·linarith only[bad,f98,f10,f13,f14,f19,f30,f5,f6,f9,hh0,hh3]
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain hh5|hh5:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
      ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
       ·linarith only[bad,f98,f10,f13,f14,f19,f30,f47,f5,f9,hh0]
       ·linarith only[f13,f19,f47,f6,f7]
       ·linarith only[f14,f19,f33,f47,f7,hh5]
       ·linarith only[f14,f19,f33,f47,f7,hh5]
       ·linarith only[f47,hh3]
       ·linarith only[f13,f14,f19,f33,f47,f6,f7,hh5]
       ·linarith only[f47,hh4]
       ·obtain hh7|hh7:=lt_or_ge ρ 1
        ·linarith only[bad,f98,f10,f13,f14,f19,f30,f5,f9,hh0,hh7]
        ·obtain f20|f20:=f20
         ·linarith only[bad,f98,f10,f13,f19,f20,f4,f7,f9,hh0,hh7]
         ·linarith only[bad,f98,f10,f13,f14,f20,f47,f5,f6,f7,f9,hh7]
       ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f6,f7,f9,hh5]
       ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh5]
       ·linarith only[bad,f98,f10,f13,f14,f19,f30,f33,f47,f5,f9,hh5]
      ·linarith only[f33,hh4,hh5]
     ·obtain f20|f20:=f20
      ·linarith only[bad,f98,f10,f13,f14,f19,f20,f30,f5,f9,hh0]
      ·linarith only[bad,f98,f10,f13,f20,f30,f5,f6,f9,hh0,hh3,hh4]
  ·obtain hh2|hh2:=lt_or_ge (t+4*τ-y) 1
   ·linarith only[bad,f98,f10,f13,f14,f19,f22,f5,f6,f9,hh0,hh2]
   ·obtain hh3|hh3:=lt_or_ge (a+y+ρ-2*τ) 0
    ·obtain hh4|hh4:=lt_or_ge ((a+y+ρ-2*τ)/2) 0
     ·obtain f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47|f47:=f47
      ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f9,hh0,hh4]
      ·linarith only[f13,f19,f47,f6,f7]
      ·linarith only[f14,f19,f33,f47,f7,hh4]
      ·linarith only[f14,f19,f33,f47,f7,hh4]
      ·linarith only[f47,hh2]
      ·linarith only[f13,f14,f19,f33,f47,f6,f7,hh4]
      ·linarith only[f47,hh3]
      ·obtain hh6|hh6:=lt_or_ge ρ 1
       ·linarith only[bad,f98,f10,f14,f19,f22,f33,f4,f47,f6,f9,hh4,hh6]
       ·obtain f20|f20:=f20
        ·linarith only[bad,f98,f10,f13,f19,f20,f4,f7,f9,hh0,hh6]
        ·linarith only[bad,f98,f10,f13,f14,f20,f47,f5,f6,f7,f9,hh6]
      ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f6,f7,f9,hh4]
      ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh4]
      ·linarith only[bad,f98,f10,f13,f14,f19,f33,f47,f5,f7,f9,hh4]
      ·linarith only[bad,f98,f10,f13,f19,f22,f33,f4,f47,f5,f9,hh4]
     ·linarith only[f33,hh3,hh4]
    ·obtain f20|f20:=f20
     ·linarith only[bad,f98,f10,f13,f14,f19,f20,f22,f5,f9,hh0]
     ·obtain f30|f30|f30:=f30
      ·obtain hh6|hh6:=lt_or_ge a 1
       ·linarith only[bad,f98,f10,f13,f20,f5,f6,f9,hh0,hh2,hh3,hh6]
       ·obtain f28|f28|f28|f28|f28:=f28
        ·linarith only[bad,f98,f10,f13,f20,f22,f28,f4,f9,hh0,hh3]
        ·linarith only[bad,f98,f10,f13,f19,f22,f28,f4,f9,hh0,hh6]
        ·obtain hh8|hh8:=lt_or_ge t 1
         ·linarith only[f13,f19,f6,hh6,hh8]
         ·linarith only[bad,f98,f10,f20,f22,f28,f4,f6,f9,hh0,hh3,hh8]
        ·obtain hh8|hh8:=lt_or_ge (t+4*τ-y) 2
         ·linarith only[bad,f98,f10,f19,f22,f28,f4,f6,f9,hh0,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge t 1
          ·linarith only[f13,f19,f6,hh6,hh9]
          ·obtain hh10|hh10:=lt_or_ge τ 1
           ·linarith only[bad,f98,f10,f20,f22,f30,f4,f6,f9,hh0,hh10,hh9]
           ·linarith only[bad,f98,f10,f20,f22,f28,f4,f9,hh0,hh10,hh3]
        ·linarith only[bad,f98,f10,f20,f22,f28,f30,f4,f9,hh0,hh3]
      ·linarith only[bad,f98,f10,f13,f20,f22,f30,f4,f9,hh0,hh3]
      ·linarith only[bad,f98,f10,f13,f20,f30,f5,f6,f9,hh0,hh2,hh3]
theorem qgB {j:ℕ} (lev:j=1):
 zj9 ⟨316136,1470912,0,315511,-1472734,5000,1562000⟩ whz 2 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=Vft s div info lev
  norm_num [whz,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=FMV s div info lev
  norm_num [whz,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=VdI s div info lev
  by_cases ap:(1:ℤ) <= a<;>norm_num [whz,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢<;>linarith only[v]
 ·have v:=Fxg s div info lev
  norm_num [whz,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=FfJ s div info lev
  norm_num [whz,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
def wgy:Rate:=⟨6291243,3014490,3936928,979588,56791,271000,224671⟩
private theorem qso {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 0 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:True):
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((wci 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+6291243:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol⟩:=s.z rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= (τ)-2*(τ/2)/\0 <= 1-(τ)+2*(τ/2):=by omega
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by omega
 have f13:0 <= H+1:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)+12:=by clear*-d;omega
 have f15:0 <= (wci 1 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 1 τ)-τ+1:=by unfold wci ucQ;split_ifs<;>omega
 have f18:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f19:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+16\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+13\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+20:=by clear*-hp;omega
 have f21:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+13:=by clear*-pol;omega
 have f22:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-a\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(16):=by clear*-pol;omega
 have f98:0 <= (wci 1 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f102:0 <= 1-τ\/0 <= τ-3\/0 <= (wci 1 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((wci 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+6291243):=by clear*-bad64;omega
 obtain f19|f19:=f19
 ·linarith only[bad,f10,f13,f14,f15,f19,f4,f9]
 ·obtain hh1|hh1:=lt_or_ge ρ 0
  ·obtain f22|f22|f22:=f22
   ·linarith only[f19,f22]
   ·linarith only[bad,f10,f13,f15,f16,f18,f22,f4,f9,hh1]
   ·first | linarith only[bad,f10,f14,f15,f18,f19,f22,f4,f9,hh1] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
  ·rcases f102 with u|u|u<;>linarith only[bad,f10,f13,f14,f15,f16,f18,f4,f5,f7,f9,hh1,f19,u]
private theorem qxc {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 1 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:True):
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((wci 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+3014490:=by
 have ha:=s.ha
 have ht:=s.ht
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.low (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,first,tr⟩:=s.o rfl
 have hp (h:0<τ):=s.uv5 (by decide) h
 norm_num [ubQ.uhx,ubQ.ufX] at hp
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f8:0 <= τ:=by clear*-ht;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= (τ)-2*(τ/2)/\0 <= 1-(τ)+2*(τ/2):=by omega
 have f13:0 <= H+1:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)+8:=by clear*-d;omega
 have f15:0 <= (wci 1 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 1 τ)-τ+1:=by unfold wci ucQ;split_ifs<;>omega
 have f17:0 <= 1-τ\/0 <= τ-3\/0 <= (wci 1 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f18:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f19:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+12\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+11\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+15:=by clear*-hp;omega
 have f21:0 <= τ-1\/0 <= (8*a+20*ρ-8*τ)-a+11:=by clear*-pol;omega
 have f22:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-a\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(12):=by clear*-pol;omega
 have f25:0 <= (8*a+20*ρ-8*τ)+7\/0 <= H-a-1/\0 <= τ-1:=by clear*-d pos;omega
 have f26:0 <= (8*a+20*ρ-8*τ)-(-3)\/0 <= (-5)-(8*a+20*ρ-8*τ)\/0 <= τ-(1)\/0 <= (-1)-τ\/0 <= a-(8)\/0 <= (6)-a\/0 <= H-5:=by clear*-first;omega
 have f98:0 <= (wci 1 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f102:0 <= 1-τ\/0 <= τ-3\/0 <= (wci 1 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((wci 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+3014490):=by clear*-bad64;omega
 obtain f19|f19:=f19
 ·obtain f25|f25:=f25
  ·obtain hh2|hh2:=lt_or_ge H 0
   ·obtain hh3|hh3:=lt_or_ge t 0
    ·linarith only[f13,f18,f6,f7,hh3]
    ·obtain hh4|hh4:=lt_or_ge (a/2) 1
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·linarith only[f25,f3,f4,f8,hh4,hh5]
      ·linarith only[bad,f10,f13,f15,f19,f4,f7,f9,hh5]
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·linarith only[f13,f18,f3,f4,f6,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge (a/2) 2
       ·obtain hh7|hh7:=lt_or_ge (2*a+5*ρ-2*τ) 0
        ·obtain hh8|hh8:=lt_or_ge ρ (-1)
         ·linarith only[f25,f3,f4,f8,hh6,hh8]
         ·linarith only[bad,f10,f13,f15,f19,f3,f4,f9,hh4,hh8]
        ·linarith only[bad,f10,f13,f15,f19,f4,f9,hh7]
       ·obtain hh7|hh7:=lt_or_ge t 2
        ·linarith only[f13,f18,f3,f4,f6,hh6,hh7]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 3
         ·obtain hh9|hh9:=lt_or_ge (2*a+5*ρ-2*τ) 0
          ·obtain hh10|hh10:=lt_or_ge ρ (-2)
           ·linarith only[f25,f3,f4,f8,hh10,hh8]
           ·linarith only[bad,f10,f15,f19,f3,f6,f9,hh10,hh2,hh6,hh7]
          ·linarith only[bad,f10,f13,f15,f19,f4,f9,hh9]
         ·obtain hh9|hh9:=lt_or_ge t 3
          ·linarith only[f13,f18,f3,f4,f6,hh8,hh9]
          ·obtain f21|f21:=f21
           ·linarith only[f19,f21]
           ·obtain hh11|hh11:=lt_or_ge (2*a+5*ρ-2*τ) 0
            ·obtain f26|f26|f26|f26|f26|f26|f26:=f26
             ·linarith only[f26,hh11]
             ·linarith only[f19,f21,f26,f6,hh2,hh9]
             ·linarith only[f19,f26]
             ·linarith only[f26,f8]
             ·linarith only[f21,f26,hh11]
             ·linarith only[f19,f26,f6,hh2,hh9]
             ·linarith only[f26,hh2]
            ·linarith only[bad,f10,f13,f15,f19,f4,f9,hh11]
   ·obtain hh3|hh3:=lt_or_ge t 1
    ·linarith only[bad,f10,f15,f18,f19,f25,f5,f6,f9,hh2,hh3]
    ·obtain hh4|hh4:=lt_or_ge (a/2) 1
     ·linarith only[bad,f10,f15,f19,f25,f3,f4,f6,f9,hh3,hh4]
     ·obtain hh5|hh5:=lt_or_ge ρ (-1)
      ·obtain f21|f21:=f21
       ·linarith only[f19,f21]
       ·obtain hh7|hh7:=lt_or_ge (a/2) 2
        ·linarith only[f25,f3,f4,f8,hh5,hh7]
        ·linarith only[bad,f10,f15,f19,f21,f3,f4,f9,hh2,hh7]
      ·linarith only[bad,f10,f15,f19,f3,f4,f9,hh2,hh4,hh5]
  ·linarith only[f19,f25]
 ·obtain f25|f25:=f25
  ·obtain hh2|hh2:=lt_or_ge t 1
   ·obtain hh3|hh3:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
    ·linarith only[f25,hh3]
    ·obtain hh4|hh4:=lt_or_ge ρ 1
     ·linarith only[f13,f19,f25,f6,hh2,hh4]
     ·linarith only[bad,f10,f13,f16,f18,f25,f5,f7,f9,hh4]
   ·obtain hh3|hh3:=lt_or_ge (2*a+5*ρ-2*τ) (-1)
    ·linarith only[f25,hh3]
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 0
     ·obtain f17|f17|f17:=f17
      ·linarith only[bad,f10,f15,f17,f19,f5,f6,f9,hh2,hh3,hh4]
      ·linarith only[bad,f10,f13,f16,f17,f18,f4,f9,hh3]
      ·linarith only[bad,f10,f13,f17,f18,f19,f4,f9,hh3]
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain f22|f22|f22:=f22
       ·linarith only[f19,f22]
       ·linarith only[bad,f10,f13,f15,f16,f18,f22,f4,f9,hh5]
       ·first | linarith only[bad,f10,f15,f18,f19,f22,f4,f9,hh3,hh5] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
      ·linarith only[bad,f10,f16,f18,f4,f5,f6,f9,hh2,hh4,hh5]
  ·linarith only[bad,f10,f14,f15,f16,f18,f25,f5,f7,f9]
private theorem qxF {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 2 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:True):
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((wci 1 τ))+56791*(i)+224671*(m)-979588*((a%2))-271000*(if (1:ℤ) <= a then (1:ℤ) else 0)+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,pol,pos,mi,tr,no4⟩:=s.d rfl
 have hp:=s.umi
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0 <= (wci 1 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 1 τ)-τ+1:=by unfold wci ucQ;split_ifs<;>omega
 have f18:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f19:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f20:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)+4*H-4*a+(-4)\/0 <= (8*a+20*ρ-8*τ)-a-16*τ-3*H+3\/0 <= (8*a+20*ρ-8*τ)-3*a-32*τ+5:=by clear*-hp;omega
 have f23:0 <= (8*a+20*ρ-8*τ)-a+0\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H+(-4):=by clear*-pol;omega
 have f25:0 <= -a/\0 <= -(if (1:ℤ) <= a then (1:ℤ) else 0)\/0 <= a-1/\0 <= (if (1:ℤ) <= a then (1:ℤ) else 0)-1/\0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f26:0 <= 1-(if (1:ℤ) <= a then (1:ℤ) else 0):=by split_ifs<;>omega
 have f98:0 <= (wci 1 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f102:0 <= 1-τ\/0 <= τ-3\/0 <= (wci 1 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((wci 1 τ))+56791*(i)+224671*(m)-979588*((a%2))-271000*(if (1:ℤ) <= a then (1:ℤ) else 0)+0):=by clear*-bad64;omega
 exact _go 120 (_B 6 (_B 3 (_B 1 (_L (a%2)) (_B 2 (_L (a)) (_L (a/2)))) (_B 4 (_L (i)) (_B 5 (_L (m)) (_L (H))))) (_B 9 (_B 7 (_L (ρ)) (_B 8 (_L (τ)) (_L (((wci 1 τ)))))) (_B 10 (_L (y)) (_B 11 (_L (((if (1:ℤ) <= a then (1:ℤ) else 0)))) (_L (t)))))) (_B 15 (_B 7 (_B 3 (_B 1 (_L (_p (_a (_s _v0 _v1) (_m 2 _v2)))) (_B 2 (_L (_p (_g (_a (_s _v0 _v1) (_m 2 _v2))))) (_L (_p _v0)))) (_B 5 (_B 4 (_L (_p (_s (_n 1) _v0))) (_L (_p (_s _v1 _v0)))) (_B 6 (_L (_p _v1)) (_L (_p _v3))))) (_B 11 (_B 9 (_B 8 (_L (_p _v4)) (_L (_p _v5))) (_B 10 (_L (_p (_s (_a (_m 8 _v1) (_m 20 _v6)) (_m 8 _v7)))) (_L (_p _v8)))) (_B 13 (_B 12 (_L (_p (_a (_s _v8 _v7) (_n 1)))) (_L (_p _v9))) (_B 14 (_L (_p (_s (_n 1) _v9))) (_L (_al (_bo (_p (_g _v7)) (_p (_g _v9))) (_bo (_p (_s _v7 (_n 1))) (_p (_s _v9 (_n 1)))))))))) (_B 22 (_B 18 (_B 16 (_L (_al (_p (_g _v7)) (_al (_p (_a (_s (_a (_s (_a (_m 8 _v1) (_m 20 _v6)) (_m 8 _v7)) (_m 4 _v5)) (_m 4 _v1)) (_g (_n 4)))) (_al (_p (_a (_s (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v6)) (_m 8 _v7)) _v1) (_m 16 _v7)) (_m 3 _v5)) (_n 3))) (_p (_a (_s (_s (_s (_a (_m 8 _v1) (_m 20 _v6)) (_m 8 _v7)) (_m 3 _v1)) (_m 32 _v7)) (_n 5))))))) (_B 17 (_L (_al (_p (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v6)) (_m 8 _v7)) _v1) (_n 0))) (_p (_a (_a (_s (_s (_a (_m 8 _v1) (_m 20 _v6)) (_m 8 _v7)) (_m 4 _v1)) (_m 4 _v5)) (_g (_n 4)))))) (_L (_al (_bo (_p (_g _v1)) (_p (_g _v10))) (_bo (_p (_s _v1 (_n 1))) (_bo (_p (_s _v10 (_n 1))) (_p (_s (_n 1) _v10)))))))) (_B 20 (_B 19 (_L (_p (_s (_n 1) _v10))) (_L (_p (_s (_s (_s (_m 2 _v11) _v1) _v5) _v9)))) (_B 21 (_L (_p (_s (_a (_a _v1 _v5) _v9) (_m 2 _v11)))) (_L (_p _v7))))) (_B 26 (_B 24 (_B 23 (_L (_p (_s (_g (_n 1)) (_a (_s (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v1) (_m 20 _v6)) (_m 8 _v7))) (_m 1475712 _v5)) (_m 193351 _v9)) (_m 1493322 _v7)) (_m 2782709 _v8)) (_m 56791 _v3)) (_m 224671 _v4)) (_m 979588 _v0)) (_m 271000 _v10)) (_n 0))))) (_L _0)) (_B 25 (_L _0) (_L _0))) (_B 28 (_B 27 (_L _0) (_L _0)) (_B 29 (_L _0) (_L _0)))))) (_J 17 (_J 14 (_V 11 0xddd70a183bca103840422980e5c3bca1039102f3470e605b252838e2a75f50e281342403891684800e200db67c3870116) (_J 15 (_Z 14 15) (_J 15 (_E _v6 0 (_V 4 0x14190811080e0109) (_V 11 0x1897d5c12641bbae038625d1380e15de50803842114c00e5c5e68e038d0153afa8122c4b5f54389b424000e206db3e03870816)) (_J 15 (_V 11 0xddd70a181342403850ef2840e0c108a6039704d0900e3cd8fed838e02f3470e34a9d7d438a24f6300e200db67c3870116) (_V 11 0xddd70a1839c6c03850ef2840e0c108a6039704d0900e3e0d22d838e02f3470e34a9d7d438a1684800e200db67c3870116))))) (_J 14 (_J 16 (_E _v11 0 (_V 5 0x21a0111010c01080113) (_E _v6 (-1) (_E _v11 1 (_V 7 0x101c141b080c0109080808150813) (_E _v2 1 (_V 13 0x2d09000e74b4240039cddd70a1895dc103831684800e00108a603921977c70e645b252838e2a75f50e281342403891684800e500db67c3870116) (_V 12 0x26848039dddd70a182887d038304d0900e04108a6039204d0900e400bcd1c39916c94a0e38a9d7d438a1684800e200db67c3870116))) (_V 11 0x604b400e6f775c2860ef2840e0c108a603982684800e440bcd1c3993d4dca0e38a9d7d438a1684800e200db67c3870116))) (_V 11 0xddd70a183bca103830422980e484d090039104d0900e400bcd1c39916c94a0e38a9d7d438a0342400e200db67c3870116)) (_J 16 (_J 15 (_Z 14 15) (_J 15 (_E _v5 1 (_E _v11 1 (_E _v0 0 (_V 11 0xef2840e73775c2860422980e604d090039104d0900e3c0bcd1c38d16c94a0e2c4eb2ac38a0342400e200db67c3870116) (_E _v6 0 (_V 7 0x141d0e1b01100719080e07080713) (_V 11 0x1897d5c12741bbae03867794200e0c8453003929d65580e445e68e038d0153afa8122c4b5f54389b424000e206db3e03870816))) (_V 12 0x9a120039b1000000e6b775c2860ef2840e0c108a6039204d0900e3c58d61c38d16c94a0e2c4eb2ac38a1342400e500db67c3870116)) (_V 10 0x5a120039addd70a183bca103830422980e480bcd1c38d16c94a0e2c4eb2ac38a04d0900e240db67c3870116)) (_J 15 (_V 11 0xddd70a183bca103830422980e6013424039104d0900e3cd8fed838e02f3470e34a9d7d438a24f6300e200db67c3870116) (_V 11 0xddd70a183bca103830422980e6039c6c039104d0900e3e0d22d838e02f3470e34a9d7d438a1684800e200db67c3870116)))) (_E _v5 1 (_E _v11 1 (_E _v0 0 (_V 11 0xef2840e73775c2860422980e604d090039104d0900e400bcd1c38d16c94a0e2c4eb2ac38a0342400e200db67c3870116) (_E _v6 0 (_V 11 0x604b400e7440000039addd70a183bca103830422980e482684803900fbb360e380bcd1c38d2a75f50e280db67c3870116) (_V 11 0x1897d5c12741bbae03867794200e0c8453003929d65580e445e68e038d0153afa8122c4b5f54389b424000e206db3e03870816))) (_V 12 0x9a120039b1000000e6b775c2860ef2840e0c108a6039204d0900e4058d61c38d16c94a0e2c4eb2ac38a1342400e500db67c3870116)) (_V 10 0x5a120039addd70a183bca103830422980e480bcd1c38d16c94a0e2c4eb2ac38a04d0900e240db67c3870116))))) 23 ⟨⟨⟨⟨f3.1,⟨f3.2,f4.1⟩⟩,⟨⟨f4.2,f5⟩,⟨f7,f9⟩⟩⟩,⟨⟨⟨f10,f13⟩,⟨f14,f15⟩⟩,⟨⟨f16,f18.1⟩,⟨f18.2,f19⟩⟩⟩⟩,⟨⟨⟨f20,⟨f23,f25⟩⟩,⟨⟨f26,f111.1⟩,⟨f111.2,f112⟩⟩⟩,⟨⟨⟨bad,_r0⟩,⟨_r0,_r0⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem qt1 {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 3 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:True):
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((wci 1 τ))+56791*(i)+224671*(m)-979588*((a%2))-3936928:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have mh:=s.mid (by decide)
 have hy:=s.node (by decide)
 obtain ⟨d,sim,tr⟩:=s.tri rfl
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ)-16:=by clear*-d;omega
 have f15:0 <= (wci 1 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 1 τ)-τ+1:=by unfold wci ucQ;split_ifs<;>omega
 have f17:0 <= 1-τ\/0 <= τ-3\/0 <= (wci 1 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f18:0 <= y/\0 <= 1-y:=by clear*-hy;split_ifs at hy<;>omega
 have f19:0 <= -τ/\0 <= -y\/0 <= τ-1/\0 <= y-1:=by clear*-hy;split_ifs at hy<;>omega
 have f21:0 <= a-1/\0 <= -(a-1):=by clear*-sim;omega
 have f98:0 <= (wci 1 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f117:0 <= -τ\/0 <= τ-2\/0 <= -ρ\/0 <= ρ-2\/0 <= H-1:=by
  obtain ⟨θ,γ,u,B⟩:=s.node63 (by decide)
  have wr:=B.middle_wronskian_contact
  norm_num [ubQ.uhx] at wr
  have eq:=B.wronskian_order
  have odd:=B.middle_high_odd_contact (by decide)
  by_contra! q
  have sy:y=1:=hy.trans (if_pos (by omega))
  have hu:u<0:=by omega
  have ct:=(B.unique_minimum_contact (a+3+y+4*ρ-8*τ)
    (Or.inr (Or.inr ⟨rfl,by omega,by omega⟩))).1
  norm_num [ubQ.ufX] at ct
  omega
 have f102:0 <= 1-τ\/0 <= τ-3\/0 <= (wci 1 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((wci 1 τ))+56791*(i)+224671*(m)-979588*((a%2))-3936928):=by clear*-bad64;omega
 exact _go 120 (_B 5 (_B 2 (_B 1 (_L (a%2)) (_L (i))) (_B 3 (_L (m)) (_B 4 (_L (H)) (_L (a))))) (_B 7 (_B 6 (_L (ρ)) (_L (τ))) (_B 8 (_L (((wci 1 τ)))) (_B 9 (_L (y)) (_L (t)))))) (_B 10 (_B 5 (_B 2 (_B 1 (_L (_p _v0)) (_L (_p (_s (_n 1) _v0)))) (_B 3 (_L (_p _v1)) (_B 4 (_L (_p _v2)) (_L (_p _v3))))) (_B 7 (_B 6 (_L (_p (_s (_s (_a (_m 8 _v4) (_m 20 _v5)) (_m 8 _v6)) (_n 16)))) (_L (_p _v7))) (_B 8 (_L (_p (_a (_s _v7 _v6) (_n 1)))) (_B 9 (_L (_al (_p (_s (_n 1) _v6)) (_al (_p (_s _v6 (_n 3))) (_p (_s _v7 _v6))))) (_L (_p _v8)))))) (_B 15 (_B 12 (_B 11 (_L (_p (_s (_n 1) _v8))) (_L (_al (_bo (_p (_g _v6)) (_p (_g _v8))) (_bo (_p (_s _v6 (_n 1))) (_p (_s _v8 (_n 1))))))) (_B 13 (_L (_p (_s _v4 (_n 1)))) (_B 14 (_L (_p (_g (_s _v4 (_n 1))))) (_L (_p (_s (_s (_s (_m 2 _v9) _v4) _v3) _v8)))))) (_B 17 (_B 16 (_L (_p (_s (_a (_a _v4 _v3) _v8) (_m 2 _v9)))) (_L (_al (_p (_g _v6)) (_al (_p (_s _v6 (_n 2))) (_al (_p (_g _v5)) (_al (_p (_s _v5 (_n 2))) (_p (_s _v3 (_n 1))))))))) (_B 18 (_L (_p (_s (_g (_n 1)) (_s (_s (_a (_a (_a (_s (_s (_a (_m 315536 (_s (_a (_m 8 _v4) (_m 20 _v5)) (_m 8 _v6))) (_m 1475712 _v3)) (_m 193351 _v8)) (_m 1493322 _v6)) (_m 2782709 _v7)) (_m 56791 _v1)) (_m 224671 _v2)) (_m 979588 _v0)) (_n 3936928))))) (_B 19 (_L _0) (_L _0)))))) (_J 11 (_V 9 0xddd70a083bca1038102f3470e485b252838b2a75f50e181342403851684800e100db67c3830111) (_J 16 (_Z 16 11) (_J 16 (_J 8 (_Z 16 8) (_J 8 (_V 9 0xddd70a083bca1038102f3470e284eb2ac3882a75f50e1c1342403851684800e100db67c3830111) (_V 9 0xddd70a083bca1038102f3470e28a9d7d438804d0900e145a120038413acab0e400db67c3830111))) (_J 16 (_V 4 0x80d080b01051410) (_J 16 (_V 10 0x1bbae03827794200e0675956038c179a380e28054ebea048712d7d50e16d0900038401897d5c12406db3e03830811) (_E _v9 1 (_V 5 0x213010c01120110010e) (_V 11 0x2d09000e4f775c2820ef2840e045a120038d1977c70e285b252838713acab0e181342403851684800e3c0db67c3830111))))))) 18 ⟨⟨⟨⟨f4.1,f4.2⟩,⟨f9,⟨f10,f13⟩⟩⟩,⟨⟨f14,f15⟩,⟨f16,⟨f17,f18.1⟩⟩⟩⟩,⟨⟨⟨f18.2,f19⟩,⟨f21.1,⟨f21.2,f111.1⟩⟩⟩,⟨⟨f111.2,f117⟩,⟨bad,⟨_r0,_r0⟩⟩⟩⟩⟩ (by decide +kernel)
private theorem qxZ {j:ℕ} {a H ρ τ y t φ i m:ℤ}
 (s:Site 4 5 a H ρ τ y t φ i m) (dv:(1:ℤ)∣τ)
 (info:wdd j a ρ τ y t φ) (lev:True):
 0  <=  315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((wci 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+0:=by
 have ha:=s.ha
 have mn:=s.mn
 have hn:=s.nn
 have tt0:=s.intt
 have mh:=s.mid (by decide)
 have ext0:=s.uuO
 obtain ⟨⟨yl,yh⟩,yu,d,do0,pol,pos,mi,tr1,tr2⟩:=s.out rfl
 obtain ⟨e1,e2,e0,ec,es,el⟩:=s.extra rfl
 have f0:0 <= (8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ/\0 <= -((8*a+20*ρ-8*τ)-8*a-20*ρ+8*τ):=by omega
 have f1:0 <= (a+y+ρ-2*τ)-a-y-ρ+2*τ/\0 <= -((a+y+ρ-2*τ)-a-y-ρ+2*τ):=by omega
 have f2:0 <= (8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)/\0 <= -((8*a+20*ρ-8*τ)-4*(2*a+5*ρ-2*τ)):=by omega
 have f3:0 <= (a%2)-a+2*(a/2)/\0 <= -((a%2)-a+2*(a/2)):=by omega
 have f4:0 <= (a%2)/\0 <= 1-(a%2):=by omega
 have f5:0 <= a-(a%2):=by clear*-ha;omega
 have f6:0 <= 2*t-a-H-y/\0 <= -(2*t-a-H-y):=by clear*-tt0;omega
 have f7:0 <= a:=by clear*-ha;omega
 have f9:0 <= i:=by clear*-hn;omega
 have f10:0 <= m:=by clear*-mn;omega
 have f11:0 <= (τ)-2*(τ/2)/\0 <= 1-(τ)+2*(τ/2):=by omega
 have f12:0 <= (ρ)-2*(ρ/2)/\0 <= 1-(ρ)+2*(ρ/2):=by omega
 have f13:0 <= H:=by clear*-mh;omega
 have f14:0 <= (8*a+20*ρ-8*τ):=by clear*-d;omega
 have f15:0 <= (wci 1 τ):=by unfold wci ucQ;split_ifs<;>omega
 have f16:0 <= (wci 1 τ)-τ+1:=by unfold wci ucQ;split_ifs<;>omega
 have f17:0 <= 1-τ\/0 <= τ-3\/0 <= (wci 1 τ)-τ:=by unfold wci ucQ;split_ifs<;>omega
 have f18:0 <= y/\0 <= 1-y:=by clear*-yl yh;omega
 have f19:0 <= -τ\/0 <= -y:=by clear*-yu;omega
 have f20:0 <= τ-1\/0 <= -(a%2)\/0 <= (8*a+20*ρ-8*τ)-1:=by have hn70:=s.ht;clear*-do0 hn70;omega
 have f21:0 <= (8*a+20*ρ-8*τ)-a+3*y\/0 <= (8*a+20*ρ-8*τ)-4*a+4*H:=by clear*-pol;omega
 have f23:0 <= -τ\/0 <= (8*a+20*ρ-8*τ)-1\/0 <= -(a%2)\/0 <= -ρ-2/\0 <= 3*a-8*τ:=by clear*-pos d;omega
 have f29:0 <= (8*a+20*ρ-8*τ)-1\/0 <= τ-1\/0 <= -a:=by have hn70:=s.ht;clear*-d e0 hn70;omega
 have f30:0 <= (8*a+20*ρ-8*τ)+4*H-4*a-4*y\/0 <= (8*a+20*ρ-8*τ)+3*y-a-16*τ-3*H\/0 <= (8*a+20*ρ-8*τ)+5*y-3*a-32*τ:=by clear*-ext0;omega
 have f98:0 <= (wci 1 τ):=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 have f111:0 <= 2*t-a-H-y/\0 <= a+H+y-2*t:=by have xx:=s.intt;clear*-xx;omega
 have f112:0 <= τ:=by exact s.ht
 have f102:0 <= 1-τ\/0 <= τ-3\/0 <= (wci 1 τ)-τ:=by have hh:=s.ht;clear*-hh;unfold wci ucQ;split_ifs<;>omega
 by_contra! bad64
 have bad:0 <= -1-(315536*((8*a+20*ρ-8*τ))+1475712*(H)-193351*(y)-1493322*(τ)+2782709*((wci 1 τ))+56791*(i)+224671*(m)-979588*((a%2))+0):=by clear*-bad64;omega
 obtain hh0|hh0:=lt_or_ge y 1
 ·obtain hh1|hh1:=lt_or_ge (a+y+ρ-2*τ) 0
  ·obtain hh2|hh2:=lt_or_ge τ 1
   ·linarith only[bad,f10,f13,f14,f15,f18,f5,f9,hh1,hh2]
   ·obtain hh3|hh3:=lt_or_ge ρ 1
    ·obtain f21|f21:=f21
     ·obtain f17|f17|f17:=f17
      ·linarith only[f17,f18,f21,hh1,hh3]
      ·linarith only[bad,f10,f13,f14,f16,f17,f4,f9,hh0]
      ·linarith only[bad,f10,f13,f14,f17,f4,f9,hh0,hh2]
     ·obtain f23|f23|f23|f23:=f23
      ·linarith only[f23,hh2]
      ·obtain f17|f17|f17:=f17
       ·linarith only[f17,f18,f23,hh1,hh3]
       ·linarith only[bad,f10,f13,f16,f17,f23,f4,f9,hh0]
       ·linarith only[bad,f10,f13,f17,f23,f4,f9,hh0,hh2]
      ·first | linarith only[bad,f10,f14,f15,f21,f23,f9,hh0,hh2,hh3] | (unfold wci ucQ at bad64;split_ifs at bad64<;>omega)
      ·linarith only[bad,f10,f13,f14,f16,f18,f23,f4,f9,hh1]
    ·linarith only[bad,f10,f13,f14,f16,f5,f7,f9,hh0,hh3]
  ·obtain f21|f21:=f21
   ·obtain f20|f20|f20:=f20
    ·obtain f30|f30|f30:=f30
     ·linarith only[bad,f10,f13,f15,f20,f30,f4,f9,hh0,hh1]
     ·linarith only[bad,f10,f13,f15,f20,f30,f4,f9,hh0,hh1]
     ·linarith only[bad,f10,f13,f15,f20,f30,f4,f9,hh0,hh1]
    ·obtain f29|f29|f29:=f29
     ·obtain f30|f30|f30:=f30
      ·linarith only[bad,f10,f13,f15,f20,f29,f30,f9,hh0,hh1]
      ·linarith only[bad,f10,f13,f15,f20,f29,f30,f9,hh0,hh1]
      ·linarith only[bad,f10,f13,f15,f20,f29,f30,f9,hh0,hh1]
     ·obtain f30|f30|f30:=f30
      ·linarith only[bad,f10,f13,f15,f20,f29,f30,f9,hh0,hh1]
      ·linarith only[bad,f10,f13,f15,f20,f29,f30,f9,hh0,hh1]
      ·linarith only[bad,f10,f13,f15,f20,f29,f30,f9,hh0,hh1]
     ·linarith only[bad,f10,f13,f14,f15,f20,f29,f9,hh0,hh1]
    ·obtain hh4|hh4:=lt_or_ge a 1
     ·linarith only[bad,f10,f13,f15,f20,f5,f9,hh0,hh1,hh4]
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·linarith only[f13,f18,f6,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge τ 1
       ·obtain f30|f30|f30:=f30
        ·linarith only[bad,f10,f15,f21,f30,f4,f6,f9,hh0,hh5,hh6]
        ·obtain hh8|hh8:=lt_or_ge (a/2) 1
         ·linarith only[bad,f10,f15,f20,f3,f4,f6,f9,hh0,hh5,hh6,hh8]
         ·obtain hh9|hh9:=lt_or_ge (ρ/2) 0
          ·obtain hh10|hh10:=lt_or_ge t 2
           ·linarith only[f112,f12,f13,f18,f20,f6,hh10,hh9]
           ·linarith only[bad,f10,f13,f15,f21,f4,f6,f9,hh0,hh10,hh6]
          ·linarith only[bad,f10,f12,f13,f15,f3,f4,f9,hh0,hh6,hh8,hh9]
        ·linarith only[bad,f10,f112,f13,f15,f30,f4,f6,f9,hh0,hh5]
       ·obtain f30|f30|f30:=f30
        ·linarith only[bad,f10,f13,f15,f30,f4,f9,hh0,hh1,hh6]
        ·linarith only[bad,f10,f13,f15,f30,f4,f9,hh0,hh1,hh6]
        ·linarith only[bad,f10,f13,f15,f30,f4,f9,hh0,hh1,hh6]
   ·obtain f20|f20|f20:=f20
    ·linarith only[bad,f10,f13,f15,f20,f21,f4,f9,hh0,hh1]
    ·linarith only[bad,f10,f13,f14,f15,f20,f21,f9,hh0,hh1]
    ·obtain hh4|hh4:=lt_or_ge a 1
     ·linarith only[bad,f10,f13,f15,f20,f5,f9,hh0,hh1,hh4]
     ·obtain hh5|hh5:=lt_or_ge t 1
      ·linarith only[f13,f18,f6,hh4,hh5]
      ·obtain hh6|hh6:=lt_or_ge τ 1
       ·linarith only[bad,f10,f15,f20,f21,f4,f6,f9,hh0,hh5,hh6]
       ·linarith only[bad,f10,f13,f15,f21,f4,f9,hh0,hh1,hh6]
 ·obtain hh1|hh1:=lt_or_ge t 1
  ·linarith only[f13,f6,f7,hh0,hh1]
  ·obtain f19|f19:=f19
   ·obtain f20|f20|f20:=f20
    ·linarith only[f19,f20]
    ·obtain f29|f29|f29:=f29
     ·linarith only[bad,f10,f13,f15,f18,f19,f20,f29,f9]
     ·linarith only[f19,f29]
     ·linarith only[bad,f10,f14,f15,f18,f19,f20,f29,f6,f9,hh1]
    ·obtain hh4|hh4:=lt_or_ge (a+y+ρ-2*τ) 2
     ·linarith only[bad,f10,f15,f19,f20,f5,f6,f9,hh0,hh1,hh4]
     ·obtain hh5|hh5:=lt_or_ge ρ 0
      ·obtain hh6|hh6:=lt_or_ge (ρ/2) 0
       ·obtain hh7|hh7:=lt_or_ge a 3
        ·linarith only[f112,f20,hh5,hh7]
        ·obtain hh8|hh8:=lt_or_ge (2*a+5*ρ-2*τ) 1
         ·linarith only[f20,hh8]
         ·linarith only[bad,f10,f13,f15,f18,f19,f4,f9,hh8]
       ·linarith only[f12,hh5,hh6]
      ·linarith only[bad,f10,f15,f18,f19,f4,f6,f7,f9,hh1,hh5]
   ·linarith only[f19,hh0]
theorem qu2 {j:ℕ} (lev:True):
 zj9 ⟨315536,1475712,0,-193351,-1493322,2782709,0⟩ wgy 1 5 j:=by
 intro k a H ρ τ y t φ i m s div _ info
 have cap:=s.kind
 interval_cases k
 ·have v:=qso s div info lev
  norm_num [wgy,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=qxc s div info lev
  norm_num [wgy,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=qxF s div info lev
  by_cases ap:(1:ℤ) <= a<;>norm_num [wgy,Rate.pen,Rate.node,Mix.eval,ap] at v ⊢<;>linarith only[v]
 ·have v:=qt1 s div info lev
  norm_num [wgy,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
 ·have v:=qxZ s div info lev
  norm_num [wgy,Rate.pen,Rate.node,Mix.eval] at v ⊢
  linarith only[v]
end ProximityPrize.SubmissionBinaryLower.ufn.J60
