import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x236
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
noncomputable section
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
private theorem XF {p : Prop} (h : False) : p := False.elim h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17 → f0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f18 → g0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f7 → p0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f9 → t0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → j1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f10 → g1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → p1
private def qA3:Int:=6467938545
private def qA8:Int:=5664951993
private def qA9:Int:=3206865126
private def qB4:Int:=9121670583
private def qB5:Int:=3605125101
private def qC3:Int:=5303965839
private def qF0:Int:=37274509700
private def qF9:Int:=117918386040
private def qH7:Int:=7553269324
private def qH8:Int:=4806833468
private def qH9:Int:=4275820168
private def qI6:Int:=88438789530
private def qI7:Int:=2155979515
private def qJ6:Int:=111823529100
private def qJ9:Int:=3040556861
private def qL8:Int:=353755158120
private def qL9:Int:=111823528140
private def qM0:Int:=176877579060
private def qM6:Int:=22659807972
private def qM7:Int:=14420500404
private def qM8:Int:=12827460504
private def qM9:Int:=93580187934
private def qN0:Int:=51462746060
private def qN1:Int:=44729403120
private def qN2:Int:=22364706060
private def qO0:Int:=7071954452
private def qP6:Int:=11329903986
private def qP9:Int:=5583361199
private def qR0:Int:=21215863356
private def qR7:Int:=7210250202
private def qR8:Int:=6413730252
private def qS2:Int:=29479596510
private def qS3:Int:=74549019400
private def qV3:Int:=1767988613
private def qV4:Int:=1888317331
private def qV5:Int:=1201708367
private def qV6:Int:=1068955042
private def qV7:Int:=10607931678
private def qW4:Int:=118692470190
private def qZ6:Int:=47144143650
private def qZ7:Int:=58959193020
private def qZ8:Int:=62386791956
private def qZ9:Int:=71861328282
private def kA0:Int:=13226470755
private def kA1:Int:=60591150000
private def kA9:Int:=149098038800
private def kB0:Int:=124773583912
private def kB1:Int:=-67094117580
private def kB2:Int:=524740147935
private def kB3:Int:=886047641745
private def kB4:Int:=268211758074
private def kB5:Int:=320512498156
private def kG4:Int:=31193395978
private def kG5:Int:=55911764550
private def kG6:Int:=46790093967
private def kG7:Int:=29819607880
private def kG8:Int:=66074083470
private def kG9:Int:=89458822080
private def kH0:Int:=43709377410
private def kH1:Int:=16750083597
private def kH2:Int:=-111336936022
private def kJ0:Int:=-38846800708
private def kJ1:Int:=235836772080
private def kJ2:Int:=111823520700
private def kJ3:Int:=587870773308
private def kJ4:Int:=295349213915
private def kJ5:Int:=356819899747
private def kL8:Int:=3776634662
private def kL9:Int:=2403416734
private def kM0:Int:=2137910084
private def kM1:Int:=7454901820
private def kO8:Int:=15106538648
private def kO9:Int:=88438789330
private def kP0:Int:=20813864408
private def kP1:Int:=39564156730
private def kP2:Int:=-7071954452
private def kP3:Int:=86239179320
private def kR6:Int:=2366544804910
private def kR7:Int:=3415071428560
private def kR8:Int:=1297102246440
private def kR9:Int:=1804993259322
private def kT4:Int:=9613666936
private def kT5:Int:=8551640336
private def kT6:Int:=8176471300
private def kV5:Int:=161320151722
private def kV6:Int:=705705089046
private def kV7:Int:=114787072610
private def kV8:Int:=288503119973
private def kV9:Int:=221036312516
private def kW0:Int:=157147142780
private def kW1:Int:=769094509390
private def kW2:Int:=465691558440
private def kW3:Int:=127538244050
private def kW4:Int:=212723895900
private def kW5:Int:=465851617320
private def kW6:Int:=241805148385
private def kW7:Int:=150008302625
private def kW8:Int:=435220456950
private def kW9:Int:=-77165294121
private def kX0:Int:=192773009582
private def kX1:Int:=820039213400
private def kX2:Int:=484328395375
private def kX3:Int:=-77791498972
private def kX4:Int:=358174989368
private def kX5:Int:=686254711516
private def kX6:Int:=711473244350
private def kX7:Int:=344640442528
private def kX8:Int:=107798978230
private def kX9:Int:=-29994396764
private def kY0:Int:=-14143908904
private def kY1:Int:=181102267260
open ProximityPrize.SubmissionBinaryLower.LPR

section ProofsLocalPay72PriceProofG25663x474taltr5
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uChB {P:ℤ} (hp0:2048≤P):Rules53 .g P ⟨40000003000,3000,-39999997000,88934313,40000000200,-40000000000,-6507722432,0,3026760675,120,2697374684,4038209600,-18266398565,10,1307830546,4346084727,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.q.hc
  have t:=h.q.hL
  have x:=h.q.hX
  have y:=h.q.hv.1
  have o:=h.q.hv.2
  have u0:=h.pay.pos
  have u6:=h.q.he.1
  have u7:=h.limit
  have v2:=h.q.hi
  have v5:=hz.hw
  have y1:=h.pay.floor
  have y2:=h.q.hr
  have y7:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,u2,v0,w1⟩|⟨j,u2⟩|⟨j,u2⟩|⟨j,u2⟩|⟨j,u2⟩
  ·rcases h.ucJ with ⟨n,u1⟩|⟨n,u1⟩|⟨n,u1,v1,v8⟩|⟨n,u1,v1,v8⟩|⟨n,u1,v1,v8⟩|⟨n,u1,v1,v8⟩|⟨n,u1,v1,v8⟩;linarith only[ζ,l,y,y2,h.bi,h.so,h.cz,u0,un,ez,ezr,j,u2,v0,n];obtain m|m:=step53 k (-1);linarith only[ζ,l,u6,y,y2,h.so,h.cz,u0,ut,ez,j,u2,v0,n,m];obtain s|s:=step53 e 0;linarith only[ζ,l,y2,h.bi,h.cz,u0,y7,un,ezr,erz,j,u2,v0,m,s];linarith only[ζ,l,v2,h.bi,h.cz,u0,re,ut,ez,erz,j,u2,v0,n,s];linarith only[ζ,l,h.q.he.2,v2,h.bi,h.cz,u0,ut,ez,erz,j,u2,v0,n,u1,v1];linarith only[ζ,l,h.q.he.2,v2,h.bi,h.cz,u0,ut,ez,erz,j,u2,v0,n,u1,v1];linarith only[ζ,l,h.q.he.2,v2,h.bi,h.cz,u0,ut,ez,erz,j,u2,v0,n,u1,v1];linarith only[ζ,l,y,h.bi,h.cz,u0,ut,ez,erz,j,u2,v0,n,u1,v1,v8];linarith only[ζ,l,y,h.bi,h.so,h.cz,u0,ut,ez,j,u2,v0,n,u1,v1,v8]
  ·rcases h.noGPay with n|⟨n,u1⟩|n;linarith only[u6,y,o,h.b0,h.so,hmin,az,v5,j,n];rcases h.cash67 with m|⟨m,u4⟩;exact p1 Y8 0 n m;linarith only[ζ,l,t,x,y,o,h.bi,h.cz,y1,un,av,hmin,ez,ezr,v5,j,u4];rcases h.ucJ with ⟨m,u4⟩|⟨m,u4⟩|⟨m,u4,v3,u8⟩|⟨m,u4,v3,u8⟩|⟨m,u4,v3,u8⟩|⟨m,u4,v3,u8⟩|⟨m,u4,v3,u8⟩;linarith only[ζ,l,t,x,y,o,h.bi,h.cz,um,hmin,ezr,erz,az,v5,j,n,u4];linarith only[ζ,l,t,x,y,o,h.bi,h.cz,u7,re,ut,hmin,ez,j,n,m,u4];rcases h.ucM with s|s|s|s|⟨s,y4⟩|s|s|s;exact p1 Y8 1 m s;exact FQ.f3 Y4 0 u4 s;linarith only[ζ,l,t,x,u6,o,h.bi,h.cz,y7,re,un,hmin,ezr,j,v3,u8,s];obtain d|d:=ubV hwke (by decide) 426;linarith only[ζ,l,t,x,u6,y,h.bi,h.cz,u7,ut,hmin,ez,erz,j,m,s,d];obtain u3|u3:=h.byH74 128;linarith only[ζ,l,t,x,y,o,h.bi,h.cz,y1,ut,ez,v5,j,m,s,d,u3];obtain v9|v9:=ubS (ubj a) (by decide) 344;linarith only[ζ,l,t,x,u6,y,h.bi,h.cz,u7,ut,ay,ez,erz,j,m,s,u3,v9];obtain u9|u9:=step53 a 690;linarith only[ζ,l,t,x,u6,y,h.bi,h.cz,u7,ut,ez,v5,j,m,s,u3,u9];obtain y0|y0:=ubV hwke (by decide) 430;linarith only[ζ,l,t,x,y,h.bi,h.cz,u7,ut,ez,erz,j,m,s,u3,u9,y0];obtain v6|v6:=h.byR74 172;linarith only[ζ,l,t,x,y,h.bi,h.cz,u7,ut,ez,erz,j,m,s,u9,y0,v6];linarith only[ζ,l,t,x,u6,y,h.bi,h.cz,u7,y1,ut,ez,erz,j,m,s,v6];linarith only[ζ,l,t,x,u6,y,o,y2,h.bi,h.cz,u7,ut,hmin,j,m,s,y4];linarith only[ζ,l,t,x,u6,y,o,h.bi,h.cz,ut,hmin,erz,az,j,m,v3,s];linarith only[ζ,l,t,x,u6,y,o,y2,h.bi,h.cz,u7,ut,hmin,erz,j,m,s];linarith only[ζ,l,t,x,u6,y,o,y2,h.bi,h.cz,u7,ut,hmin,v5,j,m,s];linarith only[ζ,l,t,x,y,o,h.bi,h.cz,u7,re,ut,hmin,ez,j,n,m,u8];linarith only[ζ,l,t,x,y,o,h.bi,h.cz,ut,hmin,ez,az,v5,j,m,v3,u8];linarith only[ζ,l,t,x,y,o,h.bi,h.cz,u7,ut,hmin,ez,ezr,j,n,m,u8];linarith only[ζ,l,t,x,y,o,h.bi,h.cz,u7,re,ut,hmin,ez,j,n,m,u8]
  ·linarith only[ζ,l,t,x,y,o,h.bi,h.cz,y1,un,av,rb,hmin,ezr,erz,v5,j]
  ·linarith only[ζ,l,t,x,y,o,h.bi,h.cz,y1,un,rb,hmin,ez,ezr,az,v5,j]
  ·rcases h.cash67 with n|⟨n,u1⟩
   ·obtain m|m:=ubV hwke (by decide) (-1)
    ·exact FQ.f5 Yn 0 y ez kwz m
    ·rcases h.neg hz with s|⟨s,y4⟩
     ·rcases h.vCases with d|⟨d,y8,y9,y5,y6,y3⟩
      ·rcases h.ucJ with ⟨u3,u5⟩|⟨u3,u5⟩|⟨u3,u5,v4,v7⟩|⟨u3,u5,v4,v7⟩|⟨u3,u5,v4,v7⟩|⟨u3,u5,v4,v7⟩|⟨u3,u5,v4,v7⟩;exact p1 Y8 1 n u3;obtain v9|v9:=step53 k (-1);linarith only[ζ,l,t,x,u6,y,o,h.so,h.cz,u0,ut,hmin,j,n,m,v9];obtain u9|u9:=step53 e 0;linarith only[ζ,l,t,x,v2,h.bi,h.cz,u0,ut,hmin,j,n,s,d,v9,u9];obtain y0|y0:=ubS (ubj a) (by decide) 0;linarith only[ζ,l,t,x,v2,h.bi,h.cz,u0,ut,ay,hmin,j,n,m,d,u5,u9,y0];obtain v6|v6:=step53 w 0;linarith only[ζ,l,t,x,v2,h.bi,h.cz,u0,ut,hmin,j,n,m,d,u9,v6];linarith only[ζ,l,t,x,y,h.bi,h.so,h.cz,u0,ut,hmin,ez,j,n,u9,v6];linarith only[ζ,l,t,x,y,o,h.bi,h.so,h.cz,y1,ut,hmin,ez,j,n,u5,v4];linarith only[ζ,l,t,x,y,o,h.bi,h.so,h.cz,ut,hmin,ez,j,n,u5,v4,v7];linarith only[ζ,l,t,x,y,o,h.bi,h.so,h.cz,y1,ut,hmin,ez,j,n,u5,v4];linarith only[ζ,l,t,x,y,o,h.bi,h.so,h.cz,ut,hmin,ez,j,n,u5,v4,v7];linarith only[ζ,l,t,x,y,o,h.bi,h.so,h.cz,ut,hmin,ez,j,n,u5,v4,v7]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
       linarith only[ζ,l,t,x,v2,h.bi,h.cz,u0,y7,hmin,j,s,d,y5,y3,ve]
     ·rcases h.vCases with d|⟨d,y8,y9,y5,y6,y3⟩
      ·linarith only[ζ,l,t,x,u6,v2,h.bi,h.cz,u0,ut,hmin,j,n,m,s,d]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
       linarith only[ζ,l,t,x,v2,h.bi,h.cz,u0,y7,hmin,j,s,y4,d,y3,ve]
   ·rcases h.uCases with m|⟨m,u4,v3,u8,w2⟩
    ·obtain s|s:=ubV hwke (by decide) (-1)
     ·exact FQ.f5 Yn 0 y ez kwz s
     ·rcases h.vCases with d|⟨d,y8,y9,y5,y6,y3⟩
      ·linarith only[ζ,l,t,x,o,h.bi,h.so,h.cz,u0,hmin,ez,j,n,m,s,d]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d
       exact p1 Y8 0 n y6
    ·obtain s|s:=ubV hwke (by decide) (-1);exact FQ.f5 Yn 0 y ez kwz s;linarith only[ζ,l,t,x,v2,h.bi,h.cz,u0,uv,uk,hmin,ez,j,u1,m,v3,s]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have s:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have t:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨j,l⟩|⟨j,l⟩|⟨j,l,n⟩|⟨j,l,n⟩|⟨j,l⟩;linarith only[ζ,h.q.hL,h.q.hX,m,h.bi,h.so,h.cz,h.pay.pos,s,ut,uv,cm,hmin,ie,gr,her,j];linarith only[ζ,h.q.hL,h.q.hX,m,h.bi,h.so,h.cz,h.pay.pos,s,ut,uv,cm,hmin,ie,gr,her,j];linarith only[ζ,h.q.hL,h.q.hX,m,h.bi,h.cz,h.pay.pos,s,un,uv,cm,hmin,ie,ef,gr,her,hw];linarith only[ζ,h.q.hL,h.q.hX,m,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hmin,ie,gr,her,hw,j];linarith only[ζ,h.q.hL,h.q.hX,m,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ut,av,cm,hmin,ie,gr,her,hw,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.pay.pos
  have m:=h.q.hc
  have n:=h.q.he.2
  have x:=h.q.hv.1
  have d:=h.q.hv.2
  have u1:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;linarith only[ζ,m,n,x,h.q.ha,h.bi,h.so,h.cz,l,u1,av,hmin,hg,ie,hk,hX,lmu,wax0,j];linarith only[ζ,m,n,x,h.bi,h.so,h.cz,l,um,ut,hmin,hg,ie,hk,hL,hX,wax0,j]
   ·rcases nu with j|j;linarith only[ζ,m,n,x,h.q.ha,h.bi,h.so,h.cz,l,u1,av,hmin,hg,ie,hk,xmu,wax0,wax1,j];linarith only[ζ,m,n,x,d,h.bi,h.so,h.cz,l,um,ut,hmin,hg,hk,xmu,wax0,wax1,j]
   ·rcases nu with j|j;linarith only[ζ,m,n,x,h.q.ha,h.bi,h.so,h.cz,l,u1,av,hmin,hg,ie,hk,lmu,xmu,wax2,j];linarith only[ζ,m,n,x,h.bi,h.so,h.cz,l,um,ut,hmin,hg,ie,hk,lmu,wax0,wax2,j]
   ·rcases h.vCases with j|⟨j,u5,u6,u7,u8,u2⟩
    ·rcases h.cash67 with u0|⟨u0,u3⟩;obtain s|s:=step53 w 1;obtain o|o:=step53 e 0;linarith only[ζ,m,h.q.hr,h.bi,h.cz,l,ut,uk,hmin,ie,hs,g0x0,wax0,wax1,j,u0,o];linarith only[ζ,m,h.bi,h.so,h.cz,l,re,ut,hmin,hk,g0x0,wax0,wax1,j,u0,s,o];linarith only[ζ,m,n,x,d,h.bi,h.so,h.cz,l,ut,hmin,hk,g0x0,wax0,wax1,u0,s];rcases h.uCases with s|⟨s,u9,u4,v0,v1⟩;linarith only[ζ,m,n,d,h.bi,h.so,h.cz,l,re,hmin,hk,g0x0,wax0,wax1,j,u0,s];obtain o|o:=h.byT74 1;linarith only[ζ,m,n,d,h.bi,h.cz,l,uk,hmin,hk,g0x0,wax0,wax1,j,u3,s,u4,o];linarith only[ζ,m,n,x,d,h.bi,h.cz,l,uk,ue,hmin,hk,g0x0,wax0,wax1,s,o]
    ·have vr:=hv j
     linarith only[ζ,m,n,d,h.bi,h.cz,l,u1,hmin,hk,hs,g0x0,wax0,wax1,j,u2,vr]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[ζ,n,x,d,h.q.ha,h.bi,h.so,h.cz,l,u1,av,cm,hmin,hk,hX,lmu,xmu,g0x0,j];linarith only[ζ,n,h.bi,h.so,h.cz,l,re,ut,uk,ue,cm,hmin,ie,hk,lmu,xmu,g0x0,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have l:=h.q.he.2
  have n:=h.q.hc
  have s:=h.q.hX
  have o:=high.w5
  have d:=h.q.hv.1
  have v3:=h.q.hv.2
  have v7:=h.pay.floor
  have y2:=h.q.hi
  have y4:=h.q.ha
  have y5:=h.q.hL
  have w1:=h.pay.pos
  have w9:=h.pay.pole.1
  have k0:=high.w2
  have k1:=h.q.hp
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=k1;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=k1;have:=j;omega
  have htri:2∣3*r-2*G-e:=by have:=k1;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=k1;omega
  have hrp:2∣r-G-e:=by have:=k1;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[d,v3,y4,h.b0,h.so,hmin,hg,hw,j,wax0]
   ·linarith only[d,v3,y4,h.b0,h.so,hmin,hg,hw,j,wax0]
   ·linarith only[ζ,n,s,l,d,h.so,h.cz,w1,ut,av,hmin,hg,ie,la,hw,j,wax0,wax1]
   ·linarith only[ζ,n,y5,s,l,d,y4,h.bi,h.cz,w1,w9,av,hmin,hg,ie,la,j,wax0]
   ·linarith only[ζ,n,l,d,v3,y4,h.bi,h.cz,w1,w9,av,hmin,hg,la,j,wax0,wax1,wax2]
   ·obtain t|t:=ubV hgre (by decide) (-101);obtain m|m:=ubV hkpe (by decide) 334;linarith only[ζ,n,y5,l,d,v3,h.bi,h.cz,w1,ut,av,hg,la,j,wax0,wax1,t,m];obtain y3|y3:=ubV hgap (by decide) 309;linarith only[ζ,n,y5,l,v3,h.bi,h.so,h.cz,w1,ut,av,hg,la,j,wax0,wax1,m,y3];obtain u1|u1:=ubV hkpe (by decide) 335;linarith only[d,y4,h.b0,h.so,ie,t,y3,u1];obtain x|x:=ubV hgre (by decide) (-102);obtain y6|y6:=ubV hwke (by decide) 2023;rcases h.uCases with y0|⟨y0,l1,l2,m2,m3⟩;rcases h.vCases with v4|⟨v4,l3,m4,m5,m6,m7⟩;linarith only[ζ,n,y5,l,v3,h.bi,h.cz,w1,w9,hg,la,j,wax0,wax1,x,y6,y0,v4];linarith only[ζ,n,y5,l,v3,h.bi,h.so,h.cz,w1,w9,hg,j,wax0,wax1,y3,y0,v4,l3];linarith only[ζ,n,y5,l,d,v3,h.bi,h.so,h.cz,w1,um,hg,j,wax0,wax1,y3,l1,l2];obtain y0|y0:=step53 G 2076;linarith only[ζ,n,y5,l,h.bi,h.so,h.cz,w1,ut,av,hg,ie,la,j,wax0,wax1,y6,y0];obtain v4|v4:=ubV hwke (by decide) 2024;linarith only[j,g0x0,wax0,x,y0,v4];obtain u7|u7:=ubS k1 (by decide) 726;linarith only[hg,j,wax0,x,v4,u7];obtain u9|u9:=ubV hgap (by decide) 312;linarith only[ζ,n,y5,l,v3,h.bi,h.so,h.cz,w1,ut,av,hg,la,j,wax0,wax1,u7,u9];obtain u8|u8:=ubV hgre (by decide) (-103);linarith only[ζ,n,y5,l,d,v3,y4,h.bi,h.cz,w1,w9,av,hg,la,j,wax0,wax1,u8];linarith only[ζ,n,y5,l,d,v3,y4,h.cz,w1,w9,av,hg,la,j,wax0,wax1,u9,u8];linarith only[ζ,n,y5,l,d,v3,y4,h.cz,w1,w9,av,hg,la,j,wax0,wax1,u1,x];linarith only[ζ,n,y5,l,d,y4,h.cz,w1,w9,av,hmin,hg,ie,la,j,wax0,wax1,t]
   ·rcases h.ubv high with ⟨t,u2⟩|⟨t,u2,w8,w3⟩|⟨t,u2,w8,w3⟩|⟨t,u2,w8,w3,k7⟩|⟨t,u2,w8,w3,k7⟩
    ·rcases h.cash67 with m|⟨m,y1⟩
     ·exact p1 Y8 0 t m
     ·obtain y3|y3:=h.byT74 686
      ·rcases h.uCases with u1|⟨u1,m8,l4,m9,n0⟩;linarith only[ζ,n,s,l,d,h.bi,h.cz,hmin,ie,lm,j,k0,g0x0,wax0,wax1,y1,y3,u1];obtain x|x:=step53 r 1366;linarith only[d,v3,hmin,hg,ie,lm,l4,x];linarith only[ζ,n,s,d,v3,h.bi,h.cz,v7,um,ie,lm,j,g0x0,wax0,wax1,y1,y3,x]
      ·obtain u1|u1:=ubV h4 (by decide) 768;linarith only[ζ,n,s,l,d,v3,h.bi,h.cz,v7,av,lm,j,k0,g0x0,wax0,wax1,y3,u1];obtain x|x:=ubV hgap (by decide) 342;rcases h.uCases with y6|⟨y6,n1,l5,n2,n3⟩;linarith only[ζ,n,s,l,d,h.bi,h.cz,v7,ie,lm,j,g0x0,wax0,wax1,y1,u1,x,y6];obtain y0|y0:=ubV hkpe (by decide) 428;linarith only[ζ,n,s,d,h.bi,h.cz,v7,um,ie,lm,j,g0x0,wax0,wax1,y3,u1,l5,y0];linarith only[ζ,n,s,l,d,v3,h.bi,h.cz,v7,um,lm,j,g0x0,wax0,wax1,y1,x,y0];obtain y6|y6:=ubV hwke (by decide) 2224;linarith only[l,d,v3,y4,lm,j,g0x0,wax0,x,y6];obtain y0|y0:=ubV hkpe (by decide) 428;linarith only[d,y4,ie,lm,j,g0x0,wax0,x,y6,y0];obtain v4|v4:=ubV hgap (by decide) 343;rcases h.uCases with u7|⟨u7,n4,l6,n5,n6⟩;linarith only[ζ,n,s,l,d,v3,h.bi,h.cz,v7,lm,j,g0x0,wax0,wax1,y1,y0,v4,u7];linarith only[ζ,n,s,l,d,v3,h.bi,h.cz,v7,um,lm,j,g0x0,wax0,wax1,y1,x,l6];obtain u7|u7:=ubV hkpe (by decide) 429;linarith only[d,v3,y4,ie,lm,j,g0x0,wax0,v4,u7];obtain u9|u9:=ubV hgap (by decide) 344;rcases h.uCases with u8|⟨u8,n7,l7,n8,n9⟩;linarith only[ζ,n,s,l,d,v3,h.bi,h.cz,v7,lm,j,g0x0,wax0,wax1,y1,u7,u9,u8];linarith only[ζ,n,s,l,d,v3,h.bi,h.cz,v7,um,lm,j,g0x0,wax0,wax1,y1,v4,l7];obtain u8|u8:=ubV hwke (by decide) 2237;linarith only[l,d,v3,y4,lm,j,g0x0,wax0,u9,u8];obtain v0|v0:=h.byH74 129;linarith only[j,g0x0,wax0,u9,u8,v0];obtain u3|u3:=ubV hkpe (by decide) 433;linarith only[h.q.he.1,d,y4,ie,lm,j,g0x0,wax0,v0,u3];obtain v5|v5:=ubV hgap (by decide) 347;rcases h.uCases with u5|⟨u5,q0,l8,q1,q2⟩;linarith only[ζ,n,s,d,v3,h.bi,h.cz,v7,ie,lm,j,g0x0,wax0,wax1,y1,v0,v5,u5];linarith only[ζ,n,s,l,d,v3,h.bi,h.cz,v7,um,lm,j,g0x0,wax0,wax1,y1,v0,l8];obtain u5|u5:=ubV hkpe (by decide) 434;linarith only[d,v3,y4,ie,lm,j,g0x0,wax0,v5,u5];obtain v2|v2:=ubV hrp (by decide) (-349);obtain u4|u4:=ubV hwke (by decide) 2263;linarith only[l,d,v3,y4,lm,g0x0,wax0,v2,u4];obtain u6|u6:=h.byH74 130;linarith only[g0x0,wax0,v2,u4,u6];obtain v8|v8:=h.byT74 702;linarith only[ζ,n,s,d,v3,h.bi,h.cz,v7,av,ie,lm,j,g0x0,wax0,wax1,y1,u6,v8];obtain v1|v1:=ubV h4 (by decide) 786;linarith only[ζ,n,s,l,d,v3,h.bi,h.cz,v7,av,lm,j,k0,g0x0,wax0,wax1,v8,v1];obtain v9|v9:=ubV hkpe (by decide) 437;linarith only[h.q.he.1,d,y4,ie,lm,j,g0x0,wax0,v1,v9];obtain v6|v6:=ubS k1 (by decide) 699;linarith only[l,hg,j,wax0,v1,v9,v6];obtain y9|y9:=ubV hwke (by decide) 2276;rcases h.uCases with y8|⟨y8,q3,l9,q4,q5⟩;linarith only[ζ,n,s,d,v3,h.bi,h.cz,v7,ie,lm,j,g0x0,wax0,wax1,y1,v6,y9,y8];linarith only[ζ,n,s,l,d,v3,h.bi,h.cz,v7,um,lm,j,g0x0,wax0,wax1,y1,v6,l9];obtain y8|y8:=ubV hkpe (by decide) 438;linarith only[ζ,n,s,d,h.bi,h.cz,v7,av,yn,ya,ie,j,k0,g0x0,wax0,wax1,v8,y9,y8];obtain w0|w0:=ubV hgap (by decide) 351;linarith only[ζ,n,s,l,d,h.bi,h.cz,v7,av,ie,lm,j,g0x0,wax0,wax1,y1,y8,w0];obtain w4|w4:=ubV hkpe (by decide) 439;linarith only[d,v3,y4,ie,lm,j,g0x0,wax0,w0,w4];obtain w6|w6:=ubV hgap (by decide) 352;linarith only[ζ,n,s,l,d,h.bi,h.cz,v7,av,ie,lm,j,g0x0,wax0,wax1,y1,w4,w6];obtain w7|w7:=ubV hwke (by decide) 2289;linarith only[l,d,v3,y4,lm,j,g0x0,wax0,w6,w7];obtain k3|k3:=h.byH74 132;linarith only[j,g0x0,wax0,w6,w7,k3];obtain k8|k8:=ubV hgap (by decide) 355;linarith only[ζ,n,s,l,d,h.bi,h.cz,v7,av,ie,lm,j,g0x0,wax0,wax1,y1,k3,k8];linarith only[ζ,n,s,l,d,h.bi,h.cz,v7,av,ie,lm,j,k0,g0x0,wax0,wax1,y1,k8];rcases h.uCases with u4|⟨u4,q6,m0,q7,q8⟩;linarith only[ζ,n,s,l,d,h.bi,h.cz,v7,ie,lm,j,g0x0,wax0,wax1,y1,u5,v2,u4];linarith only[ζ,n,s,l,d,v3,h.bi,h.cz,v7,um,lm,j,g0x0,wax0,wax1,y1,v5,m0]
    ·obtain m|m:=step53 p 6773;linarith only[ζ,n,s,d,v3,h.bi,h.cz,ut,hmin,ie,j,g0x0,wax0,wax1,t,w8,w3,m];obtain y3|y3:=h.byH74 128;linarith only[ζ,n,s,l,y4,h.bi,h.cz,ut,av,ie,lm,g0x0,wax0,wax1,t,w8,m,y3];linarith only[ζ,n,s,d,v3,y4,h.bi,h.cz,ut,ie,j,g0x0,wax0,wax1,t,w8,w3,y3]
    ·rcases h.vCases with m|⟨m,y1,k5,k2,l0,q9⟩
     ·rcases h.ueM high with ⟨y3,k4⟩|y3|⟨y3,k4,k9,u0⟩|⟨y3,k4,k9,u0⟩
      ·exact p1 Y8 1 t y3
      ·linarith only[ζ,n,s,l,h.bi,h.cz,ut,hmin,lm,j,g0x0,wax0,wax1,t,u2,w3,m,y3]
      ·linarith only[ζ,n,s,l,h.bi,h.cz,ut,hmin,j,g0x0,wax0,wax1,t,u2,m,k4,k9,u0]
      ·obtain u1|u1:=step53 b 0
       ·obtain x|x:=step53 i 0
        ·obtain y6|y6:=ubV hkpe (by decide) 582
         ·obtain y0|y0:=step53 p 2770
          ·linarith only[ζ,n,s,h.cz,ut,hmin,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,y6,y0]
          ·obtain v4|v4:=step53 k 1768
           ·obtain u7|u7:=ubV hkpe (by decide) 580;obtain u9|u9:=ubS (ubj a) (by decide) 274;obtain u8|u8:=ubV hgap (by decide) 189;linarith only[y2,ay,hmin,wax0,u2,m,v4,u9,u8];obtain v0|v0:=step53 p 2848;obtain u3|u3:=ubV hwke (by decide) 2370;linarith only[l,j,o,g0x0,wax0,m,u0,x,u8,v0,u3];linarith only[j,o,g0x0,wax0,m,u0,x,v4,u8,v0,u3];obtain u3|u3:=step53 a 546;obtain v5|v5:=ubV htri (by decide) 454;obtain u5|u5:=ubV hgap (by decide) 190;linarith only[y2,hmin,hg,j,u2,m,v5,u5];obtain v2|v2:=step53 p 2874;obtain u4|u4:=ubV hwke (by decide) 2369;linarith only[l,j,o,g0x0,wax0,m,u0,x,u5,v2,u4];obtain u6|u6:=ubV hgre (by decide) (-452);linarith only[j,o,g0x0,wax0,u2,m,x,v4,u5,u6];linarith only[l,j,o,g0x0,wax0,m,u0,x,v2,u4,u6];obtain u4|u4:=ubV htri (by decide) 451;obtain u6|u6:=ubV hrp (by decide) (-192);obtain v8|v8:=step53 p 2900;obtain v1|v1:=ubV hwke (by decide) 2368;linarith only[l,j,o,g0x0,wax0,m,u0,x,u6,v8,v1];obtain v9|v9:=ubV hgre (by decide) (-449);linarith only[j,o,g0x0,wax0,m,u0,x,v4,u6,v8,v9];linarith only[l,j,o,g0x0,wax0,m,u0,x,v8,v1,v9];obtain v1|v1:=step53 k 1766;obtain v9|v9:=ubV hkpe (by decide) 575;linarith only[ζ,n,s,l,h.cz,ut,hmin,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,v9];linarith only[hmin,j,o,g0x0,wax0,u2,m,x,v1,v9];obtain v9|v9:=ubV hwke (by decide) 2368;obtain v6|v6:=ubV h4 (by decide) 768;linarith only[ζ,n,s,l,y2,h.cz,ut,hg,j,wax1,t,m,u0,u1,u6,v1,v9,v6];linarith only[ζ,n,s,l,h.cz,ut,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,v9,v6];obtain v6|v6:=ubS k1 (by decide) 832;obtain y9|y9:=ubV h4 (by decide) 768;linarith only[v9,v6,y9];linarith only[ζ,n,s,h.cz,ut,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,v4,v9,y9];linarith only[o,g0x0,wax0,u2,m,x,v4,u6,v6];linarith only[y2,hmin,hg,u2,m,u4,u6];obtain u6|u6:=h.byH74 128;linarith only[ζ,n,s,l,y2,h.cz,ut,o,g0x0,wax0,wax1,t,m,u1,v2,u4,u6];linarith only[ie,o,g0x0,wax0,u2,x,v4,u4,u6];linarith only[ζ,n,s,l,y2,h.cz,ut,hmin,j,g0x0,wax0,wax1,t,m,u0,u1,u3,v5];linarith only[ζ,n,s,l,y2,h.cz,ut,j,o,g0x0,wax0,wax1,t,m,u1,v4,v0,u3];obtain u8|u8:=step53 p 2822;linarith only[ζ,n,s,h.cz,ut,hmin,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,u7,u8];obtain v0|v0:=step53 k 1767;linarith only[ya,hmin,j,o,g0x0,wax0,u2,m,x,u9,v0];obtain u3|u3:=h.byH74 128;linarith only[ζ,n,s,l,y2,h.cz,ut,j,g0x0,wax0,wax1,t,m,u0,u1,u7,v0,u3];linarith only[ya,ie,j,o,g0x0,wax0,u2,x,v4,u9,u3];linarith only[hmin,j,o,g0x0,wax0,u2,m,x,v4,u7]
           ·obtain u7|u7:=ubV hwke (by decide) 2373;obtain u9|u9:=ubV h4 (by decide) 768;linarith only[ζ,n,s,l,y2,h.cz,ut,hmin,hg,j,wax1,t,m,u0,u1,v4,u7,u9];obtain u8|u8:=ubV hgre (by decide) (-455);linarith only[hg,j,wax0,u7,u9,u8];obtain v0|v0:=ubV hkpe (by decide) 579;obtain u3|u3:=ubV htri (by decide) 453;obtain v5|v5:=ubS (ubj a) (by decide) 271;obtain u5|u5:=ubV hgap (by decide) 191;linarith only[ζ,n,s,y2,h.cz,ut,ay,hg,j,wax1,t,u2,m,u0,u1,u9,u3,v5,u5];obtain v2|v2:=ubV htri (by decide) 450;obtain u4|u4:=h.byH74 128;linarith only[wax0,u9,u4];linarith only[ζ,n,s,l,h.cz,ut,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,u7,u4];obtain u4|u4:=ubV hkpe (by decide) 578;linarith only[j,g0x0,wax0,u7,u5,v2,u4];linarith only[l,hg,j,wax0,u7,u5,u4];obtain u5|u5:=h.byH74 128;linarith only[wax0,u9,u5];linarith only[l,ya,hg,j,o,wax0,x,u7,v5,u5];linarith only[ζ,n,s,h.cz,ut,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,u9,v0,u3];linarith only[l,hg,j,wax0,u7,u8,v0];obtain u9|u9:=ubV hrp (by decide) (-188);obtain u8|u8:=ubV hkpe (by decide) 581;obtain v0|v0:=ubV htri (by decide) 459;obtain u3|u3:=h.byH74 128;linarith only[y2,g0x0,wax0,u2,m,u7,v0,u3];linarith only[ζ,n,s,l,h.cz,ut,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,u8,u3];linarith only[ζ,n,s,h.cz,ut,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,u7,u8,v0];obtain v0|v0:=ubV htri (by decide) 462;obtain u3|u3:=ubS k1 (by decide) 837;linarith only[l,hg,j,wax0,u8,v0,u3];obtain v5|v5:=step53 p 2840;obtain u5|u5:=h.byH74 128;linarith only[g0x0,u9,u3,u5];linarith only[j,o,g0x0,wax0,u2,m,u0,x,y6,v5,u5];obtain u5|u5:=h.byH74 128;linarith only[g0x0,u9,u3,u5];obtain v2|v2:=step53 p 2910;linarith only[ζ,n,s,h.cz,ut,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,y6,u5,v2];obtain u4|u4:=h.byH74 129;linarith only[ζ,n,s,l,y2,h.cz,ut,j,o,g0x0,wax0,wax1,t,m,u1,u8,v2,u4];linarith only[ζ,n,s,l,h.cz,ut,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,y6,u4];linarith only[y2,j,g0x0,wax0,u2,m,y6,u9,v0];linarith only[ζ,n,s,h.cz,ut,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,y6,u7,u9]
         ·obtain y0|y0:=ubV hgre (by decide) (-465)
          ·obtain v4|v4:=ubV hkpe (by decide) 583
           ·linarith only[ζ,n,s,h.cz,v7,ut,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,y0,v4]
           ·obtain u7|u7:=ubV htri (by decide) 466
            ·obtain u9|u9:=ubV hgap (by decide) 187;linarith only[l,hg,j,wax0,v4,u7,u9];obtain u8|u8:=ubV hwke (by decide) 2384;linarith only[j,g0x0,wax0,y0,u9,u8];obtain v0|v0:=ubS (ubj a) (by decide) 279;linarith only[ζ,n,s,y2,h.cz,ut,ay,j,g0x0,wax0,wax1,t,u2,m,u0,u1,y0,u8,v0];linarith only[l,ya,j,o,x,u7,v0]
            ·obtain u9|u9:=ubV hkpe (by decide) 584
             ·linarith only[ζ,n,s,h.cz,v7,ut,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,u7,u9]
             ·obtain u8|u8:=ubV hgap (by decide) 187
              ·linarith only[ζ,n,s,l,h.cz,v7,ut,j,o,g0x0,wax0,wax1,t,m,u1,x,u9,u8]
              ·obtain v0|v0:=ubV hkpe (by decide) 585
               ·linarith only[y2,j,g0x0,wax0,u2,m,u7,u8,v0]
               ·obtain u3|u3:=ubV hgre (by decide) (-467)
                ·obtain v5|v5:=ubV hwke (by decide) 2389;linarith only[j,g0x0,wax0,u8,u3,v5];obtain u5|u5:=ubV hkpe (by decide) 586;linarith only[y2,j,g0x0,wax0,u2,m,u3,v5,u5];obtain v2|v2:=h.byH74 129;linarith only[ζ,n,s,l,h.cz,v7,ut,j,o,g0x0,wax0,wax1,t,m,u1,x,u5,v2];obtain u4|u4:=ubV hrp (by decide) (-190);obtain u6|u6:=ubS (ubj a) (by decide) 282;obtain v8|v8:=ubV hgre (by decide) (-470);linarith only[ζ,n,s,y2,h.cz,ut,ay,j,g0x0,wax0,wax1,t,u2,m,u0,u1,v2,u6,v8];obtain v1|v1:=ubV hgap (by decide) 190;linarith only[hg,j,v2,v8,v1];obtain v9|v9:=ubS (ubj a) (by decide) 280;linarith only[ζ,n,s,y2,h.cz,ut,ay,j,g0x0,wax0,wax1,t,u2,m,u0,u1,u3,v2,v9];obtain v6|v6:=step53 p 2842;obtain y9|y9:=ubV hwke (by decide) 2409;linarith only[l,j,o,g0x0,wax0,m,u0,x,v1,v6,y9];obtain y8|y8:=ubV htri (by decide) 468;linarith only[l,j,o,g0x0,wax0,m,u0,x,v6,y9,y8];obtain w0|w0:=ubV hwke (by decide) 2411;linarith only[l,j,g0x0,wax0,v1,y8,w0];obtain w4|w4:=h.byH74 130;linarith only[j,g0x0,wax0,v1,w0,w4];exact FQ.f11 Y20 0 l ay j o g0x0 wax0 m u0 x u6 v6 w4;obtain y9|y9:=h.byH74 130;linarith only[ζ,n,s,l,y2,h.cz,ut,j,o,g0x0,wax0,wax1,t,m,u1,u3,v6,y9];linarith only[ζ,n,s,l,h.cz,ut,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,v8,y9];obtain v8|v8:=ubV hwke (by decide) 2410;linarith only[l,ya,j,o,g0x0,wax0,x,u4,u6,v8];obtain v1|v1:=ubV hgre (by decide) (-471);obtain v9|v9:=ubV hwke (by decide) 2412;linarith only[j,g0x0,wax0,u4,v1,v9];obtain v6|v6:=h.byH74 130;linarith only[g0x0,wax0,u4,v9,v6];obtain y9|y9:=ubS (ubj a) (by decide) 285;obtain y8|y8:=ubV hgre (by decide) (-475);linarith only[ζ,n,s,y2,h.cz,ut,ay,j,g0x0,wax0,wax1,t,u2,m,u0,u1,v6,y9,y8];obtain w0|w0:=ubV hkpe (by decide) 595;obtain w4|w4:=ubS (ubj a) (by decide) 283;obtain w6|w6:=ubV hgap (by decide) 192;linarith only[ζ,n,s,y2,h.cz,ut,ay,j,g0x0,wax0,wax1,t,u2,m,u0,u1,v6,w4,w6];linarith only[y2,j,g0x0,wax0,u2,m,v1,w0,w6];obtain w6|w6:=step53 p 2852;linarith only[ζ,n,s,h.cz,ut,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,v6,w0,w6];obtain w7|w7:=step53 k 1809;linarith only[ya,j,o,g0x0,wax0,u2,m,x,v6,w4,w7];obtain k3|k3:=h.byH74 131;linarith only[ζ,n,s,l,y2,h.cz,ut,j,g0x0,wax0,wax1,t,m,u0,u1,w0,w7,k3];linarith only[h.q.he.1,ya,ie,j,o,g0x0,wax0,u2,w0,w4,k3];obtain w4|w4:=ubV hrp (by decide) (-192);obtain w6|w6:=ubV htri (by decide) 474;obtain w7|w7:=ubS k1 (by decide) 857;linarith only[l,hg,j,wax0,w0,w6,w7];linarith only[ζ,n,s,l,h.cz,ut,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,w6,w7];obtain w7|w7:=ubV hkpe (by decide) 596;linarith only[j,g0x0,wax0,y8,w4,w6,w7];linarith only[ζ,n,s,l,h.cz,ut,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,y8,w7];linarith only[hg,j,v6,y8,w4];obtain y8|y8:=h.byH74 131;obtain w0|w0:=ubV hgre (by decide) (-476);linarith only[ζ,n,s,h.cz,v7,ut,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,y8,w0];linarith only[l,ya,j,o,x,y9,w0];linarith only[ζ,n,s,l,h.cz,v7,ut,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,y8];linarith only[l,ya,j,o,x,u6,v1];linarith only[ζ,n,s,h.cz,v7,ut,j,o,g0x0,wax0,wax1,t,u2,m,u1,x,v2,u4]
                ·obtain v5|v5:=ubV hgap (by decide) 188;linarith only[l,hg,j,wax0,v0,u3,v5];obtain u5|u5:=ubV hwke (by decide) 2393;linarith only[l,j,g0x0,wax0,u7,v5,u5];obtain v2|v2:=h.byH74 129;linarith only[j,g0x0,wax0,u3,u5,v2];obtain u4|u4:=ubV hkpe (by decide) 589;linarith only[j,g0x0,wax0,u7,u3,v2,u4];obtain u6|u6:=ubV hgap (by decide) 191;linarith only[hg,j,u3,v2,u6];obtain v8|v8:=ubV hkpe (by decide) 590;linarith only[j,g0x0,wax0,u7,u3,u6,v8];obtain v1|v1:=ubV hgap (by decide) 192;linarith only[l,hg,j,wax0,u3,v8,v1];linarith only[ζ,n,s,l,h.cz,ut,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,u7,v1]
          ·obtain v4|v4:=ubS k1 (by decide) 838;linarith only[l,hg,j,wax0,y6,y0,v4];obtain u7|u7:=ubV hgap (by decide) 187;linarith only[y0,v4,u7];obtain u9|u9:=ubV hwke (by decide) 2379;linarith only[j,g0x0,wax0,v4,u7,u9];obtain u8|u8:=ubV hkpe (by decide) 583;obtain v0|v0:=step53 p 2814;obtain u3|u3:=h.byH74 128;linarith only[j,g0x0,wax0,u7,u9,u3];linarith only[j,o,g0x0,wax0,u2,m,u0,x,u8,v0,u3];obtain u3|u3:=h.byH74 128;linarith only[j,g0x0,wax0,u7,u9,u3];obtain v5|v5:=step53 p 2884;linarith only[ζ,n,s,h.cz,ut,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,u8,u3,v5];obtain u5|u5:=h.byH74 129;linarith only[ζ,n,s,l,y2,h.cz,ut,j,o,g0x0,wax0,wax1,t,m,u1,y6,v5,u5];linarith only[ζ,n,s,l,h.cz,ut,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,u8,u5];obtain v0|v0:=step53 p 2788;linarith only[l,j,o,g0x0,wax0,m,u0,x,y0,u7,v0];obtain u3|u3:=h.byH74 128;linarith only[j,g0x0,wax0,u7,u9,u3];obtain v5|v5:=ubV hgap (by decide) 189;linarith only[hg,j,y0,u3,v5];obtain u5|u5:=ubS (ubj a) (by decide) 277;obtain v2|v2:=ubV hgap (by decide) 190;linarith only[ζ,n,s,y2,h.cz,ut,ay,j,g0x0,wax0,wax1,t,u2,m,u0,u1,u3,u5,v2];obtain u4|u4:=step53 p 2858;obtain u6|u6:=ubV hwke (by decide) 2389;linarith only[l,j,o,g0x0,wax0,m,u0,x,v2,u4,u6];obtain v8|v8:=ubV hgre (by decide) (-460);obtain v1|v1:=ubV hwke (by decide) 2391;linarith only[j,g0x0,wax0,v2,v8,v1];obtain v9|v9:=ubS (ubj a) (by decide) 276;exact FQ.f11 Y20 1 ay j o g0x0 wax0 u2 m u0 u4 v8 v1 v9;obtain v6|v6:=h.byH74 129;linarith only[j,g0x0,wax0,v2,v1,v6];exact FQ.f11 Y20 2 l ay j o g0x0 wax0 m u0 x u5 u4 v6;linarith only[l,j,o,g0x0,wax0,m,u0,x,u4,u6,v8];obtain u6|u6:=h.byH74 129;linarith only[ζ,n,s,l,y2,h.cz,ut,j,o,g0x0,wax0,wax1,t,m,u1,u8,u4,u6];linarith only[ζ,n,s,l,h.cz,ut,ay,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,u5,u6];obtain v2|v2:=step53 p 2832;obtain u4|u4:=ubV hwke (by decide) 2390;linarith only[l,j,o,g0x0,wax0,m,u0,x,v5,v2,u4];obtain u6|u6:=ubV hgre (by decide) (-463);obtain v8|v8:=ubV hwke (by decide) 2392;linarith only[j,g0x0,wax0,v5,u6,v8];obtain v1|v1:=h.byH74 129;linarith only[j,g0x0,wax0,v5,v8,v1];linarith only[l,j,o,g0x0,wax0,m,u0,x,y0,v2,v1];linarith only[l,j,o,g0x0,wax0,m,u0,x,v2,u4,u6];obtain u4|u4:=step53 k 1781;linarith only[ya,j,o,g0x0,wax0,u2,m,x,u3,u5,u4];obtain u6|u6:=h.byH74 129;linarith only[ζ,n,s,l,y2,h.cz,ut,j,g0x0,wax0,wax1,t,m,u0,u1,v5,u4,u6];obtain v8|v8:=step53 p 2868;linarith only[l,j,o,g0x0,wax0,m,u0,x,y0,u6,v8];obtain v1|v1:=step53 a 558;obtain v9|v9:=ubV htri (by decide) 464;obtain v6|v6:=ubV hgap (by decide) 192;linarith only[y2,hg,j,u2,m,u6,v9,v6];linarith only[ζ,n,s,l,h.cz,ut,ya,j,o,g0x0,wax0,wax1,t,m,u0,u1,x,u5,v6];linarith only[ζ,n,s,l,y2,h.cz,ut,j,g0x0,wax0,wax1,t,m,u0,u1,u6,v1,v9];linarith only[l,j,o,x,y0,v1]
        ·exact FQ.f3 Y4 1 l u2 m x
       ·linarith only[l,h.bi,u2,m,u1]
     ·linarith only[l,y2,k0,w8,m,y1]
    ·linarith only[ζ,n,s,l,d,h.bi,h.cz,ut,hmin,ie,lm,j,g0x0,wax0,wax1,t,u2,w3]
    ·linarith only[ζ,n,s,l,d,h.bi,h.cz,ut,hmin,ie,lm,j,g0x0,wax0,wax1,t,u2,w3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.ubv high with ⟨t,u2⟩|⟨t,u2,w8,w3⟩|⟨t,u2,w8,w3⟩|⟨t,u2,w8,w3,k7⟩|⟨t,u2,w8,w3,k7⟩;linarith only[ζ,n,y5,s,l,d,h.bi,h.cz,v7,av,hmin,ie,lm,j,k0,g0x0,wax0,u2];linarith only[ζ,n,y5,s,d,v3,y4,h.bi,h.cz,ut,hmin,ie,j,g0x0,wax0,t,w8,w3];linarith only[ζ,n,y5,s,l,h.bi,h.cz,v7,ut,hmin,ie,j,o,g0x0,wax0,t,u2,w3];linarith only[ζ,n,y5,s,l,d,h.bi,h.cz,ut,hmin,ie,lm,j,g0x0,wax0,t,u2,w3];linarith only[ζ,n,y5,s,l,d,h.bi,h.cz,ut,hmin,ie,lm,j,g0x0,wax0,t,u2,w3]
    ·linarith only[ζ,n,y5,s,l,d,h.bi,h.cz,v7,ut,av,hmin,ie,lm,j,k0,g0x0,ge8]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with t|⟨t,u2⟩|t;linarith only[ζ,y5,s,l,d,y4,h.bi,h.cz,w1,w9,av,hmin,ie,la,j,g0x0,g0x1,t];linarith only[ζ,s,l,d,y4,h.bi,h.cz,w1,w9,av,hmin,ie,la,j,g0x0,g0x1,t,u2];rcases h.ubv high with ⟨m,y1⟩|⟨m,y1,k5,k2⟩|⟨m,y1,k5,k2⟩|⟨m,y1,k5,k2,l0⟩|⟨m,y1,k5,k2,l0⟩;rcases h.cash67 with y3|⟨y3,k4⟩;exact p1 Y8 0 m y3;linarith only[ζ,y5,s,l,d,h.bi,h.cz,v7,av,hmin,ie,lm,j,k0,g0x0,g0x1,t,k4];linarith only[ζ,y5,s,d,v3,y4,h.bi,h.cz,ut,hmin,ie,j,g0x0,g0x1,t,m,k5,k2];rcases h.vCases with y3|⟨y3,k4,k9,u0,s0,s1⟩;linarith only[ζ,y5,s,l,h.bi,h.cz,v7,ut,hmin,j,o,g0x0,g0x1,t,m,y1,k2,y3];linarith only[l,y2,k0,k5,y3,k4];linarith only[ζ,y5,s,l,d,h.bi,h.cz,ut,hmin,ie,lm,j,g0x0,g0x1,t,m,y1,k2];linarith only[ζ,y5,s,l,d,h.bi,h.cz,ut,hmin,ie,lm,j,g0x0,g0x1,t,m,y1,k2]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with t|⟨t,u2,w8⟩|t;linarith only[ζ,y5,s,l,d,y4,h.bi,h.cz,w1,w9,av,cm,hmin,ie,la,j,g0x0,t];linarith only[ζ,l,d,v3,y4,h.bi,h.cz,w1,w9,av,cm,hmin,la,j,g0x0,t,u2,w8];linarith only[ζ,y5,s,l,d,h.bi,h.cz,v7,ut,av,cm,hmin,ie,lm,j,k0,g0x0,t]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   linarith only[ζ,y5,s,l,d,h.bi,h.cz,w1,w9,ut,av,cm,hmin,ie,la,j,k0,g0x1]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofG25663x474taltr5

section ProofsLocalPay72PriceProofG25663x398taltr7
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C18:List FQ.C:=[⟨[X1lu,X3ts,X3tt,X3tu],[12,4,4,1]⟩]
private theorem K1z:FQ.allOk 5 C18=true:=by decide +kernel
@[reducible] private noncomputable def C19:List FQ.C:=[⟨[X1hz,X1qp,X236,X237,X1qq],[4,1,4,4,10]⟩,⟨[Xw,X7,X7y,X7z,X7f,X60],[2,1,1,1,-3,1]⟩,⟨[Xw,X7,X22,X1f,Xgp,X338,X3tv],[5,3,3,3,1,4,6]⟩]
private theorem K1n:FQ.allOk 6 C19=true:=by decide +kernel
@[reducible] private noncomputable def C1a:List FQ.C:=[⟨[X6p,Xc5,X2dt,X2du,X2dv,X2dw],[-4,15,-3,4,23,12]⟩,⟨[X15e,Xbq,X2dx,X2dy,X2dz,X2e0],[10,-5,2,5,8,23]⟩,⟨[X6p,Xc5,Xhj,X239,X23a,X19i],[2,4,1,2,4,10]⟩,⟨[Xw,Xe7,Xta,Xy9,X23b,X23c,X23d],[12,6,-3,1,1,3,6]⟩,⟨[X6p,Xc5,Xhj,X23e,X23f,X23g],[2,4,1,2,4,10]⟩,⟨[Xw,X7,X1ek,X1ia,X1ib,X1el,X3tw,X3tx],[24,44,11,22,4,22,17,16]⟩,⟨[Xw,X7,X1ek,X1ia,X1ib,X1el,X3ty,X3tz],[24,44,11,22,4,22,17,16]⟩,⟨[Xw,X7,X1ek,X1ia,X1ib,X1el,X3u0,X3u1],[24,44,11,22,4,22,17,16]⟩,⟨[Xw,X7,X1ek,X1ia,X1ib,X1el,X3u2,X3u3],[24,44,11,22,4,22,17,16]⟩,⟨[Xw,X7,X1ek,X1ia,X1ib,X1el,X3u4,X3u5],[152,76,11,22,4,38,49,16]⟩,⟨[Xw,X7,X1ek,X1ia,X1ib,X1el,X3u6,X3u7],[152,76,11,22,4,38,49,16]⟩,⟨[Xw,X7,X1ek,X1ia,X1ib,X1el,X3u8,X3u9],[10,5,22,44,8,27,17,49]⟩,⟨[Xw,X7,X1ek,X1ia,X1ib,X1el,X3ua,X3ub],[56,28,11,22,4,22,17,16]⟩,⟨[X6p,Xza,X3uc,X3ud,X3ue,X19i],[2,4,4,2,1,19]⟩]
private theorem K15:FQ.allOk 7 C1a=true:=by decide +kernel
@[reducible] private noncomputable def C1b:List FQ.C:=[⟨[X1,X7,X22,X1f,X4f,Xrq,X12g,X12h,X1bp,X12i],[1,51,43,2,2,1,1,4,-1,1]⟩,⟨[X1,X7,X22,X1f,X4f,Xrq,X12g,X12h,X339,X12i],[1,51,43,2,2,2,1,4,-1,1]⟩,⟨[X1,X7,X22,X1f,X4f,Xrq,X12g,X12h,X33a,X12i],[1,51,43,2,2,3,1,4,1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,Xrq,Xnl,Xqa,Xou,X12j],[14,6,1,2,2,2,2,5,-1,1]⟩,⟨[X1,X1y,X5,X1f,X3k,Xrq,Xnl,Xqa,Xou,X12k],[14,6,1,2,2,1,2,5,-1,1]⟩,⟨[Xw,X7,X22,X1f,Xgp,X17a,Xms,Xmt,X23m,X23n],[25,15,15,15,5,13,6,-1,13,4]⟩,⟨[X1,X7,Xhz,X1l5,X1pc,Xms,Xmt,X23o,X23p,X23q],[15,15,15,5,16,12,-2,6,2,10]⟩,⟨[X1,X1y,X5,Xrx,X15g,Xw4,Xms,Xmt,X23r,X23s],[9,8,9,1,3,9,6,-1,5,4]⟩,⟨[Xw,X7,X22,X1f,Xgp,X17a,Xms,Xmt,X23t,X23u],[25,15,15,15,5,13,6,-1,13,4]⟩,⟨[X1,X7,X5,X17b,X1i2,Xw4,Xms,Xmt,X1jq,X23v],[16,12,12,12,4,12,8,-3,10,12]⟩,⟨[X1,X1y,X5,Xrx,X15g,Xw4,Xms,Xmt,X23w,X23x],[9,8,9,1,3,9,6,-1,5,4]⟩,⟨[Xw,X7,X22,X1f,Xgp,X1oa,X1vg,X23y,X23z],[25,15,15,15,5,6,-1,26,4]⟩,⟨[X1,X7,X5,X17b,X1i2,Xw4,Xms,Xmt,X240,X241],[12,9,9,9,3,9,6,-1,5,9]⟩,⟨[X1,X1y,X5,Xrx,X15g,Xw4,Xms,Xmt,X242,X243],[9,8,9,1,3,9,6,-1,5,4]⟩,⟨[Xw,X7,X22,X1f,Xgp,X17a,Xms,Xmt,X244,X245],[25,15,15,15,5,13,6,-1,13,4]⟩,⟨[Xw,X7,X22,X1f,Xgp,X1ha,X1q4,X1v0,X3uf,X3ug],[15,9,9,41,3,22,4,16,34,16]⟩]
private theorem Kv:FQ.allOk 9 C1b=true:=by decide +kernel
@[reducible] private noncomputable def C1c:List FQ.C:=[⟨[Xw,X7,X22,X1f,Xgp,X1ha,X1q4,X1v0,X3uh,X3ui],[15,9,9,41,3,22,4,16,34,16]⟩,⟨[Xw,X7,X22,X1f,Xgp,X1ha,X1q4,X338,X3uj],[20,12,12,12,4,33,6,49,24]⟩,⟨[Xw,X7,X22,X1f,Xgp,X1ha,X1q4,X3uk,X24h],[10,6,6,6,2,-8,3,12,49]⟩]
private theorem K1s:FQ.allOk 9 C1c=true:=by decide +kernel
@[reducible] private noncomputable def C1d:List FQ.C:=[⟨[Xw,X7,X22,Xe6,X33b,X33c,Xj7,X33d,X3ul,X3um],[40,84,84,55,110,20,30,2,5,4]⟩,⟨[Xw,X7,X22,Xe6,X33b,X33c,Xj7,X33d,X3un,X3uo],[40,84,84,55,110,20,30,2,5,4]⟩]
private theorem K1t:FQ.allOk 10 C1d=true:=by decide +kernel
@[reducible] private noncomputable def C1h:List FQ.C:=[⟨[Xr2,X0,X5j,X51,X9,X5,Xd,X6,X3,X17,X4e,Xm,Xf,Xee,Xu6,X10k,X4v,Xb4],[54,95471385102,101969135874,64892251818,589310569880,8615043346197,6019662468357,1591898211540,540,224417646570,130644444086,848594585700,1529095772220,582114469050,-412093330870,57723572268,35767074409,qB4]⟩,⟨[Xr2,X0,X5j,X51,X5,Xd,X6,X3,X2k,X8,X2,X4e,Xl,Xm,Xu6,X10k,X4v,Xh2],[3,qC3,qA8,qB5,271813460970,243625677395,qI6,30,97019078775,354049683,8767620900,65180617397,53899487275,qZ6,-51855370300,qA9,qI7,129358771500]⟩,⟨[Xr2,X0,X5j,X51,X9,X5,X6,X3,X2k,X2,X4e,Xl,Xf,Xu6,X10k,X4v,Xb,Xj1],[2,3535977226,kL8,kL9,219845989255,290828477780,qZ7,20,9869633950,qF0,10810630798,166920680680,117668610100,-18248689800,kM0,389672040,kG4,1571471455]⟩,⟨[Xr2,X0,X5j,X51,X5,Xd,X6,X3,X2k,X1e,X2,X4e,Xl,Xu6,X10k,X4v,Xb,X7g],[9,15911897517,16994855979,10815375303,273857978010,612298158310,265316368590,90,161698464825,270791202450,167735293650,44623285441,21559792700,-80106827525,9620595378,2155979495,140370281901,6467938575]⟩,⟨[Xr2,Xa,X0,X5j,X51,X5,Xd,Xg,X6,X3,X2,X4e,Xf,Xu6,X10k,Xb,X96,Xj2],[1,26007555,qV3,qV4,qV5,100578149960,76678987760,400,qS2,10,18637254850,7093600049,31949579600,-9968487225,qV6,15596697989,15974789700,1064985980]⟩,⟨[Xr2,X0,X5j,X51,X5,Xd,X6,X3,X2k,X1e,X2,X4e,Xl,Xu6,X10k,X4v,Xb,X6h],[3,qC3,qA8,qB5,138717542220,206974025470,qI6,30,84083201625,qZ6,kG5,9125149747,51743507750,-23827636475,qA9,1293587705,kG6,1293587715]⟩,⟨[Xr2,X0,X5j,X51,X5,Xd,X6,X3,X2k,X1e,X2,X4e,Xl,Xu6,X10k,X4v,Xb,X6w],[4,qO0,qH7,qH8,193580641060,285307945235,qF9,40,129358771700,62858858200,qS3,15041505696,68272683825,-33207501650,qH9,1437319670,qZ8,2155979525]⟩,⟨[Xr2,X0,X5j,X51,X9,X5,Xd,Xg,X12,X6,X3,X1g,X4e,Xm,Xf,X253,X1ly,X28],[4,qO0,qH7,qH8,180468089447,734131178575,276571202689,6607221689,20786145504,qF9,40,qP9,48063623848,59346235095,249433746848,38846800708,qH9,qJ9]⟩,⟨[Xr2,X0,X5j,X51,X9,X5,Xd,X6,X3,X2,Xq,X4e,Xm,Xf,Xee,X253,X1ly,X4v],[3,qC3,qA8,qB5,10779898775,434220025161,329864857395,qI6,30,qB4,708099366,7189448568,45727944918,66095584782,31631593359,19515677425,qA9,qI7]⟩,⟨[X99,X0,X6s,X5m,Xc,Xd,X6,Xe,X4,Xa,X17,X2,Xr,X6a,Xbb,Xw5,Xtb,X2g],[3,qC3,qA8,qB5,qL9,kJ2,kO9,200,30,qA3,85403718434,qB4,8176469500,107918450190,kV5,2044117825,qA9,111823529300]⟩,⟨[X99,X6s,X5m,Xc,X1,Xd,X6,Xe,X4,Xa,X2,Xr,Xqr,X6a,X46,X1ap,X2fe,X33e],[3,qA8,qB5,57022939879,26419810866,26419802266,kO9,200,30,qA3,qB4,qM9,qC3,3671398443,57022941039,54800588261,7576477553,qA9]⟩,⟨[X99,X0,Xg,X6k,X6,X4,Xa,X1e,X2,X1r,X6a,Xv,X8h,X14f,X12m,X17e,Xi,Xb],[3,qC3,1060,100,qI6,30,qA3,111823519740,55911760350,8400,10062531,kT6,62326906878,qA8,qB5,qA9,119999991000,46790089767]⟩,⟨[X99,X0,Xg,X6k,X6,X4,Xa,X1e,X1r,X6a,Xv,X8h,X14f,X12m,X17e,Xi,X2d,Xo],[3,qC3,1060,100,qI6,30,qA3,111823519740,8400,10062531,kT6,62326906878,qA8,qB5,qA9,119999991000,qB4,kJ2]⟩,⟨[X99,X0,Xd,X6,X4,Xa,X1w,X30,X1r,X6a,Xv,X8h,X14f,X12m,X17e,Xi,X41,X1pw],[1,qV3,37274506900,qS2,10,qI7,200,320,37274509380,3354177,2725490500,20775635626,qV4,qV5,qV6,2725490100,6081114242,qJ9]⟩,⟨[X99,X0,Xc,X1,X6,X4,Xa,X8,X6a,Xv,X1d,X8h,X14f,X12m,X17e,X1j,Xo,X5c],[3,qC3,qL9,8400,qI6,30,qA3,qB4,10062531,8176470900,200,62326906878,qA8,qB5,qA9,119999990200,qJ6,111823529300]⟩]
private theorem K13:FQ.allOk 17 C1h=true:=by decide +kernel
@[reducible] private noncomputable def C1i:List FQ.C:=[⟨[X99,X0,X6s,X5m,Xc,Xd,X3i,X4a,X6,Xe,X4,Xa,X2,X1w,X6a,Xbb,X1r1,X2g,Xbi],[18,31823795034,33989711958,21630750606,617024456195,584674383968,53916712645,5591941270,496801346672,33831390508,180,28024288741,11596653382,539914442546,296104485546,604249987788,19241190756,489105714528,10783342529]⟩,⟨[X99,X0,X6s,X5m,Xc,X5,Xd,X6,X4,X5y,X2,X2f,X1w,X6a,Xbb,X8z,X1r1,X2g,Xb],[1,qV3,qV4,qV5,35672799344,89980167755,128378454719,qS2,10,1601710036,2190273648,1601710036,30305910212,1669729757,18788924326,184756493,qV6,19782279976,3583872619]⟩,⟨[X99,X0,X6s,X5m,Xc,X5,Xd,X3i,X6,Xe,X4,Xa,X8,X2f,X6a,Xbb,Xb3,X1r1,X9v],[3,qC3,qA8,qB5,qL9,qN0,qN1,kG7,kG8,qN2,30,qA3,qB4,qF0,20503744575,qZ9,3605875377,qA9,67094117580]⟩,⟨[X99,X0,X6s,X5m,Xc,X5,Xd,X3i,X6,Xe,X4,Xa,X8,X2f,X6a,Xbb,Xw5,Xtb,X9v],[3,qC3,qA8,qB5,qL9,qN0,qN1,kG7,kG8,qN2,30,qA3,qB4,qF0,7277273820,qZ9,kA0,qA9,67094117580]⟩,⟨[X99,X6s,X5m,Xc,X5,Xd,X6,X4,X5y,X17,X2,X2f,Xqr,X6a,X46,X1ap,X4r,X33f,Xha],[1,qV4,qV5,25475585238,28991344480,66835361965,qS2,10,qI7,24725457433,qJ9,qI7,qV3,17460334056,19007647013,9642944627,25871754380,3630586455,qV6]⟩,⟨[X99,X6s,X5m,Xc,X5,Xd,X6,X4,X5y,X17,X2,X2f,Xqr,X6a,X46,X1ap,X4r,Xzw,Xtb],[1,qV4,qV5,25475585238,28991344480,66835361965,qS2,10,qI7,24725457433,qJ9,qI7,qV3,16169866630,19007647013,9642944627,25871754380,3630586455,qV6]⟩,⟨[X99,X0,Xc,Xd,X6,Xe,X4,Xa,X17,X2,Xr,X6a,Xbb,Xv,Xwq,Xu3,X1da,X33g,X8v],[3,qC3,qL9,kJ2,kO9,200,30,qA3,85403718434,qB4,8176469500,85768936341,kV5,kT6,qA8,qB5,46641687556,qA9,55911764650]⟩,⟨[X99,X0,Xc,Xd,X6,Xe,X4,Xa,X17,X2,Xr,X6a,Xbb,Xv,Xu3,X1db,X1fp,X33h,X8v],[3,qC3,qL9,kJ2,kO9,200,30,qA3,85403718434,qB4,8176469500,67240256660,kV5,kT6,qB5,52306639549,qA8,qA9,55911764650]⟩,⟨[X99,X0,Xc,Xd,X6,Xe,X4,Xa,X17,X2,Xr,X6a,Xbb,Xv,Xwq,Xu3,X1fq,X17e,X8v],[3,qC3,qL9,kJ2,kO9,200,30,qA3,85403718434,qB4,8176469500,37381672993,kV5,kT6,qA8,qB5,46641687556,qA9,55911764650]⟩,⟨[X99,X0,Xc,Xd,X6,X4,X17,X6a,Xv,X8h,X14f,X12m,X17e,Xi,Xbi,Xra,X2cm,X1px,X1di],[1,qV3,26494611805,25871751380,qS2,10,26881436948,3354177,45845080800,20775635626,qV4,qV5,qV6,14128245620,qI7,10779897575,129358771100,qP9,5845080600]⟩,⟨[X99,X0,Xc,Xd,X6,X4,Xa,X1w,X6a,Xv,X8h,X14f,X12m,X17e,Xi,Xbi,X41,Xra,X2cn],[4,qO0,133895253215,36486671132,qF9,40,qP9,182433412460,13416708,71713099220,83102542504,qH7,qH8,qH9,123513316868,qJ9,63740942270,15202784305,88286901580]⟩,⟨[X99,Xc,Xd,X6,X4,Xa,X2,Xr,X1w,X30,X1r,Xqr,X6a,Xv,Xwq,Xu3,X1k5,X33i,X8v],[1,16380958954,37274506900,qS2,10,qI7,qJ9,2725490100,200,3787177626,20893550426,qV3,3093244762,2725490500,qV4,qV5,6179916283,qV6,6296890824]⟩,⟨[X99,X0,X5m,Xc,X5,Xd,X4,Xa,X8,X2,X2f,X6a,Xbb,X8r,X7k,X29,X1k6,Xj,X2a1],[4,qO0,qH8,90138844500,238824581010,117918374040,40,8623918060,5217342379,6944885065,45069422890,12448467248,124954689316,qZ7,72848962350,-104028615910,32205086810,qH7,qH9]⟩,⟨[X99,X0,X6s,X5m,Xc,X5,Xd,X3i,X6,X4,Xa,X8,X2f,X6a,Xbb,X8r,X29,X1fr,Xoi],[3,qC3,qA8,qB5,kG9,qN0,qN1,kM1,kH0,30,qA3,qB4,qF0,65523066,qZ9,qN2,kB1,kA0,qA9]⟩,⟨[X99,X0,Xc,X5,Xd,X12,X6,X4,Xa,X8,Xq,Xsx,Xzu,X39,Xn,X1t2,Xj,X14g,X254],[3,qC3,kG9,qN0,qN1,kM1,kH0,30,qA3,qB4,qF0,5729724783,qZ9,qN2,kB1,kA0,qA8,qB5,qA9]⟩,⟨[X99,X0,X6s,Xc,X5,Xd,X6,X4,Xa,X2,X2f,Xbb,X8r,X29,Xsl,X18,Xrf,X33j,X33k],[21,37127760873,39654663951,385636555476,33415099984,218353713046,400717750664,210,45275569815,63851694081,218353771846,368181322666,109176888023,-402234835406,65705331743,25235875707,22448055882,87471920911,12767745374]⟩]
private theorem Kw:FQ.allOk 18 C1i=true:=by decide +kernel
@[reducible] private noncomputable def C1j:List FQ.C:=[⟨[X99,X0,X6s,Xc,Xd,X6,Xe,X4,Xa,X2,X2f,Xbb,X8r,X29,Xsl,X18,Xrf,X33l,X33m],[90,159118975170,169948559790,2919173210216,888065770220,1812833502800,47735857120,900,194038156350,273650117490,935801879340,1928931686770,396297162990,-1899369446555,351796625396,108153753030,96205953780,273826334364,293444069861]⟩,⟨[X99,X0,X6s,Xc,X3i,X6,X4,Xa,X8,Xbb,X8r,X29,Xsl,X18,Xrf,X33n,X2f1,Xo,Xi],[23,40663738099,43431298613,121440,64400,678030650730,230,49587528845,69932807803,103472092258,34500,-290655855828,12008158729,27639292441,24585965966,290655756928,14653710984,857313723100,919999793000]⟩,⟨[X99,X0,X6s,Xc,Xd,X6,Xe,X4,Xa,X8,Xbb,X29,Xsl,X18,Xrf,X33o,Xo,X1j,Xpd],[3,qC3,qA8,112036936520,44814766472,66031401794,22407387736,30,qA3,qB4,71904009958,-67115458418,13247811593,qB5,qA9,106704190,qJ6,-14444326416,-67222162608]⟩,⟨[X99,X0,X6s,Xc,X5,Xd,X6,Xe,X4,Xa,X17,Xbb,X29,Xsl,X18,Xrf,X33o,X2d,Xra],[3,qC3,qA8,112036936520,14444326416,44814766472,66031401794,22407387736,30,qA3,qJ6,71904009958,-67115458418,13247811593,qB5,qA9,106704190,qB4,67222162608]⟩,⟨[X99,X0,X6s,Xc,Xd,X6,Xe,X4,Xa,X2,X2f,Xbb,X8r,X29,Xsl,X18,Xrf,X2f2,X2f3],[36,63647590068,67979423916,729547149104,355226308088,725133401120,19094342848,360,77615262540,109460046996,374320751736,1201929911751,158518865196,-532839616932,226790097567,43261501212,38482381512,453816323380,884173560423]⟩,⟨[X99,X0,X6s,Xc,Xd,X6,Xe,X4,Xa,X2,X2f,Xbb,X8r,X29,Xsl,X18,Xrf,X2f4,X33p],[36,63647590068,67979423916,729547149104,355226308088,725133401120,19094342848,360,77615262540,109460046996,374320751736,634659507526,158518865196,-691291195031,113336016722,43261501212,38482381512,136913167182,158451578099]⟩,⟨[X99,X0,X6s,Xc,X5,Xd,X3i,X6,X4,Xa,X8,X2f,Xbb,X8r,X29,Xsl,X18,Xrf,X3up],[3,qC3,qA8,87922281744,49157935556,43961132952,6686631652,44477647578,30,qA3,qB4,qF0,70836968058,21980570976,-66581937468,13034403213,qB5,qA9,640225140]⟩,⟨[X99,X0,X6s,Xc,X5,Xd,X3i,X4,Xa,X8,X2f,Xbb,X8r,X29,Xsl,X18,Xrf,X33q,X3uq],[12,qR0,qM6,707510307600,730363513160,353755122120,204657116920,120,25871754180,36486682332,kA9,505736110122,qM0,-377521868817,96615260430,qM7,qM8,22238823789,130872042174]⟩,⟨[X99,X0,X6s,Xc,X5,Xd,X3i,X4,Xa,X8,X2f,Xbb,X8r,X29,Xsl,X18,Xrf,X33r,X33s],[3,qC3,qA8,202293375516,182590878290,88438780530,51164279230,30,qA3,qB4,qF0,134376464598,44219394765,-98351685738,25742302521,qB5,qA9,6353949654,40660447611]⟩,⟨[X99,X0,X6s,Xc,X5,Xd,X3i,X4,Xa,X8,X2f,X6a,Xbb,X8r,X29,Xsl,X18,Xrf,X33t],[6,qV7,qP6,353755153800,365181756580,176877561060,102328558460,60,12935877090,18243341166,qS3,7412941263,260280996324,qI6,-192467405040,48307630215,qR7,qR8,72848962350]⟩,⟨[X99,X0,X5m,Xc,X5,Xd,X6,X4,X5y,X2f,X49,X29,Xu,X8h,Xf2,Xj,Xha,X1i4,X1i5],[9,15911897517,10815375303,250226908266,1080130954986,908540419404,265316368590,90,19403815635,qM9,65839860519,123343209258,109502580162,170307697074,-38403471532,16994855979,9620595378,27365011749,22912773748]⟩,⟨[X99,X0,X5m,Xc,X5,Xd,X6,X4,X5y,X2f,X49,X29,X8h,Xf2,Xj,Xha,Xbi,X17d,X33u],[12,qR0,qM7,31531614978,kB2,kB3,qL8,120,kH1,qW4,kB4,kV6,kJ3,kH2,qM6,qM8,qB4,kP0,42596151498]⟩,⟨[X99,X0,X5m,Xc,X5,Xd,X6,X4,X5y,X2f,X49,X29,X8h,Xf2,Xj,Xha,Xbi,X3ur,X3us],[12,qR0,qM7,kV7,kB2,kB3,qL8,120,kH1,qW4,kB4,kV6,kJ3,kH2,qM6,qM8,qB4,kP0,21782287090]⟩,⟨[X99,X0,X5m,Xc,X5,Xd,X6,X4,X5y,X49,X29,X8h,Xf2,Xj,Xha,Xbi,X3ut,X3uu,Xo],[36,63647590068,43261501212,383925374560,862065622665,2302065514665,1061265474360,360,50250250791,685942804032,1761037856568,1526227379544,-294446651336,67979423916,38482381512,27365011749,220698220144,263167644920,1068232231710]⟩,⟨[X99,X0,X5m,Xc,X5,Xd,X6,X4,X5y,X17,X49,X29,X8h,Xf2,Xj,Xha,Xbi,X3uv,Xra],[4,qO0,qH8,36527868836,150959624221,310959612221,qF9,40,qP9,qW4,94607385460,250845427988,206363856640,kJ0,qH7,qH9,qJ9,1411681140,55174555036]⟩,⟨[X99,X0,X5m,Xc,X5,Xd,X6,X4,X5y,X2f,X49,X29,X8h,Xf2,Xj,Xha,Xbi,X33v,X3uw],[4,qO0,qH8,10510538326,174913382645,kJ4,qF9,40,qP9,kP1,89403919358,235235029682,195956924436,kJ0,qH7,qH9,qJ9,10406932204,14198717166]⟩]
private theorem Kx:FQ.allOk 18 C1j=true:=by decide +kernel
@[reducible] private noncomputable def C1k:List FQ.C:=[⟨[X99,X0,X5m,Xc,X5,Xd,X6,X4,X5y,X2f,X49,X29,Xu,X8h,Xf2,Xj,Xha,X1i7,X24o],[9,15911897517,10815375303,250226908266,1080130954986,908540419404,265316368590,90,19403815635,qM9,65839860519,123343209258,109502580162,170307697074,-38403471532,16994855979,9620595378,27365011749,22912773748]⟩,⟨[X99,X0,X5m,Xc,X5,Xd,X6,X4,X5y,X2f,X49,X29,X8h,Xf2,Xj,Xha,Xbi,X1vm,X24p],[12,qR0,qM7,31531614978,kB2,kB3,qL8,120,kH1,qW4,kB4,748301240544,673063076304,-125535653188,qM6,qM8,qB4,121173307252,35981004256]⟩,⟨[X99,X0,X5m,X5,X3i,X6,X4,X5y,X2f,Xh,X29,Xu,X8h,Xf2,Xj,Xha,X1i7,X251,X3ux],[12,qR0,qM7,4384214576677,378120440345,qL8,120,25871754180,kB0,1589507666217,375140426850,787483322637,999588481212,-179956554006,qM6,qM8,36486682332,306604630743,852162696927]⟩,⟨[X99,X0,X5m,Xc,X5,Xd,X6,X4,X5y,X2f,X49,X29,X8h,Xf2,Xj,Xha,Xbi,X3uy,X3uz],[12,qR0,qM7,kV7,kB2,kB3,qL8,120,kH1,qW4,kB4,kV6,kJ3,kH2,qM6,qM8,qB4,kP0,21782287090]⟩,⟨[X99,X0,X5m,Xc,X5,Xd,X6,X4,X5y,X2f,X49,X29,X8h,Xf2,Xj,Xha,Xbi,X3v0,X3v1],[12,qR0,qM7,kV7,kB2,kB3,qL8,120,kH1,qW4,kB4,kV6,kJ3,kH2,qM6,qM8,qB4,kP0,21782287090]⟩,⟨[X99,X0,X5m,Xc,X5,Xd,X6,X4,X5y,X2f,X49,X29,Xu,X8h,Xf2,Xj,Xha,Xbi,X33w],[4,qO0,qH8,48373784102,kV8,kJ4,qF9,40,qP9,kP1,79938107914,kV9,28397434332,205422735880,kJ0,qH7,qH9,qJ9,941120760]⟩,⟨[X99,X0,X5m,Xc,X5,Xd,X6,X4,X5y,X2f,X49,X29,X8h,Xf2,Xj,Xha,Xbi,X3v2,X24q],[12,qR0,qM7,kV7,kB2,kB3,qL8,120,kH1,qW4,kB4,727487376136,kJ3,kH2,qM6,qM8,qB4,kP0,43564574180]⟩,⟨[X99,X0,X5m,X5,Xd,X6,X4,X2,X6a,X29,X8h,Xf2,Xj,Xha,Xb,Xl8,Xhh,Xal,X24r],[3,qC3,qB5,1266611763600,1237513715720,qI6,30,kG5,129017734266,559117647300,1180562201478,-221602941075,qA8,qA9,kG6,186372549620,149098038880,22364705880,38261473215]⟩,⟨[X99,X0,X5m,Xc,Xd,X3i,X6,X4,X2,X49,X29,Xu,X8h,Xf2,Xj,Xha,Xb,X24s,X33x],[7,12375920291,8411958569,238797382160,109098019400,109098039000,206357175570,70,130460783950,22124183500,-42725488500,42725489900,-28518261618,4769608025,13218221317,7482685294,109176885923,15091856605,46854044846]⟩,⟨[X99,X0,X5m,Xc,X5,Xd,X6,X4,X2,X29,Xu,X8h,Xf2,Xj,Xha,Xb,Xhh,Xal,X2ff],[6,qV7,qR7,kW0,kW1,kW2,qM0,60,qJ6,97929342200,kW3,kB5,-60591150000,qP6,qR8,qM9,33249956750,qA3,2958980432]⟩,⟨[X99,X0,X5m,Xc,X6,X4,X2,X6a,X49,X29,X2u,X8h,Xf2,Xj,Xha,Xb,X34,Xil,Xi],[6,qV7,qR7,1018293208090,qM0,60,qJ6,2958980432,92467760450,kW4,35070483600,kB5,-60591150000,qP6,qR8,qM9,232845779220,qA3,602204532120]⟩,⟨[X99,X0,X5m,X5,Xd,X6,X4,X2,X6a,Xh,X49,X29,X8h,Xf2,Xj,Xha,Xb,Xff,Xfg],[3,qC3,qB5,kW5,kW6,qI6,30,kG5,23039285366,344046459935,kW7,kW8,332734610278,-62635267725,qA8,qA9,kG6,qZ6,qA3]⟩,⟨[X99,X0,X6s,X5m,Xc,X5,Xd,X6,X4,X5y,X2f,X6a,X49,X29,Xu,X8h,Xzw,X1em,Xbi],[4,qO0,qH7,qH8,48373784102,kV8,kJ4,qF9,40,qP9,kP1,15131371472,79938107914,kV9,28397434332,205422735880,38846800708,qH9,qJ9]⟩,⟨[X99,X0,X6s,X5m,Xc,X5,Xd,X6,X4,X2,X6a,X29,Xu,X8h,Xzw,X1em,Xb,Xhh,Xal],[6,qV7,qP6,qR7,kW0,kW1,kW2,qM0,60,qJ6,26565305438,97929342200,kW3,kB5,kA1,qR8,qM9,33249956750,qA3]⟩,⟨[X99,X0,X6s,X5m,Xc,Xd,X6,X4,X2,X6a,X49,X29,X2u,X8h,Xzw,X1em,Xb,X34,Xil],[6,qV7,qP6,qR7,416088675970,401469688080,qM0,60,qJ6,26565305438,92467760450,kW4,35070483600,kB5,kA1,qR8,qM9,32110935180,qA3]⟩,⟨[X99,X0,X6s,X5m,X5,Xd,X6,X4,X2,X6a,Xh,X49,X29,X8h,Xzw,X1em,Xb,Xff,Xfg],[3,qC3,qA8,qB5,kW5,kW6,qI6,30,kG5,67182140594,344046459935,kW7,kW8,332734610278,62635267725,qA9,kG6,qZ6,qA3]⟩]
private theorem K6:FQ.allOk 18 C1k=true:=by decide +kernel
@[reducible] private noncomputable def C1l:List FQ.C:=[⟨[X99,X0,X6s,X5m,Xc,X5,Xd,X6,X4,X5y,X2f,X6a,X49,X29,Xu,X8h,Xtb,X14h,Xbi],[4,qO0,qH7,qH8,48373784102,kV8,kJ4,qF9,40,qP9,kP1,36874891508,79938107914,kV9,28397434332,205422735880,qH9,38846800708,qJ9]⟩,⟨[X99,X0,X6s,X5m,Xc,X5,Xd,X6,X4,X2,X6a,X29,Xu,X8h,Xtb,X14h,Xb,Xhh,Xal],[6,qV7,qP6,qR7,kW0,kW1,kW2,qM0,60,qJ6,61501534430,97929342200,kW3,kB5,qR8,kA1,qM9,33249956750,qA3]⟩,⟨[X99,X0,X6s,X5m,Xc,Xd,X6,X4,X2,X6a,X49,X29,X2u,X8h,Xtb,X14h,Xb,X34,Xil],[6,qV7,qP6,qR7,416088675970,401469688080,qM0,60,qJ6,61501534430,92467760450,kW4,35070483600,kB5,qR8,kA1,qM9,32110935180,qA3]⟩,⟨[X99,X0,X6s,X5m,Xc,X5,X6,X4,X2,X6a,Xh,X49,X29,X8h,Xtb,X14h,Xb,Xff,Xfg],[3,qC3,qA8,qB5,kW6,kW5,qI6,30,kG5,116989947815,585851608320,kW7,kW8,332734610278,qA9,62635267725,kG6,qZ6,qA3]⟩,⟨[X99,X6s,X5m,Xc,X5,Xd,X3i,X6,X4,Xa,X8,X2f,X6a,X8r,X29,Xn2,X1s,Xky,X2fg],[3,qA8,qB5,kG9,qN0,qN1,kM1,kH0,30,qA3,qB4,qF0,12796553874,qN2,kB1,kW9,-5303965839,qA9,kA0]⟩,⟨[X99,X5m,Xc,X5,Xd,X3i,X6,X4,Xa,X8,X2f,X6a,X8r,X29,Xn2,X1s,Xky,X2fh,Xj],[3,qB5,kG9,qN0,qN1,kM1,kH0,30,qA3,qB4,qF0,5235035112,qN2,kB1,kW9,-5303965839,qA9,kA0,qA8]⟩,⟨[X99,X6s,X5m,Xc,X5,Xd,X6,X4,X5y,X2f,X6a,X49,X29,Xu,Xn2,X1s,Xky,Xw6,Xbi],[4,qH7,qH8,48373784102,kV8,kJ4,qF9,40,qP9,kP1,618848168,79938107914,kV9,28397434332,198350781428,kP2,qH9,38846800708,qJ9]⟩,⟨[X99,X6s,X5m,Xc,X5,Xd,X6,X4,X2,X29,Xn2,X1s,Xky,Xw6,Xb,Xhh,Xal,X3v3,X3v4],[44,83085962564,52875168148,kX0,kR6,kR7,kR8,440,kX1,kX2,kR9,kX3,47034021848,kX4,kX5,kX6,47431549330,kX7,kJ5]⟩,⟨[X99,X6s,X5m,Xc,X5,Xd,X6,X4,X2,X29,Xn2,X1s,Xky,Xw6,Xb,Xhh,Xal,X3v5,X3v6],[44,83085962564,52875168148,kX0,kR6,kR7,kR8,440,kX1,kX2,kR9,kX3,47034021848,kX4,kX5,kX6,47431549330,kX7,kJ5]⟩,⟨[X99,X6s,X5m,Xc,X5,Xd,X6,X4,X2,X29,Xn2,X1s,Xky,Xw6,Xb,Xhh,Xal,X3v7,X3v8],[44,83085962564,52875168148,kX0,kR6,kR7,kR8,440,kX1,kX2,kR9,kX3,47034021848,kX4,kX5,kX6,47431549330,kX7,kJ5]⟩,⟨[X99,X6s,X5m,Xc,X5,Xd,X6,X4,X2,X29,Xn2,X1s,Xky,Xw6,Xb,Xhh,Xal,X3v9,X3va],[44,83085962564,52875168148,kX0,kR6,kR7,kR8,440,kX1,kX2,kR9,kX3,47034021848,kX4,kX5,kX6,47431549330,kX7,kJ5]⟩,⟨[X99,X6s,X5m,Xc,X5,Xd,X6,X4,X2,X29,Xn2,X1s,Xky,Xb,Xhh,Xal,X3vb,X3vc,X3vd],[2,kL8,kL9,269253310885,107570218405,155230519480,qZ7,20,qF0,-26888711925,-7498599191,-3535977226,kM0,kG4,32339692925,qI7,8263530633,80788200000,89543747342]⟩,⟨[X99,X6s,X5m,X5,Xd,X6,X4,X2,X29,Xn2,X1s,Xky,Xw6,Xb,Xl8,Xhh,Xal,X3ve,X3vf],[12,qM6,qM7,322024375740,715785160420,qL8,120,223647058200,196709645349,621511054854,-21215863356,qM8,121182300000,187160375868,kX8,kP3,12935877090,129240165948,126687283101]⟩,⟨[X99,X6s,X5m,X5,Xd,X6,X4,X2,X29,Xn2,X1s,Xky,Xw6,Xb,Xl8,Xhh,Xal,X3vg,X3vh],[12,qM6,qM7,322024375740,715785160420,qL8,120,223647058200,196709645349,621511054854,-21215863356,qM8,121182300000,187160375868,kX8,kP3,12935877090,129240165948,126687283101]⟩,⟨[X99,X6s,X5m,Xc,X5,Xd,X3i,X6,X4,X2,X49,Xu,Xn2,X1s,Xky,Xb,Xal,X3vi,X3vj],[8,kO8,kT4,594330109925,287765858171,520550138171,222780860251,kJ1,80,kA9,45513893217,21803924000,kX9,kY0,kT5,kB0,8623918060,323152800000,341647928102]⟩,⟨[X99,X6s,X5m,Xc,X5,Xd,X6,X4,X2,X29,Xn2,X1s,Xky,Xw6,Xb,Xl8,Xal,X3vk,X3vl],[4,qH7,qH8,kP3,21102279260,kY1,qF9,40,qS3,65569881783,207170351618,kP2,qH9,40394100000,qZ8,64679385850,4311959030,43080055316,42229094367]⟩]
private theorem Ka:FQ.allOk 18 C1l=true:=by decide +kernel
@[reducible] private noncomputable def C1m:List FQ.C:=[⟨[X99,X6s,X5m,Xc,X5,Xd,X3i,X6,X4,X2,X29,Xn2,X1s,Xky,Xb,Xal,X3vm,X3vn,X3vo],[4,qH7,qH8,379490653588,21102279260,kY1,146625737134,qF9,40,qS3,-45513893217,-14997198382,kP2,qH9,qZ8,4311959030,57992253617,275984508834,114408108834]⟩,⟨[X99,X6s,X5m,Xc,X5,Xd,X3i,X6,X4,X2,X49,Xu,Xn2,X1s,Xky,Xb,Xal,X3vp,X3vq],[8,kO8,kT4,917482909925,1903529858171,843702938171,222780860251,kJ1,80,kA9,45513893217,344956724000,kX9,kY0,kT5,kB0,8623918060,323152800000,987953528102]⟩,⟨[X99,X6s,X5m,Xc,X5,Xd,X6,X4,X2,X29,Xn2,X1s,Xky,Xw6,Xb,Xl8,Xal,X3vr,X3vs],[4,qH7,qH8,kP3,21102279260,kY1,qF9,40,qS3,65569881783,207170351618,kP2,qH9,40394100000,qZ8,64679385850,4311959030,43080055316,42229094367]⟩,⟨[X99,X6s,X5m,Xc,X5,Xd,X3i,X6,X4,X2,X49,Xu,Xn2,X1s,Xky,Xb,Xal,X3vt,X3vu],[8,kO8,kT4,917482909925,1903529858171,843702938171,222780860251,kJ1,80,kA9,45513893217,344956724000,kX9,kY0,kT5,kB0,8623918060,323152800000,987953528102]⟩,⟨[X99,X6s,X5m,Xd,X6,X4,X2,Xh,X29,Xn2,X1s,Xky,Xw6,Xb,Xhh,Xal,X3vv,X3vw,X3vx],[174,328567215594,209097255858,3759999376720,5129449792740,1740,3242882343900,2000000092880,-105891148577,3095548283108,-307630018662,185998177308,681441165950,2713825450086,1200000008400,79999999400,215140436810,1873982406246,2105891150977]⟩,⟨[X99,X6s,X5m,Xc,X5,Xd,X3i,X6,X4,X2,X49,Xu,Xn2,X1s,Xky,Xb,X33y,X3vy,X3vz],[8,kO8,kT4,368319382419,51124883141,183458296349,183458318749,kJ1,80,kA9,45513893217,46916640698,kX9,kY0,kT5,kB0,46916639098,17247836120,21803922400]⟩,⟨[X99,X6s,X5m,Xc,X5,Xd,X6,X4,X2,X29,Xn2,X1s,Xky,Xb,Xl8,Xal,X33y,X3w0,X3w1],[4,qH7,qH8,kP3,21102279260,kY1,qF9,40,qS3,124818054125,325666696302,kP2,qH9,qZ8,64679385850,4311959030,17019077975,161576400000,681327789368]⟩,⟨[X99,X6s,X5m,Xc,X5,Xd,X6,X4,X2,X29,Xu,Xn2,X1s,Xky,Xw6,Xb,Xhh,Xal,X33z],[6,qP6,qR7,kW0,kW1,kW2,qM0,60,qJ6,97929342200,kW3,309904566478,-10607931678,qR8,kA1,qM9,33249956750,qA3,1701921898]⟩,⟨[X99,X6s,X5m,Xc,X5,Xd,X6,X4,X2,X29,Xn2,X1s,Xky,Xw6,Xb,Xhh,Xal,X3w2,X3w3],[22,41542981282,26437584074,96386504791,1183272402455,1707535714280,648551123220,220,410019606700,420574147561,902496629661,-38895749486,23517010924,179087494684,343127355758,355736622175,23715774665,172320221264,kJ5]⟩,⟨[X99,X6s,X5m,X5,Xd,X6,X4,X2,X6a,X29,Xn2,X1s,Xky,Xw6,Xb,Xl8,Xhh,Xal,X3w4],[6,qP6,qR7,161012187870,357892580210,qM0,60,qJ6,129240165948,161698464225,246135444453,-10607931678,qR8,kA1,qM9,53899489115,43119589660,qA3,191307366075]⟩,⟨[X99,X6s,X5m,Xc,X6,X4,X2,X6a,X49,X29,X2u,Xn2,X1s,Xky,Xw6,Xb,X34,Xil,Xi],[6,qP6,qR7,1018293208090,qM0,60,qJ6,1701921898,92467760450,kW4,35070483600,309904566478,-10607931678,qR8,kA1,qM9,232845779220,qA3,602204532120]⟩,⟨[X99,X6s,X5m,X5,Xd,X6,X4,X2,X6a,Xh,X49,X29,Xn2,X1s,Xky,Xw6,Xb,Xff,Xfg],[3,qA8,qB5,kW5,kW6,qI6,30,kG5,11630858524,344046459935,kW7,kW8,327430644439,-5303965839,qA9,62635267725,kG6,qZ6,qA3]⟩,⟨[X99,X6s,X5m,Xc,X5,Xd,X3i,X6,X4,Xa,X8,X2f,Xqr,X6a,X8r,X29,X18m,Xky,X2fi],[3,qA8,qB5,kG9,qN0,qN1,kM1,kH0,30,qA3,qB4,qF0,qC3,5299057626,qN2,kB1,kW9,qA9,kA0]⟩,⟨[X99,Xc,X5,Xd,X12,X6,X4,Xa,X8,Xq,X1ka,Xsx,X39,Xn,X2fj,X254,X2fk,Xj,X14g],[3,kG9,qN0,qN1,kM1,kH0,30,qA3,qB4,qF0,qC3,1342663965,qN2,kB1,kW9,qA9,kA0,qA8,qB5]⟩,⟨[X99,X6s,X5m,Xc,X5,Xd,X6,X4,X8,X5y,X2f,Xqr,X6a,X49,X29,Xu,X18m,Xky,X2fl],[3,qA8,qB5,77327855700,323556969330,308927920190,qI6,30,qB4,qA3,qF0,qC3,2964346236,28027733895,53276630530,24338632610,51465266519,qA9,10891759365]⟩,⟨[X99,X6s,X5m,Xc,X5,Xd,X3i,X6,X4,Xa,X8,X5y,X2f,X6a,X49,Xu,X2a2,X1ny,Xky],[6,qP6,qR7,189779409655,116034325075,183367632075,22965685025,qM0,60,10891759365,18243341166,2044117725,qS3,8001338942,31823528900,24529413900,2640301844,qV7,qR8]⟩]
private theorem Kb:FQ.allOk 18 C1m=true:=by decide +kernel
@[reducible] private noncomputable def C1n:List FQ.C:=[⟨[X99,X0,Xc,X5,Xd,X12,X6,Xe,X4,Xa,X8,Xq,Xsx,Xzu,Xv,X14g,X1aq,X1k7,X340,Xqs],[3,qC3,qL9,qN0,qN1,kG7,kG8,qN2,30,qA3,qB4,qF0,35448348156,qZ9,52905883020,qB5,qA8,11108577402,qA9,16773529395]⟩,⟨[X99,X0,Xc,X5,Xd,X12,X6,Xe,X4,Xa,X8,Xq,Xsx,Xzu,Xv,X1fs,X1k8,X1ft,X255,Xqs],[3,qC3,qL9,qN0,qN1,kG7,kG8,qN2,30,qA3,qB4,qF0,56057903730,qZ9,52905883020,qB5,13168404294,qA8,qA9,16773529395]⟩,⟨[X99,X0,Xc,X5,Xd,X12,X6,Xe,X4,Xa,X8,Xq,Xsx,Xzu,Xv,X1aq,X1k9,X341,X342,Xqs],[3,qC3,qL9,qN0,qN1,kG7,kG8,qN2,30,qA3,qB4,qF0,65337555318,qZ9,52905883020,qA8,11108577402,qB5,qA9,16773529395]⟩,⟨[X99,Xc,X5,Xd,X12,X6,Xe,X4,Xa,X8,Xq,X1ka,Xsx,Xv,X14g,X1aq,X1fs,X1yp,X343,Xqs],[3,qL9,qN0,qN1,kG7,kG8,qN2,30,qA3,qB4,qF0,qC3,128647967907,52905883020,2117143077,qA8,1487982024,77165294121,qA9,16773529395]⟩,⟨[X99,X6s,X5m,X5,Xd,X6,X4,X2,X20k,X2py,X29,Xn2,X1s,Xky,Xb,Xhh,Xal,X3w5,X3w6,X3w7],[2,kL8,kL9,269268685750,263029497710,qZ7,20,qF0,kX8,kX8,89358771620,-7498599191,-3535977226,kM0,kG4,86239182040,qI7,89358772660,80788200000,224231436457]⟩]
private theorem K1j:FQ.allOk 19 C1n=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uChA {P:ℤ} (hp0:2048≤P):Rules53 .g P ⟨29479599510,3000,-39999997000,-2725490300,40000000200,-37274509500,-2725490500,0,1767988613,120,2155979515,3040556861,-20775635626,10,1888317331,1201708367,1068955042⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hv.1
  have t:=h.q.hc
  have x:=h.q.hv.2
  have y:=h.q.hL
  have o:=h.q.hX
  have u2:=h.limit
  have u3:=h.q.hr
  have u4:=h.q.he.1
  have u5:=hz.hw
  have u8:=h.pay.pos
  have u9:=h.pay.pole.1
  have v3:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,n,v1,v2⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩;linarith only[ζ,t,h.q.hs,h.bi,h.cz,u8,u9,re,un,ue,ezr,kwz,m,n,v1,v2];rcases h.noGPay with u0|⟨u0,v0⟩|u0;linarith only[u4,s,x,h.b0,h.so,hmin,az,u5,m,u0];rcases h.cash67 with j|⟨j,d⟩;exact p1 Y8 0 u0 j;linarith only[ζ,t,y,o,u4,s,x,u3,h.q.ha,h.bi,h.cz,v3,hmin,ezr,erz,m,n,d];rcases h.ucJ with ⟨j,d⟩|⟨j,d⟩|⟨j,d,u6,u1⟩|⟨j,d,u6,u1⟩|⟨j,d,u6,u1⟩|⟨j,d,u6,u1⟩|⟨j,d,u6,u1⟩;rcases h.cash67 with l|⟨l,u7⟩;exact p1 Y8 0 j l;linarith only[ζ,t,y,o,u4,s,x,h.bi,h.cz,av,hmin,ezr,erz,az,m,n,u0,u7];linarith only[ζ,t,y,o,s,x,h.bi,h.cz,u2,u9,ut,hmin,ez,ezr,m,n,u0,d];linarith only[ζ,t,y,o,u4,s,h.bi,h.cz,u2,ut,hmin,ez,erz,m,n,u0,j,u1];rcases h.zero67 with l|l|l|⟨l,u7⟩|l|l|l;exact p1 Y8 1 j l;exact FQ.f3 Y1 0 d l;linarith only[ζ,t,y,o,s,x,u3,h.bi,h.cz,u2,re,ut,hmin,m,n,j,u1,l];linarith only[ζ,u8,t,y,o,s,x,u3,h.bi,h.cz,u2,u9,hmin,ezr,m,n,u1,u7];linarith only[ζ,t,y,o,s,x,u3,h.bi,h.cz,re,ut,hmin,u5,m,n,j,u1,l];linarith only[ζ,t,y,o,s,x,u3,h.bi,h.cz,u2,re,ut,hmin,u5,m,n,j,l];linarith only[ζ,t,y,o,s,x,u3,h.bi,h.cz,u2,re,ut,hmin,u5,m,n,j,l];linarith only[ζ,u8,t,y,o,s,x,u3,h.bi,h.cz,ut,hmin,erz,m,n,j,u6,u1];rcases h.zero67 with l|l|l|⟨l,u7⟩|l|l|l;exact p1 Y8 1 j l;exact FQ.f3 Y1 0 d l;linarith only[ζ,t,y,o,u4,s,x,h.bi,h.cz,u2,ut,hmin,u5,m,n,j,u1,l];linarith only[ζ,t,y,o,s,x,u3,h.bi,h.cz,u2,re,ut,hmin,m,n,j,l,u7];linarith only[ζ,t,y,o,u4,s,x,u3,h.bi,h.cz,ut,hmin,u5,m,n,j,u1,l];linarith only[ζ,t,y,o,s,x,u3,h.bi,h.cz,u2,re,ut,hmin,u5,m,n,j,l];linarith only[ζ,t,y,o,s,x,u3,h.bi,h.cz,u2,re,ut,hmin,u5,m,n,j,l];rcases h.zero67 with l|l|l|⟨l,u7⟩|l|l|l;exact p1 Y8 1 j l;exact FQ.f3 Y1 0 d l;linarith only[ζ,t,y,o,u4,s,x,h.bi,h.cz,u2,ut,hmin,u5,m,n,j,u1,l];linarith only[ζ,t,y,o,s,x,u3,h.bi,h.cz,u2,re,ut,hmin,m,n,j,l,u7];linarith only[ζ,u8,t,y,o,s,x,u3,h.bi,h.cz,ut,hmin,u5,m,n,j,u1,l];linarith only[ζ,t,y,o,s,x,u3,h.bi,h.cz,u2,re,ut,hmin,u5,m,n,j,l];linarith only[ζ,t,y,o,s,x,u3,h.bi,h.cz,u2,re,ut,hmin,u5,m,n,j,l];rcases h.noGPay with u0|⟨u0,v0⟩|u0;linarith only[u4,s,x,h.b0,h.so,hmin,az,u5,m,u0];rcases h.cash67 with j|⟨j,d⟩;exact p1 Y8 0 u0 j;linarith only[ζ,t,y,o,u4,s,x,u3,h.q.ha,h.bi,h.cz,v3,hmin,ezr,erz,m,n,d];rcases h.ucJ with ⟨j,d⟩|⟨j,d⟩|⟨j,d,u6,u1⟩|⟨j,d,u6,u1⟩|⟨j,d,u6,u1⟩|⟨j,d,u6,u1⟩|⟨j,d,u6,u1⟩;linarith only[ζ,t,y,o,u4,s,x,h.bi,h.cz,um,hmin,ezr,erz,az,m,n,u0,d];linarith only[ζ,t,y,o,s,x,h.bi,h.cz,u2,u9,ut,hmin,ez,ezr,m,n,u0,d];linarith only[ζ,t,y,o,u4,s,h.bi,h.cz,u2,ut,hmin,ez,erz,m,n,u0,j,u1];linarith only[ζ,t,y,o,s,x,h.bi,h.cz,u2,re,ut,hmin,ez,m,n,u0,j,u1];linarith only[ζ,u8,t,y,o,s,x,u3,h.bi,h.cz,ut,hmin,erz,m,n,j,u6,u1];linarith only[ζ,t,y,o,s,x,h.bi,h.cz,u2,re,ut,hmin,ez,m,n,u0,j,u1];linarith only[ζ,t,y,o,s,x,h.bi,h.cz,u2,re,ut,hmin,ez,m,n,u0,j,u1];rcases h.noGPay with u0|⟨u0,v0⟩|u0;linarith only[u4,s,x,h.b0,h.so,hmin,az,u5,m,u0];rcases h.cash67 with j|⟨j,d⟩;exact p1 Y8 0 u0 j;linarith only[ζ,t,y,o,u4,s,x,u3,h.q.ha,h.bi,h.cz,v3,hmin,ezr,erz,m,n,d];linarith only[ζ,t,y,o,u4,s,x,h.bi,h.cz,ut,av,hmin,ezr,erz,az,m,n,u0];linarith only[ζ,t,y,o,h.q.he.2,h.bi,h.cz,u8,um,ut,uv,uk,hmin,ez,kwz,m,n]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hL
  have s:=h.q.hX
  have t:=h.q.he.2
  have x:=h.q.hv.2
  have o:=h.pay.pos
  have d:=h.q.hv.1
  have u0:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨j,l⟩|⟨j,l⟩|⟨j,l,y⟩|⟨j,l,y⟩|⟨j,l⟩
  ·rcases hf with m|m
   ·by_cases tt:0<T
    ·exact LB fun ζ=>g0 Kw 0 ζ h.q.hc n s t x h.q.ha h.q.hK h.bi h.so h.cz o ut uk hmin hg l m (h.pay.fixed67 tt)
    ·exact LB fun ζ=>g0 Kw 1 ζ h.q.hc n s t d x h.bi h.cz u0 ut av uk hmin hg lf l m (le_of_not_gt tt)
   ·exact LB fun ζ=>g0 Kw 2 ζ h.q.hc n s t d x h.q.ha h.bi h.so h.cz o h.pay.pole.1 av hmin hg j l m
  ·rcases hf with m|m;exact LB fun ζ=>f0 K13 9 ζ h.q.hc n s t x h.bi h.so h.cz o um ut uv hmin hg j l m;exact LB fun ζ=>g0 Kw 3 ζ h.q.hc n s t d x h.q.ha h.bi h.so h.cz o h.pay.pole.1 av hmin hg j l m
  ·exact LB fun ζ=>f0 K13 10 ζ n s t h.q.hi x h.bi h.so h.cz o ut uv cm hmin gr her j y
  ·exact LB fun ζ=>g0 Kw 4 ζ n s t d x h.bi h.cz u0 um ut av cm hmin gr her hw j y
  ·exact LB fun ζ=>g0 Kw 5 ζ n s t d x h.bi h.cz u0 um ut av cm hmin gr her hw j l
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have l:=h.pay.pos
  have m:=h.q.hc
  have n:=h.q.he.2
  have s:=h.q.hv.2
  have o:=h.pay.pole.1
  have u2:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with j|j;linarith only[ζ,m,n,u2,s,h.q.ha,h.bi,h.so,h.cz,l,o,av,hmin,hg,hk,hX,lmu,wax0,wax1,j];linarith only[ζ,m,n,s,h.bi,h.so,h.cz,l,um,ut,uv,hmin,hg,hk,lmu,xmu,wax0,wax1,j]
   ·rcases nu with j|j;linarith only[ζ,m,n,u2,s,h.q.ha,h.bi,h.so,h.cz,l,o,av,hmin,hg,hk,xmu,wax0,wax1,wax3,j];linarith only[ζ,m,n,s,h.bi,h.so,h.cz,l,um,ut,uv,hmin,hg,hk,xmu,wax0,wax1,wax3,j]
   ·rcases nu with j|j;linarith only[ζ,m,n,u2,s,h.q.ha,h.bi,h.so,h.cz,l,o,av,hmin,hg,hk,lmu,wax0,wax2,wax3,j];linarith only[ζ,m,n,s,h.bi,h.so,h.cz,l,um,ut,uv,hmin,hg,hk,lmu,xmu,wax0,wax3,j]
   ·rcases h.vCases with j|⟨j,u7,u8,u9,v0,u5⟩
    ·rcases h.cash67 with d|⟨d,u3⟩;linarith only[ζ,m,h.q.hr,h.q.hs,h.bi,h.cz,l,re,ut,ue,hmin,hk,g0x0,wax0,wax1,wax2,j,d];rcases h.uCases with x|⟨x,v1,u4,v2,u6⟩;linarith only[ζ,m,h.q.hr,h.q.hs,h.bi,h.cz,l,re,ue,hmin,hk,g0x0,wax0,wax1,wax2,j,d,x];obtain u0|u0:=h.byT74 1;obtain u1|u1:=step53 r 1;linarith only[ζ,m,n,s,h.bi,h.cz,um,hmin,hk,g0x0,wax0,wax1,wax2,j,u3,u4,u6,u0,u1];linarith only[ζ,m,n,s,h.bi,h.cz,l,uk,hmin,hk,g0x0,wax0,wax1,wax2,j,u3,x,u4,u1];linarith only[ζ,m,s,h.bi,h.cz,l,uk,ur,ue,hmin,hk,g0x0,wax0,wax1,wax2,j,x,u0]
    ·have vr:=hv j
     linarith only[ζ,m,n,h.q.hi,h.bi,h.cz,l,o,hmin,hk,hs,g0x0,wax0,wax1,wax2,j,u5,vr]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with j|j;linarith only[ζ,n,u2,s,h.q.ha,h.bi,h.so,h.cz,l,o,av,cm,hmin,hk,hX,lmu,xmu,g0x0,y,j];linarith only[ζ,n,s,h.bi,h.cz,l,ut,uv,uk,ur,ue,cm,hmin,hk,lmu,xmu,g0x0,y,j]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold ubJ at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have l:=h.q.hv.2
  have m:=h.q.hv.1
  have n:=h.q.he.2
  have t:=h.q.hX
  have o:=h.q.hL
  have u0:=h.q.ha
  have u1:=h.q.hc
  have u6:=high.w2
  have u7:=h.pay.pos
  have u9:=h.pay.floor
  have v5:=h.pay.pole.1
  have y0:=h.q.hp
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=y0;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=y0;have:=j;omega
  have htri:2∣3*r-2*G-e:=by have:=y0;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=y0;omega
  have hrp:2∣r-G-e:=by have:=y0;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact XF (t0 Kv 3 m l u0 h.b0 h.so hmin hg hw j wax0)
   ·exact XF (t0 Kv 4 m l u0 h.b0 h.so hmin hg hw j wax0)
   ·exact LB fun ζ=>g0 Kw 12 ζ u1 t n m l h.cz u7 v5 ut av hmin hg la hw j wax0 wax1 wax2
   ·exact LB fun ζ=>g0 Kw 13 ζ u1 o t n m l u0 h.bi h.cz u7 v5 av hmin hg la j wax0 wax1
   ·exact LB fun ζ=>g0 Kw 14 ζ u1 n m l u0 h.bi h.cz u7 v5 av hmin hg la j wax0 wax1 wax2 wax3
   ·obtain s|s:=ubV hgre (by decide) (-101);obtain x|x:=ubV hkpe (by decide) 334;exact LB fun ζ=>g0 Kw 15 ζ u1 o n m l h.bi h.cz u7 ut av hg la j wax0 wax1 wax2 s x;obtain u4|u4:=ubV hgap (by decide) 309;exact LB fun ζ=>g0 Kx 0 ζ u1 o n l h.bi h.so h.cz u7 ut av hg la j wax0 wax1 wax2 x u4;obtain v7|v7:=ubV hkpe (by decide) 335;exact XF (FQ.f8 Y21 0 m u0 h.b0 h.so ie s u4 v7);obtain v3|v3:=ubV hgre (by decide) (-102);obtain v8|v8:=ubV hwke (by decide) 2023;rcases h.uCases with v2|⟨v2,l3,l4,l8,l9⟩;rcases h.vCases with v1|⟨v1,l5,m0,m1,m2,m3⟩;exact LB fun ζ=>g0 Kx 1 ζ u1 o n u0 h.bi h.cz u7 v5 hg la j wax0 wax1 wax2 v3 v8 v2 v1;exact LB fun ζ=>g0 Kx 2 ζ u1 o n l h.bi h.so h.cz u7 v5 hg j wax0 wax1 wax2 u4 v2 v1 l5;exact LB fun ζ=>g0 Kx 3 ζ u1 o n m l h.bi h.so h.cz u7 um hg j wax0 wax1 wax2 u4 l3 l4;obtain v2|v2:=step53 G 2076;exact LB fun ζ=>g0 Kx 4 ζ u1 o n l h.bi h.so h.cz u7 ut av hg la j wax0 wax1 wax2 v8 v2;obtain v1|v1:=ubV hwke (by decide) 2024;exact XF (p0 K15 0 j g0x0 wax0 v3 v2 v1);obtain v9|v9:=ubS y0 (by decide) 726;exact XF (p0 K15 1 hg j wax0 v3 v1 v9);obtain v6|v6:=ubV hgap (by decide) 312;exact LB fun ζ=>g0 Kx 5 ζ u1 o n l h.bi h.so h.cz u7 ut av hg la j wax0 wax1 wax2 v9 v6;obtain v4|v4:=ubV hgre (by decide) (-103);exact LB fun ζ=>g0 Kx 6 ζ u1 o n m l u0 h.bi h.cz u7 v5 av hg la j wax0 wax1 wax2 v4;exact LB fun ζ=>g0 Kx 7 ζ u1 o n m l u0 h.cz u7 v5 av hg la j wax0 wax1 wax2 v6 v4;exact LB fun ζ=>g0 Kx 8 ζ u1 o n m l u0 h.cz u7 v5 av hg la j wax0 wax1 wax2 v7 v3;exact LB fun ζ=>g0 Kx 9 ζ u1 o n m l u0 h.cz u7 v5 av hmin hg la j wax0 wax1 wax2 s
   ·rcases h.ubv high with ⟨s,u2⟩|⟨s,u2,u8,u5⟩|⟨s,u2,u8,u5⟩|⟨s,u2,u8,u5,k4⟩|⟨s,u2,u8,u5,k4⟩;rcases h.cash67 with x|⟨x,d⟩;exact XF (p1 Y8 0 s x);obtain u4|u4:=h.byT74 686;linarith only[u7,u1,t,l,h.bi,h.cz,u9,av,hmin,ie,lm,j,u6,g0x0,wax0,wax1,wax2,d,u4];obtain v7|v7:=ubV h4 (by decide) 768;exact LB fun ζ=>g0 Kx 10 ζ u1 t n m l h.bi h.cz u9 av lm j u6 g0x0 wax0 wax1 wax2 u4 v7;obtain v3|v3:=ubV hgap (by decide) 342;exact LB fun ζ=>g0 Kx 11 ζ u1 t n m l h.bi h.cz u9 av lm j g0x0 wax0 wax1 wax2 d v7 v3;obtain v8|v8:=ubV hwke (by decide) 2224;exact XF (t0 Kv 5 n m l u0 lm j g0x0 wax0 v3 v8);obtain v2|v2:=ubV hkpe (by decide) 428;exact XF (t0 Kv 6 m u0 ie lm j g0x0 wax0 v3 v8 v2);obtain v1|v1:=ubV hgap (by decide) 343;exact LB fun ζ=>g0 Kx 12 ζ u1 t n m l h.bi h.cz u9 av lm j g0x0 wax0 wax1 wax2 d v2 v1;obtain v9|v9:=ubV hkpe (by decide) 429;exact XF (t0 Kv 7 m l u0 ie lm j g0x0 wax0 v1 v9);obtain v6|v6:=ubV hgap (by decide) 344;rcases h.uCases with v4|⟨v4,m4,l6,m5,m6⟩;exact LB fun ζ=>g0 Kx 13 ζ u1 t n m l h.bi h.cz u9 lm j g0x0 wax0 wax1 wax2 d v9 v6 v4;exact LB fun ζ=>g0 Kx 14 ζ u1 t n m l h.bi h.cz u9 um lm j g0x0 wax0 wax1 wax2 d v1 l6;obtain v4|v4:=ubV hwke (by decide) 2237;exact XF (t0 Kv 8 n m l u0 lm j g0x0 wax0 v6 v4);obtain y4|y4:=h.byH74 129;exact XF (p0 K15 2 j g0x0 wax0 v6 v4 y4);obtain w1|w1:=ubV hkpe (by decide) 433;exact XF (t0 Kv 9 h.q.he.1 m u0 ie lm j g0x0 wax0 y4 w1);obtain w3|w3:=ubV hgap (by decide) 347;exact LB fun ζ=>g0 Kx 15 ζ u1 t n m l h.bi h.cz u9 av lm j g0x0 wax0 wax1 wax2 d y4 w3;obtain w4|w4:=ubV hkpe (by decide) 434;exact XF (t0 Kv 10 m l u0 ie lm j g0x0 wax0 w3 w4);obtain y1|y1:=ubV hrp (by decide) (-349);obtain w6|w6:=ubV hwke (by decide) 2263;exact XF (t0 Kv 11 n m l u0 lm g0x0 wax0 y1 w6);obtain y5|y5:=h.byH74 130;exact XF (j1 K1n 0 g0x0 wax0 y1 w6 y5);obtain w7|w7:=h.byT74 702;linarith only[u7,u1,t,l,h.bi,h.cz,u9,av,ie,lm,j,u6,g0x0,wax0,wax1,wax2,d,y5,w7];obtain y6|y6:=ubV h4 (by decide) 786;exact LB fun ζ=>g0 K6 0 ζ u1 t n m l h.bi h.cz u9 av lm j u6 g0x0 wax0 wax1 wax2 w7 y6;obtain w8|w8:=ubV hkpe (by decide) 437;exact XF (t0 Kv 12 h.q.he.1 m u0 ie lm j g0x0 wax0 y6 w8);obtain w9|w9:=ubS y0 (by decide) 699;exact XF (p0 K15 3 n hg j wax0 y6 w8 w9);obtain k0|k0:=ubV hwke (by decide) 2276;exact LB fun ζ=>g0 K6 1 ζ u1 t n m l h.bi h.cz u9 av lm j g0x0 wax0 wax1 wax2 d w9 k0;obtain k1|k1:=ubV hkpe (by decide) 438;exact LB fun ζ=>g0 K6 2 ζ u1 t m u0 h.bi h.cz u9 av ie j u6 g0x0 wax0 wax1 wax2 w7 k0 k1;obtain y8|y8:=ubV hgap (by decide) 351;exact LB fun ζ=>g0 K6 3 ζ u1 t n m l h.bi h.cz u9 av lm j g0x0 wax0 wax1 wax2 d k1 y8;obtain k2|k2:=ubV hkpe (by decide) 439;exact XF (t0 Kv 13 m l u0 ie lm j g0x0 wax0 y8 k2);obtain y2|y2:=ubV hgap (by decide) 352;exact LB fun ζ=>g0 K6 4 ζ u1 t n m l h.bi h.cz u9 av lm j g0x0 wax0 wax1 wax2 d k2 y2;obtain y9|y9:=ubV hwke (by decide) 2289;exact XF (t0 Kv 14 n m l u0 lm j g0x0 wax0 y2 y9);obtain w0|w0:=h.byH74 132;exact XF (p0 K15 4 j g0x0 wax0 y2 y9 w0);exact LB fun ζ=>g0 K6 5 ζ u1 t n m l h.bi h.cz u9 av lm j u6 g0x0 wax0 wax1 wax2 d w0;exact LB fun ζ=>g0 K6 6 ζ u1 t n m l h.bi h.cz u9 av lm j g0x0 wax0 wax1 wax2 d w4 y1;obtain x|x:=step53 p 6773;exact LB fun ζ=>g0 K6 7 ζ u1 t m l h.bi h.cz ut hmin j g0x0 wax0 wax1 wax2 s u2 u8 u5 x;obtain u4|u4:=h.byH74 128;exact LB fun ζ=>g0 K6 8 ζ u1 t n l u0 h.bi h.cz ut lm j u6 g0x0 wax0 wax1 wax2 s x u4;exact LB fun ζ=>g0 K6 9 ζ u1 t n m l h.bi h.cz ut j u6 g0x0 wax0 wax1 wax2 s u8 u5 u4;rcases h.vCases with x|⟨x,d,v0,u3,l2,m7⟩;exact LB fun ζ=>g0 K6 10 ζ u1 t n h.bi h.cz ut hmin lm j high.w5 g0x0 wax0 wax1 wax2 s u2 u5 x;exact XF (j1 K1n 1 n h.q.hi u6 u8 x d);exact LB fun ζ=>g0 K6 11 ζ u1 t m l h.bi h.cz ut hmin ie lm j g0x0 wax0 wax1 wax2 s u2 u5;exact LB fun ζ=>g0 K6 11 ζ u1 t m l h.bi h.cz ut hmin ie lm j g0x0 wax0 wax1 wax2 s u2 u5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.ubv high with ⟨s,u2⟩|⟨s,u2,u8,u5⟩|⟨s,u2,u8,u5⟩|⟨s,u2,u8,u5,k4⟩|⟨s,u2,u8,u5,k4⟩;rcases h.cash67 with x|⟨x,d⟩;exact XF (p1 Y8 0 s x);exact LB fun ζ=>g0 K6 12 ζ u1 o t n m l h.bi h.cz u9 av hmin lm j u6 g0x0 wax0 y7 d;exact LB fun ζ=>g0 K6 13 ζ u1 o t n m l h.bi h.cz ut hmin j u6 g0x0 wax0 y7 s u8 u5;exact LB fun ζ=>g0 K6 14 ζ u1 o t n l h.bi h.cz ut hmin lm j high.w5 g0x0 wax0 y7 s u2 u5;exact LB fun ζ=>g0 K6 15 ζ u1 o t m l h.bi h.cz ut hmin ie lm j g0x0 wax0 y7 s u2 u5;exact LB fun ζ=>g0 K6 15 ζ u1 o t m l h.bi h.cz ut hmin ie lm j g0x0 wax0 y7 s u2 u5
    ·rcases h.ubv high with ⟨s,u2⟩|⟨s,u2,u8,u5⟩|⟨s,u2,u8,u5⟩|⟨s,u2,u8,u5,k4⟩|⟨s,u2,u8,u5,k4⟩;rcases h.cash67 with x|⟨x,d⟩;exact XF (p1 Y8 0 s x);exact LB fun ζ=>g0 Ka 0 ζ u1 o t n m l h.bi h.cz u9 av hmin lm j u6 g0x0 wax1 ge8 d;exact LB fun ζ=>g0 Ka 1 ζ u1 o t n m l h.bi h.cz ut hmin j u6 g0x0 wax1 ge8 s u8 u5;exact LB fun ζ=>g0 Ka 2 ζ u1 o t n l h.bi h.cz ut hmin lm j high.w5 g0x0 wax1 ge8 s u2 u5;exact LB fun ζ=>g0 Ka 3 ζ u1 o t n m h.bi h.cz ut hmin ie lm j g0x0 wax1 ge8 s u2 u5;exact LB fun ζ=>g0 Ka 3 ζ u1 o t n m h.bi h.cz ut hmin ie lm j g0x0 wax1 ge8 s u2 u5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb2 g0x0 with s|⟨s,u2⟩|s
   ·exact LB fun ζ=>g0 Ka 4 ζ o t n m l u0 h.bi h.cz u7 v5 av hmin la j g0x0 g0x1 y s
   ·exact LB fun ζ=>g0 Ka 5 ζ t n m l u0 h.bi h.cz u7 v5 av hmin la j g0x0 g0x1 y s u2
   ·rcases h.ubv high with ⟨x,d⟩|⟨x,d,v0,u3⟩|⟨x,d,v0,u3⟩|⟨x,d,v0,u3,l2⟩|⟨x,d,v0,u3,l2⟩
    ·rcases h.cash67 with u4|⟨u4,k6⟩;exact XF (p1 Y8 0 x u4);exact LB fun ζ=>g0 Ka 6 ζ o t n m l h.bi h.cz u9 av hmin lm j u6 g0x0 g0x1 y s k6
    ·obtain u4|u4:=ubV hrp (by decide) (-684)
     ·obtain v7|v7:=ubV hkpe (by decide) 726
      ·exact XF (t0 Kv 15 n m l u0 lm g0x0 s d u4 v7)
      ·obtain v3|v3:=ubV hgap (by decide) 684;exact LB fun ζ=>g0 Ka 7 ζ o t n m l h.bi h.cz ut j g0x0 g0x1 y s x v0 u3 v7 v3;obtain v8|v8:=ubV hkpe (by decide) 727;exact XF (p0 K15 5 n u0 j g0x0 s d v3 v8);obtain v2|v2:=ubV hgap (by decide) 685;exact LB fun ζ=>g0 Ka 8 ζ o t n m l h.bi h.cz ut j g0x0 g0x1 y s x v0 u3 v8 v2;obtain v1|v1:=ubV hkpe (by decide) 728;exact XF (p0 K15 6 n u0 j g0x0 s d v2 v1);obtain v9|v9:=ubV hgap (by decide) 686;exact LB fun ζ=>g0 Ka 9 ζ o t n m l h.bi h.cz ut j g0x0 g0x1 y s x v0 u3 v1 v9;obtain v6|v6:=ubV hkpe (by decide) 729;exact XF (p0 K15 7 n u0 j g0x0 s d v9 v6);obtain v4|v4:=ubV hgap (by decide) 687;exact LB fun ζ=>g0 Ka 10 ζ o t n m l h.bi h.cz ut j g0x0 g0x1 y s x v0 u3 v6 v4;obtain y4|y4:=ubV hkpe (by decide) 730;exact XF (p0 K15 8 n u0 j g0x0 s d v4 y4);obtain w1|w1:=ubV hrp (by decide) (-689);obtain w3|w3:=ubV hkpe (by decide) 731;exact XF (t0 K1s 0 n m l u0 lm g0x0 s d w1 w3);obtain w4|w4:=ubS y0 (by decide) 1376;exact LB fun ζ=>g0 Ka 11 ζ o t n m l h.bi h.cz ut j g0x0 g0x1 y x v0 u3 w1 w3 w4;obtain y1|y1:=ubV hgap (by decide) 689;exact LB fun ζ=>g0 Ka 12 ζ o t m l h.bi h.cz ut j g0x0 g0x1 y s x d v0 u3 w4 y1;obtain w6|w6:=ubV hwke (by decide) 4221;exact XF (p0 K15 9 n u0 j g0x0 s d y1 w6);obtain y5|y5:=step53 G 4136;exact LB fun ζ=>FQ.f19 K1j 4 ζ o t m l h.bi h.cz ut yn ya j g0x0 g0x1 y x v0 u3 y1 w6 y5;obtain w7|w7:=ubV hwke (by decide) 4222;exact XF (t0 K1s 1 n m l u0 lm g0x0 s y5 w7);obtain y6|y6:=ubS y0 (by decide) 1378;exact XF (j1 K1n 2 n m l u0 lm y5 y6);obtain w8|w8:=ubV hgap (by decide) 690;exact LB fun ζ=>g0 Ka 13 ζ o t m l h.bi h.cz ut j g0x0 g0x1 y s x d v0 u3 y6 w8;obtain w9|w9:=ubV hwke (by decide) 4227;exact XF (p0 K15 10 n u0 j g0x0 s d w8 w9);obtain k0|k0:=step53 k 2933;exact XF (p0 K15 11 n u0 j g0x0 s d w9 k0);obtain k1|k1:=ubS y0 (by decide) 1380;exact LB fun ζ=>g0 Ka 14 ζ o t n m l u0 h.bi h.cz ut lm u6 g0x0 g0x1 y x u3 k0 k1;obtain y8|y8:=ubV hgap (by decide) 691;exact LB fun ζ=>g0 Ka 15 ζ o t n m l h.bi h.cz ut j g0x0 g0x1 y s x d u3 k1 y8;obtain k2|k2:=step53 k 2937;exact XF (p0 K15 12 n u0 j g0x0 s d y8 k2);obtain y2|y2:=ubV hwke (by decide) 4234;exact LB fun ζ=>g0 Kb 0 ζ o t n m l u0 h.bi h.cz ut j g0x0 g0x1 y x u3 y8 k2 y2;obtain y9|y9:=ubS y0 (by decide) 1382;exact LB fun ζ=>g0 Kb 1 ζ o t n m l u0 h.bi h.cz ut lm u6 g0x0 g0x1 y x u3 y2 y9;obtain w0|w0:=ubV hgap (by decide) 692;exact LB fun ζ=>g0 Kb 2 ζ o t n m l h.bi h.cz ut j g0x0 g0x1 y s x d u3 y9 w0;obtain k7|k7:=step53 p 3408;exact XF (g1 K1t 0 n m l j g0x0 s d u3 w0 k7);obtain k5|k5:=ubV hwke (by decide) 4240;obtain k3|k3:=ubV hb0 (by omega) 11;obtain y3|y3:=h.byH74 129;exact XF (p0 K15 13 j g0x0 y2 w0 k3 y3);exact XF (t0 K1s 2 n m l u0 lm g0x0 s k5 y3);exact XF (FQ.f5 K1z 0 hmin y9 k5 k3);obtain k3|k3:=ubS y0 (by decide) 1384;exact LB fun ζ=>g0 Kb 3 ζ o t n m l u0 h.bi h.cz ut lm u6 g0x0 g0x1 y x u3 k5 k3;obtain y3|y3:=ubV hgap (by decide) 693;exact LB fun ζ=>g0 Kb 4 ζ o t l h.bi h.cz ut ie j g0x0 g0x1 y s x v0 u3 k7 k3 y3;obtain k8|k8:=step53 p 3413;exact XF (g1 K1t 1 n m l j g0x0 s d u3 y3 k8);obtain k9|k9:=ubV hwke (by decide) 4246;exact LB fun ζ=>g0 Kb 5 ζ o t n m l u0 h.bi h.cz ut lm u6 g0x0 g0x1 y x y3 k8 k9;obtain l0|l0:=h.byH74 130;exact LB fun ζ=>g0 Kb 6 ζ o t n m l h.bi h.cz ut j g0x0 g0x1 y x d u3 y3 k9 l0;exact LB fun ζ=>g0 Kb 7 ζ o t n m l h.bi h.cz ut j u6 g0x0 g0x1 y s x v0 u3 l0;exact LB fun ζ=>g0 Kb 8 ζ o t n m l h.bi h.cz ut j g0x0 g0x1 y s x v0 u3 y4 w1
     ·exact LB fun ζ=>g0 Kb 9 ζ o t m l h.bi h.cz ut hmin j g0x0 g0x1 y s x d v0 u3 u4
    ·rcases h.vCases with u4|⟨u4,k6,m8,m9,n0,n1⟩;exact LB fun ζ=>g0 Kb 10 ζ o t n h.bi h.cz ut hmin lm j high.w5 g0x0 g0x1 y s x d u3 u4;exact XF (j1 K1n 1 n h.q.hi u6 v0 u4 k6)
    ·exact LB fun ζ=>g0 Kb 11 ζ o t m l h.bi h.cz ut hmin ie lm j g0x0 g0x1 y s x d u3
    ·exact LB fun ζ=>g0 Kb 11 ζ o t m l h.bi h.cz ut hmin ie lm j g0x0 g0x1 y s x d u3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with s|⟨s,u2,u8⟩|s;exact LB fun ζ=>g0 Kb 12 ζ o t n m l u0 h.bi h.cz u7 v5 av cm hmin la j g0x0 y s;exact LB fun ζ=>g0 Kb 13 ζ n m l u0 h.bi h.cz u7 v5 av cm hmin la j g0x0 y s u2 u8;exact LB fun ζ=>g0 Kb 14 ζ o t n m l h.bi h.cz v5 u9 av cm hmin lm j u6 g0x0 y s
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact LB fun ζ=>g0 Kb 15 ζ o t n m l u0 h.bi h.cz u7 v5 u9 av hmin lm u6 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofG25663x398taltr7
