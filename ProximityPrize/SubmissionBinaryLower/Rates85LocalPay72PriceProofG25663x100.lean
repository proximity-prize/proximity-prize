import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.BranchP64Cert0x66
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalPay72PriceProofG25663x236
import ProximityPrize.SubmissionBinaryLower.Rates85OuterBand72
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
noncomputable section
private theorem LB {a b : Int} (h : a < b → False) : b ≤ a := Int.not_lt.mp h
private theorem XF {p : Prop} (h : False) : p := False.elim h
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17 → j0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → g0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → p0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8 → r0
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → t0
private def qA9:Int:=60000000000
private def qB5:Int:=2017187190
private def qC3:Int:=743434766
private def qC6:Int:=916743752
private def qD0:Int:=2198191602
private def qF2:Int:=180000000000
private def qF4:Int:=1090523906
private def qF5:Int:=13605404522
private def qG1:Int:=5452619530
private def qG8:Int:=360000000000
private def qG9:Int:=2750231256
private def qH1:Int:=12103123140
private def qH4:Int:=6051561570
private def qH5:Int:=2230304298
private def qH6:Int:=13189149612
private def qH8:Int:=1627824700
private def qH9:Int:=120000000000
private def qI4:Int:=5500462512
private def qI5:Int:=4460608596
private def qI6:Int:=6594574806
private def qI7:Int:=2181047812
private def qK5:Int:=1486869532
private def qK7:Int:=119999988000
private def qL3:Int:=30466458444
private def qL4:Int:=27210809044
private def qL8:Int:=4034374380
private def qL9:Int:=4396383204
private def qM0:Int:=1833487504
private def qN6:Int:=3271571718
private def qO0:Int:=1635785859
private def qO3:Int:=59999994000
private def qP4:Int:=18314192663
private def qT7:Int:=16357858590
private def qT9:Int:=21180762813
private def qV0:Int:=683567731
private def qV2:Int:=720000000000
private def qV3:Int:=136054045220
private def qW2:Int:=8655980324
private def qW3:Int:=5015298822
private def qX8:Int:=30000000000
private def qY1:Int:=24206246280
private def qY2:Int:=11000925024
private def qY3:Int:=10085935950
private def qY4:Int:=67438019736
private def qY5:Int:=10905239060
private def qY6:Int:=26396896694
private def kA3:Int:=109885155978
private def kC2:Int:=8921217192
private def kC3:Int:=4583718760
private def kC4:Int:=3717173830
private def kE8:Int:=26378299224
private def kE9:Int:=91399375332
private def kF0:Int:=55239014550
private def kF1:Int:=77155872622
private def kF2:Int:=56447061726
private def kF3:Int:=40816213566
private def kH3:Int:=300000000000
private def kI7:Int:=8139123500
private def kI8:Int:=2817107220
private def kM0:Int:=81632427132
private def kM2:Int:=20529539684
private def kM3:Int:=59107725238
private def kM4:Int:=50777430740
private def kM5:Int:=16278247000
private def kM6:Int:=45699687666
private def kO3:Int:=406956175
private def kP3:Int:=4883474100
private def kP4:Int:=1220868525
private def kP7:Int:=8202812772
private def kP8:Int:=5468541848
private def kP9:Int:=3025780785
private def kQ0:Int:=1375115628
open ProximityPrize.SubmissionBinaryLower.LPR
section ProofsLocalPay72PriceProofG25663x100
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
theorem uCg7:MixRules62 .psi 256 ⟨28115209978,26841331826,-29999997000,5148042627,19327786522,-24475813149,-4328251586,0,710338232,30000005000,545394527,802532916,-10317850084,100,1000167895,0,472781020⟩ 343692553:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hc
  have x:=h.q.hL
  have y:=h.q.hr
  have o:=h.q.hv.1
  have u0:=h.limit
  have u1:=h.q.he.1
  have u5:=h.q.hv.2
  have u8:=h.q.hi
  have v1:=h.pay.pole.1
  have v4:=hz.hw
  have v5:=h.q.he.2
  have v7:=h.pay.floor
  have y2:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨n,s,y8,y5⟩|⟨n,s⟩|⟨n,s⟩|⟨n,s⟩|⟨n,s⟩
  ·have fee73:=uo5 (by decide) n mix
   try simp only[ubq,psiSpec] at fee73
   rcases fee73 with ⟨u7,v6,v8,y1⟩|⟨u7,v6,v8,y1,y6⟩;linarith only[ζ,t,u8,h.q.hs,h.bi,h.cz,y2,v1,un,ue,ezr,erz,n,s,y5,y1];linarith only[ζ,t,u8,h.q.hs,h.bi,y2,v1,un,ue,ezr,erz,n,s,y5,y1,y6]
  ·have fee73:=ukU (by decide) n mix
   try simp only[ubq,psiSpec] at fee73
   rcases h.noGPay with u7|⟨u7,v6⟩|u7
   ·exact r0 Y2p 0 u1 o u5 h.b0 h.so az v4 n u7
   ·rcases h.cash67 with m|⟨m,u3⟩;exact g0 Yj 0 u7 m;rcases fee73 with ⟨u6,j⟩|⟨u6,j,v2⟩;obtain d|d:=step53 T 513;obtain l|l:=h.byT74 128;linarith only[ζ,t,x,u8,o,y,h.bi,h.cz,ur,erz,az,v4,n,s,u3,j,l];linarith only[un,d,l];obtain l|l:=h.byT74 128;linarith only[ζ,t,x,u1,o,h.bi,h.cz,v7,ezr,erz,az,n,s,u3,j,d,l];obtain u2|u2:=step53 w 0;linarith only[ζ,t,x,o,y,h.q.ha,h.bi,h.cz,v7,re,ezr,erz,n,s,j,l,u2];obtain y3|y3:=h.byT74 130;rcases h.uCases with y0|⟨y0,y9,w0,w1,w2⟩;obtain y4|y4:=step53 p 440;linarith only[ζ,t,x,u1,o,h.bi,h.cz,erz,az,n,s,u3,j,u2,y3,y0,y4];linarith only[ζ,t,x,u1,o,h.bi,h.cz,v7,erz,az,n,s,u3,j,u2,y0,y4];linarith only[ζ,t,x,u1,o,h.bi,h.cz,v7,ezr,erz,az,n,s,u3,j,l,y0];linarith only[ζ,t,x,o,y,h.bi,h.cz,v7,ez,ezr,erz,az,v4,n,s,j,y3];linarith only[ζ,t,x,o,y,h.bi,v7,ur,ezr,erz,az,v4,n,s,u3,j,v2]
   ·rcases h.ucJ with ⟨m,u3⟩|⟨m,u3⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩
    ·rcases h.cash67 with u6|⟨u6,j⟩;exact g0 Yj 0 m u6;rcases fee73 with ⟨d,v3⟩|⟨d,v3,y7⟩;linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,av,ezr,erz,n,s,u7,j,v3];linarith only[ζ,t,x,u1,o,u5,y,h.bi,av,ezr,erz,n,s,u7,j,v3,y7]
    ·rcases fee73 with ⟨u6,j⟩|⟨u6,j,v2⟩;linarith only[ζ,t,x,v5,u8,h.bi,h.cz,u0,v1,un,ez,ezr,n,s,u7,u3,j];linarith only[ζ,t,x,v5,u8,h.bi,u0,v1,un,ez,ezr,n,s,u7,u3,j,v2]
    ·rcases fee73 with ⟨u6,j⟩|⟨u6,j,v2⟩;rcases h.ucM with d|d|d|d|⟨d,v3⟩|d|d|d;exact g0 Yj 1 m d;exact p0 Y18 0 u3 d;linarith only[ζ,t,x,u1,u8,o,y,h.bi,h.cz,ut,erz,n,s,m,u4,j,d];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,d];linarith only[ζ,t,x,o,y,h.bi,h.cz,u0,ut,ezr,erz,n,s,m,j,d,v3];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,ut,erz,n,s,m,u9,j,d];linarith only[ζ,t,x,o,u5,y,h.bi,h.cz,u0,re,ut,erz,n,s,m,j,d];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,d];linarith only[ζ,t,x,u1,o,u5,y,h.bi,u0,ut,erz,n,s,m,u4,j,v2]
    ·rcases fee73 with ⟨u6,j⟩|⟨u6,j,v2⟩;rcases h.zero66 with d|d|d|d;exact g0 Yj 1 m d;exact p0 Y18 0 u3 d;rcases h.zero67 with l|l|l|⟨l,v0⟩|l|l|l;exact g0 Yj 1 m l;exact p0 Y18 0 u3 l;rcases h.ucM with u2|u2|u2|u2|⟨u2,v9⟩|u2|u2|u2;exact g0 Yj 1 m u2;exact p0 Y18 0 u3 u2;linarith only[ζ,t,x,u1,u8,y,h.bi,h.cz,ut,erz,v4,n,s,m,j,l,u2];linarith only[ζ,t,x,u1,u5,y,h.bi,h.cz,u0,ut,erz,v4,n,s,m,j,u2];linarith only[ζ,t,x,y,h.bi,h.cz,u0,ut,ezr,erz,n,s,m,j,d,u2,v9];linarith only[ζ,t,x,y,h.bi,h.cz,ut,erz,v4,n,s,m,u9,u4,j,d,u2];linarith only[ζ,t,x,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,d,u2];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,u2];rcases h.ucM with u2|u2|u2|u2|⟨u2,v9⟩|u2|u2|u2;exact g0 Yj 1 m u2;exact p0 Y18 0 u3 u2;linarith only[ζ,t,x,u8,y,h.bi,h.cz,ut,ezr,erz,n,s,m,j,d,v0,u2];linarith only[ζ,t,x,u1,u5,y,h.bi,h.cz,u0,ut,erz,v4,n,s,m,j,u2];linarith only[ζ,t,x,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,d,u2,v9];linarith only[ζ,t,x,o,y,h.bi,h.cz,ut,erz,n,s,m,u9,u4,j,d,u2];linarith only[ζ,t,x,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,d,u2];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,u2];linarith only[ζ,t,x,u8,y,h.bi,h.cz,ut,av,erz,n,s,m,u4,j,d,l];rcases h.ucM with u2|u2|u2|u2|⟨u2,v9⟩|u2|u2|u2;exact g0 Yj 1 m u2;exact p0 Y18 0 u3 u2;linarith only[ζ,t,x,y,h.bi,h.cz,ut,ezr,erz,n,s,m,u4,j,d,l,u2];linarith only[ζ,t,x,u1,u5,y,h.bi,h.cz,u0,ut,erz,v4,n,s,m,j,u2];linarith only[ζ,t,x,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,d,u2,v9];linarith only[ζ,t,x,o,y,h.bi,h.cz,ut,erz,n,s,m,u9,u4,j,d,u2];linarith only[ζ,t,x,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,d,u2];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,u2];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,l];rcases h.zero67 with l|l|l|⟨l,v0⟩|l|l|l;exact g0 Yj 1 m l;exact p0 Y18 0 u3 l;linarith only[ζ,t,x,u1,u8,o,y,h.bi,h.cz,ut,erz,n,s,m,j,d,l];linarith only[ζ,t,x,y,h.bi,h.cz,re,ut,ue,ezr,erz,n,s,m,j,d,v0];linarith only[ζ,t,x,o,y,h.q.ha,h.bi,h.cz,ut,ezr,erz,n,s,m,u4,j,l];linarith only[ζ,t,x,y,h.bi,h.cz,re,ut,ezr,erz,n,s,m,u9,j,d,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,ut,erz,n,s,m,u9,j,d,l];linarith only[ζ,t,x,v5,u8,o,h.bi,u0,v1,un,ezr,erz,n,s,u4,j,v2]
    ·rcases fee73 with ⟨u6,j⟩|⟨u6,j,v2⟩;linarith only[ζ,t,x,o,y,h.bi,h.cz,re,ut,ez,erz,n,s,m,u9,u4,j];linarith only[ζ,t,x,o,y,h.bi,re,ut,ez,erz,n,s,m,u9,u4,j,v2]
    ·rcases fee73 with ⟨u6,j⟩|⟨u6,j,v2⟩;rcases h.zero67 with d|d|d|⟨d,v3⟩|d|d|d;exact g0 Yj 1 m d;exact p0 Y18 0 u3 d;rcases h.ucM with l|l|l|l|⟨l,v0⟩|l|l|l;exact g0 Yj 1 m l;exact p0 Y18 0 u3 l;linarith only[ζ,t,x,u1,u8,o,y,h.bi,h.cz,ut,erz,n,s,m,j,d,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,o,y,h.bi,h.cz,u0,ut,ezr,erz,n,s,m,j,l,v0];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,ut,ez,erz,n,s,m,u4,j,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];rcases h.ucM with l|l|l|l|⟨l,v0⟩|l|l|l;exact g0 Yj 1 m l;exact p0 Y18 0 u3 l;linarith only[ζ,t,x,u8,o,y,h.bi,h.cz,ut,ezr,erz,n,s,m,j,v3,l];linarith only[ζ,t,x,u1,y,h.bi,h.cz,u0,ut,ez,erz,v4,n,s,m,j,l];linarith only[ζ,t,x,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l,v0];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,ut,erz,n,s,m,u4,j,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,ut,erz,n,s,m,u4,j,d];rcases h.ucM with l|l|l|l|⟨l,v0⟩|l|l|l;exact g0 Yj 1 m l;exact p0 Y18 0 u3 l;linarith only[ζ,t,x,y,h.bi,h.cz,re,ut,ezr,erz,n,s,m,u4,j,d,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l,v0];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,ut,erz,n,s,m,u4,j,l];linarith only[ζ,t,x,o,u5,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,l];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,d];linarith only[ζ,t,x,v5,u8,h.bi,u0,v1,un,ez,ezr,n,s,u7,u4,j,v2]
    ·rcases fee73 with ⟨u6,j⟩|⟨u6,j,v2⟩;rcases h.zero67 with d|d|d|⟨d,v3⟩|d|d|d;exact g0 Yj 1 m d;exact p0 Y18 0 u3 d;rcases h.ucM with l|l|l|l|⟨l,v0⟩|l|l|l;exact g0 Yj 1 m l;exact p0 Y18 0 u3 l;linarith only[ζ,t,x,u1,u8,o,y,h.bi,h.cz,ut,erz,n,s,m,j,d,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,v0];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,ut,ez,erz,n,s,m,u4,j,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];rcases h.ucM with l|l|l|l|⟨l,v0⟩|l|l|l;exact g0 Yj 1 m l;exact p0 Y18 0 u3 l;linarith only[ζ,t,x,u8,o,y,h.bi,h.cz,ut,ezr,erz,n,s,m,j,v3,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,o,u5,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,v0];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,ut,erz,n,s,m,u4,j,l];linarith only[ζ,t,x,o,u5,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,l];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,ut,erz,n,s,m,u4,j,d];rcases h.ucM with l|l|l|l|⟨l,v0⟩|l|l|l;exact g0 Yj 1 m l;exact p0 Y18 0 u3 l;linarith only[ζ,t,x,y,h.bi,h.cz,re,ut,ezr,erz,n,s,m,u4,j,d,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,o,u5,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,v0];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,ut,erz,n,s,m,u4,j,l];linarith only[ζ,t,x,o,u5,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,l];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,d];linarith only[ζ,t,x,v5,u8,h.bi,u0,v1,un,ez,ezr,n,s,u7,u4,j,v2]
  ·have fee73:=uih (by decide) n mix
   try simp only[ubq,psiSpec] at fee73
   rcases h.noGPay with u7|⟨u7,v6⟩|u7
   ·exact r0 Y2p 1 u1 o u5 h.b0 h.so az v4 n u7
   ·rcases h.cash67 with m|⟨m,u3⟩
    ·exact g0 Yj 0 u7 m
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,o,y,h.bi,h.cz,v7,ur,ezr,erz,az,v4,n,s,u3,j]
   ·rcases h.ucJ with ⟨m,u3⟩|⟨m,u3⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩
    ·rcases h.cash67 with u6|⟨u6,j⟩
     ·exact g0 Yj 0 m u6
     ·rcases fee73 with ⟨d,v3⟩
      ·linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,av,ezr,erz,n,s,u7,j,v3]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,v5,u8,h.bi,h.cz,u0,v1,un,ez,ezr,n,s,u7,u3,j]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,u4,j]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,v5,u8,o,h.bi,h.cz,u0,v1,un,ezr,erz,n,s,u4,j]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,o,y,h.bi,h.cz,ut,ez,ezr,erz,n,s,m,u9,u4,j]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,v5,u8,h.bi,h.cz,u0,v1,un,ez,ezr,n,s,u7,u4,j]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,v5,u8,h.bi,h.cz,u0,v1,un,ez,ezr,n,s,u7,u4,j]
  ·have fee73:=uiS (by decide) n mix
   try simp only[ubq,psiSpec] at fee73
   rcases h.noGPay with u7|⟨u7,v6⟩|u7
   ·exact r0 Y2p 2 u1 o u5 h.b0 h.so az v4 n u7
   ·rcases h.cash67 with m|⟨m,u3⟩
    ·exact g0 Yj 0 u7 m
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,o,y,h.bi,h.cz,v7,ur,ezr,erz,az,v4,n,s,u3,j]
   ·rcases h.ucJ with ⟨m,u3⟩|⟨m,u3⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩
    ·rcases h.cash67 with u6|⟨u6,j⟩
     ·exact g0 Yj 0 m u6
     ·rcases fee73 with ⟨d,v3⟩
      ·linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,av,ezr,erz,n,s,u7,j,v3]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,v5,u8,h.bi,h.cz,u0,v1,un,ez,ezr,n,s,u7,u3,j]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,u4,j]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,v5,u8,o,h.bi,h.cz,u0,v1,un,ezr,erz,n,s,u4,j]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,o,y,h.bi,h.cz,re,ut,ez,erz,n,s,m,u9,u4,j]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,v5,u8,h.bi,h.cz,u0,v1,un,ez,ezr,n,s,u7,u4,j]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,v5,u8,h.bi,h.cz,u0,v1,un,ez,ezr,n,s,u7,u4,j]
  ·have fee73:=ums (by decide) n mix
   try simp only[ubq,psiSpec] at fee73
   rcases fee73 with ⟨u7,v6,v8⟩|⟨u7,v6,v8⟩|⟨u7,v6⟩;linarith only[ζ,t,x,u8,h.bi,h.cz,y2,ut,uv,uk,ez,kz,kwz,n,s,v8];linarith only[ζ,t,x,u8,h.bi,y2,ut,uv,uk,ez,kz,kwz,n,s,v6,v8];linarith only[ζ,t,x,u8,h.bi,h.cz,y2,ut,uv,uk,ez,kz,kwz,s,u7,v6]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hL
  have d:=h.q.hv.2
  have u2:=h.q.hi
  have u3:=h.q.hK
  have u6:=h.q.hv.1
  have u7:=h.pay.pos
  have u8:=h.pay.floor
  have v0:=h.q.ha
  have v5:=h.q.he.1
  have v6:=h.q.he.2
  have v8:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,n⟩|⟨m,n⟩|⟨m,n,v4⟩|⟨m,n,v4⟩|⟨m,n⟩
  ·have fee73:=uib.low mix m
   rcases hf with j|j
   ·rcases fee73 with ⟨y,t⟩
    ·rcases h.fix with l|⟨l,o,u9⟩;obtain x|x:=h.byR74 255;obtain u0|u0:=step53 p 10189;obtain u1|u1:=step53 w (-2566);linarith only[u6,d,v0,u3,u8,ie,u0,u1];obtain u5|u5:=ubV hb0 (by decide) (-49);linarith only[v6,u6,d,u3,x,u1,u5];linarith only[ζ,s,v6,d,u3,h.bi,h.cz,u8,ut,av,cm,hg,n,j,t,l,x,u5];obtain u1|u1:=step53 w (-2566);obtain u5|u5:=step53 p 10193;linarith only[v6,u6,d,u3,uk,lf,l,x,u1,u5];obtain v7|v7:=ubV hb0 (by decide) (-49);linarith only[ζ,s,u6,d,u3,h.bi,h.cz,ut,cm,hg,lf,n,j,t,l,x,v7];linarith only[ζ,s,u6,d,h.bi,h.cz,ut,cm,hg,lf,n,j,t,l,x,u1,v7];obtain u5|u5:=ubV hb0 (by decide) (-49);linarith only[v6,u6,d,u3,x,u1,u5];linarith only[ζ,s,v6,u3,h.bi,h.cz,ut,cm,hg,ie,n,j,t,l,x,u0,u5];rcases h.bucket hg with u0|⟨u0,v1⟩|⟨u0,v1⟩|⟨u0,v1⟩;obtain u1|u1:=ubV hb0 (by decide) (-49);linarith only[ζ,h.q.hc,s,d,u3,h.bi,h.cz,ut,uv,ie,lf,n,t,l,x,u0,u1];linarith only[ζ,h.q.hc,s,u2,u3,h.bi,h.cz,u8,ut,uv,av,ie,n,t,l,x,u0,u1];linarith only[ζ,s,d,u3,h.bi,h.cz,u8,ut,uv,av,ie,lf,n,j,t,l,u0,v1];linarith only[ζ,s,d,u3,h.bi,h.cz,u8,ut,uv,av,ie,lf,n,j,t,l,u0,v1];linarith only[ζ,s,d,u3,h.bi,h.cz,u8,ut,uv,av,ie,lf,n,j,t,l,u0,v1];linarith only[ζ,s,d,v0,u3,h.bi,h.cz,u7,u8,uk,cm,hg,ie,n,j,t,o,u9]
   ·rcases fee73 with ⟨y,t⟩
    ·linarith only[ζ,s,v5,u2,u6,v0,h.b0,h.so,h.cz,u7,v8,av,cm,hg,m,n,j,t]
  ·have fee73:=uib.one mix m (by decide)
   rcases hf with j|j
   ·rcases h.far1 hg more m with y|y
    ·rcases fee73 with ⟨l,o,u9⟩
     ·linarith only[ζ,s,u2,h.b0,h.so,h.cz,u7,um,ut,uv,cm,hg,ie,m,n,j,u9]
    ·rcases h.bucket hg with l|⟨l,o⟩|⟨l,o⟩|⟨l,o⟩
     ·exact g0 Yj 2 y l
     ·rcases fee73 with ⟨x,v2,u4⟩
      ·linarith only[ζ,s,u2,h.b0,h.so,h.cz,u7,um,ut,uv,ie,m,n,j,y,o,u4]
     ·rcases fee73 with ⟨x,v2,u4⟩
      ·linarith only[ζ,s,u2,h.b0,h.so,h.cz,u7,um,ut,uv,ie,m,n,j,l,o,u4]
     ·rcases fee73 with ⟨x,v2,u4⟩
      ·linarith only[ζ,s,u2,h.b0,h.so,h.cz,u7,um,ut,uv,ie,m,n,j,l,o,u4]
   ·rcases h.far1 hg more m with y|y
    ·rcases fee73 with ⟨l,o,u9⟩
     ·linarith only[ζ,s,v5,u2,u6,v0,h.b0,h.so,h.cz,u7,v8,av,cm,hg,m,n,j,u9]
    ·rcases h.bucket hg with l|⟨l,o⟩|⟨l,o⟩|⟨l,o⟩
     ·exact g0 Yj 2 y l
     ·rcases fee73 with ⟨x,v2,u4⟩
      ·linarith only[ζ,s,v5,u2,u6,v0,h.b0,h.so,h.cz,u7,v8,av,m,n,j,y,o,u4]
     ·rcases fee73 with ⟨x,v2,u4⟩
      ·linarith only[ζ,s,v5,u2,u6,v0,h.b0,h.so,h.cz,u7,v8,av,m,n,j,l,o,u4]
     ·rcases fee73 with ⟨x,v2,u4⟩
      ·linarith only[ζ,s,v5,u2,u6,v0,h.b0,h.so,h.cz,u7,v8,av,m,n,j,l,o,u4]
  ·have fee73:=uib.middle mix m (by decide) hp
   rcases id hp with j|⟨j,v3⟩|j;exact p0 Y18 1 m j;rcases fee73 with ⟨y,t,v9⟩|⟨y,t⟩;linarith only[ζ,v5,u2,h.b0,h.cz,u7,ut,uv,cm,hg,ie,ef,gr,m,v4,v3,v9];exact p0 Y18 2 j y;rcases fee73 with ⟨y,t,v9⟩|⟨y,t⟩;exact p0 Y18 3 j y;linarith only[ζ,s,u2,d,h.bi,h.cz,u8,ut,uv,av,cm,ie,gr,her,hw,v4,j,t]
  ·have fee73:=uib.high mix m (by decide) (by decide)
   rcases fee73 with ⟨j,v3⟩
   ·linarith only[ζ,s,u2,d,h.bi,h.cz,u8,ut,uv,av,cm,ie,gr,her,hw,m,v4,v3]
  ·have fee73:=uib.high mix m (by decide) (by decide)
   rcases fee73 with ⟨j,v3⟩
   ·linarith only[ζ,s,u2,d,h.bi,h.cz,u8,ut,uv,av,cm,ie,gr,her,hw,m,n,v3]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hi
  have s:=h.pay.pos
  have x:=h.q.he.1
  have u0:=h.pay.pole.1
  have u1:=h.q.hc
  have u4:=h.q.ha
  have u7:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[ubq,psiSpec,Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u3⟩:=mixCell
     linarith only[ζ,u1,x,n,u7,u4,h.b0,h.so,h.cz,s,u0,av,hg,hs,hL,wax1,j,l,u3]
    ·rcases uca nuq with m|⟨m,d⟩
     ·have l:=j
      obtain ⟨o,u2⟩:=mixCell
      linarith only[ζ,u1,x,n,h.b0,h.so,h.cz,s,ut,uv,hg,ie,hs,hL,wax1,j,o,u2]
     ·have l:=j
      obtain ⟨o,u2⟩:=mixCell
      linarith only[hg,d,o]
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u3,u5,u8⟩:=mixCell
     linarith only[ζ,u1,x,n,u7,u4,h.b0,h.so,h.cz,s,u0,av,hg,hs,wax1,wax3,j,l,u8]
    ·rcases uca nuq with m|⟨m,d⟩
     ·have l:=j
      obtain ⟨o,u2,u9,u6⟩:=mixCell
      linarith only[ζ,u1,x,n,h.b0,h.so,h.cz,s,ut,uv,hg,ie,hs,wax1,wax3,j,o,u6]
     ·have l:=j
      obtain ⟨o,u2,u9,u6⟩:=mixCell
      linarith only[hg,d,o]
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u3,u5,u8⟩:=mixCell
     linarith only[ζ,u1,x,n,u7,u4,h.b0,h.so,h.cz,s,u0,av,hg,hs,wax1,wax3,j,l,u8]
    ·rcases uca nuq with m|⟨m,d⟩
     ·have l:=j
      obtain ⟨o,u2,u9,u6⟩:=mixCell
      linarith only[ζ,u1,x,n,h.b0,h.so,h.cz,s,ut,uv,ie,hs,g0x0,wax1,wax3,j,m,u6]
     ·have l:=j
      obtain ⟨o,u2,u9,u6⟩:=mixCell
      linarith only[hg,d,o]
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u3,u5⟩:=mixCell
     linarith only[ζ,u1,x,n,h.q.hs,h.bi,h.cz,s,u0,av,uk,ur,hs,rv,lmu,g0x0,wax2,j,u5]
    ·have m:=j
     obtain ⟨l,u3,u5⟩:=mixCell
     linarith only[ζ,u1,x,n,h.bi,h.cz,s,u0,ut,uk,ur,hs,rv,g0x0,wax0,wax2,u5]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear ζ;omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain j|j:=nu2;rcases nu with m|m;linarith only[ζ,x,n,u7,u4,h.b0,h.so,h.cz,s,u0,av,cm,hs,hL,lmu2,g0x0,y2,y,j,m];linarith only[ζ,x,n,u4,h.b0,h.so,h.cz,s,u0,av,ue,cm,ie,hk,lmu2,g0x0,y2,y,j,m];rcases uca nuq2 with m|⟨m,d⟩;rcases nu with l|l;linarith only[ζ,x,n,u7,u4,h.b0,h.so,h.cz,s,u0,av,cm,hk,lmu,g0x0,y2,y,j,m,l];linarith only[ζ,n,h.b0,h.so,h.cz,s,um,ut,uv,cm,ie,hs,lmu2,g0x0,y2,y,j,m,l];rcases nu with l|l;linarith only[ζ,x,n,u4,h.b0,h.so,h.cz,s,u0,av,ue,cm,ie,hs,lmu,g0x0,y2,y,d,l];linarith only[ζ,n,h.bi,h.cz,s,ut,uk,ur,cm,ie,hs,rv,g0x0,y2,y,j,m,d,l]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have s:=h.q.hc
  have t:=h.q.hv.1
  have u3:=h.q.hi
  have u4:=h.q.hL
  have u6:=h.q.he.1
  have v2:=h.q.hv.2
  have v3:=h.pay.floor
  have v6:=h.q.ha
  have v8:=h.pay.pos
  have v9:=h.q.he.2
  have y1:=high.w2
  have y4:=high.w5
  have y6:=h.pay.pole.1
  have y8:=h.q.hp
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun ζ=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have both73:=unV (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[ubq,psiSpec,Mode53.spec,ubL,ubM] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact r0 Y2p 3 t v2 v6 h.b0 h.so hg hw j wax0
   ·exact r0 Y2p 4 t v2 v6 h.b0 h.so hg hw j wax0
   ·rcases fee73 with ⟨n,u1,u8⟩
    ·linarith only[ζ,s,t,h.b0,h.so,h.cz,v8,ut,av,hg,ie,la,hw,j,wax0,wax1,wax2,u8]
   ·rcases fee73 with ⟨n,u1⟩
    ·obtain d|d:=step53 r 230;obtain x|x:=ubS y8 (by decide) 114;linarith only[v9,t,v2,v6,h.b0,h.so,hg,j,wax0,x];linarith only[t,v6,h.b0,h.so,hg,ie,j,wax0,d,x];rcases h.vCases with x|⟨x,v4,v1,w6,k1,k2⟩;rcases h.uCases with l|⟨l,y9,w3,k3,l8⟩;obtain u0|u0:=ubS y8 (by decide) 115;linarith only[ζ,s,u4,u3,h.b0,h.cz,v8,y6,la,j,g0x0,wax0,wax1,u1,d,x,l,u0];linarith only[ζ,s,u4,u6,u3,h.b0,h.so,h.cz,v8,y6,g0x0,wax0,wax1,u1,x,l,u0];linarith only[ζ,s,u4,u6,u3,h.b0,h.so,h.cz,v8,um,hg,j,wax0,wax1,u1,x,y9,w3];obtain l|l:=ubS y8 (by decide) 115;linarith only[v9,hg,j,wax0,v4,w6,l];linarith only[ζ,s,u4,u3,h.bi,h.cz,y6,v3,ie,j,g0x0,wax0,wax1,u1,x,v4,k2,l]
   ·rcases fee73 with ⟨n,u1,u8,u7⟩
    ·linarith only[ζ,s,u6,u3,t,h.b0,h.so,h.cz,v8,ut,av,hg,la,j,wax0,wax1,wax3,u7]
   ·rcases fee73 with ⟨n,u1,u8⟩
    ·obtain d|d:=ubS y8 (by decide) 89;obtain x|x:=step53 k 165;exact r0 Y2p 5 t v2 v6 h.b0 h.so hg j wax0 x;obtain l|l:=step53 i 0;linarith only[v9,t,v6,h.b0,hg,la,j,wax0,d,l];linarith only[ζ,s,u4,v2,v6,h.bi,h.cz,v8,ut,av,hg,ie,j,wax0,wax2,u8,x,l];rcases h.uCases with x|⟨x,v4,v1,w6,k1⟩;rcases h.ueM high with ⟨l,y9⟩|l|⟨l,y9,w3,k3⟩|⟨l,y9,w3,k3⟩;obtain u0|u0:=h.byT74 0;linarith only[x,l,u0];linarith only[ζ,s,u4,u6,u3,h.b0,h.so,h.cz,v8,ie,g0x0,wax0,wax2,u8,d,x,u0];linarith only[ζ,s,u4,u6,u3,h.bi,h.cz,v8,y6,ie,j,g0x0,wax0,wax2,u8,d,x,l];linarith only[ζ,s,u4,u6,u3,h.b0,h.so,h.cz,v8,y6,hg,ie,j,wax0,wax2,u8,x,y9];linarith only[ζ,s,u4,v9,t,v2,h.b0,h.so,h.cz,y6,v3,hg,j,wax0,wax2,u8,x,w3];linarith only[ζ,s,u4,u6,u3,h.b0,h.so,h.cz,v8,um,uv,hg,j,wax0,wax2,u8,v4,v1]
   ·rcases h.ubv high with ⟨n,u1⟩|⟨n,u1,u8,u7⟩|⟨n,u1,u8,u7⟩|⟨n,u1,u8,u7,w0⟩|⟨n,u1,u8,u7,w0⟩
    ·rcases h.cash67 with d|⟨d,m⟩
     ·exact g0 Yj 0 n d
     ·rcases fee73 with ⟨x,v4,v1,_⟩
      ·obtain l|l:=ubS y8 (by decide) 85
       ·obtain u0|u0:=h.byT74 87;obtain o|o:=step53 r 170;linarith only[t,v2,v6,hg,ie,lm,o];rcases h.vCases with u2|⟨u2,k4,k5,k6,w1,k7⟩;rcases h.uCases with u5|⟨u5,l1,w7,l2,l3⟩;obtain v0|v0:=h.byT74 86;obtain v5|v5:=step53 p 322;obtain u9|u9:=step53 k 213;linarith only[ζ,s,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,v1,l,o,u2,u5,v0,u9];linarith only[v9,u3,un,j,g0x0,wax0,m,l,v0,v5,u9];obtain u9|u9:=step53 k 213;linarith only[ζ,s,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,v1,l,o,u2,u5,v5,u9];linarith only[ζ,s,u3,v6,h.bi,h.cz,g0x0,wax1,wax2,m,x,v1,l,o,u2,u5,v0,u9];obtain v5|v5:=step53 a 0;linarith only[ζ,s,u3,h.bi,h.cz,j,g0x0,wax1,wax2,m,x,v1,l,u0,o,u2,u5,v5];obtain u9|u9:=step53 b 0;linarith only[ζ,s,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,v1,l,u0,o,u2,u5,v5,u9];linarith only[ζ,s,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,m,v1,l,u0,o,u2,u5,u9];linarith only[v9,t,v2,hg,lm,l,w7];exact g0 Yj 0 n w1;obtain o|o:=step53 r 170;linarith only[t,v2,v6,hg,ie,lm,o];rcases h.vCases with u2|⟨u2,k4,k5,k6,w1,k7⟩;rcases h.uCases with u5|⟨u5,l1,w7,l2,l3⟩;obtain v0|v0:=step53 p 286;obtain v5|v5:=step53 b 0;obtain u9|u9:=step53 i 0;exact r0 Y2p 6 v3 j y4 g0x0 wax0 l o v0 u9;obtain v7|v7:=step53 T 355;obtain y3|y3:=step53 p 271;linarith only[t,un,ie,lm,j,g0x0,wax0,m,l,o,v7,y3];obtain w8|w8:=step53 k 212;exact r0 Y2p 7 t v2 ie lm j g0x0 wax0 w8;linarith only[v9,un,j,g0x0,wax0,m,l,v0,u9,v7,w8];obtain y3|y3:=step53 k 212;exact r0 Y2p 7 t v2 ie lm j g0x0 wax0 y3;linarith only[ζ,s,h.cz,v3,ie,j,g0x0,wax0,wax1,wax2,m,v1,o,u2,u5,v5,u9,y3];obtain u9|u9:=step53 T 355;obtain v7|v7:=step53 p 271;linarith only[t,un,ie,lm,j,g0x0,wax0,m,l,o,u9,v7];obtain y3|y3:=step53 k 212;exact r0 Y2p 7 t v2 ie lm j g0x0 wax0 y3;linarith only[v9,h.bi,un,j,g0x0,wax0,m,l,v0,v5,u9,y3];obtain v7|v7:=step53 k 212;exact r0 Y2p 7 t v2 ie lm j g0x0 wax0 v7;linarith only[ζ,s,h.bi,h.cz,v3,j,g0x0,wax0,wax1,wax2,m,v1,l,o,u2,u5,v5,v7];obtain v5|v5:=step53 b 0;obtain u9|u9:=step53 i 0;obtain v7|v7:=step53 k 213;linarith only[lm,j,g0x0,wax0,l,o,u9,v7];linarith only[ζ,s,u3,v6,h.cz,v3,g0x0,wax1,wax2,x,v1,l,u0,o,u2,u5,v5,v7];linarith only[ζ,s,h.cz,ie,lm,j,g0x0,wax0,wax1,wax2,v1,u0,o,u2,u5,v0,v5,u9];linarith only[ζ,s,h.bi,h.cz,lm,j,g0x0,wax0,wax1,wax2,v1,l,u0,o,u2,u5,v0,v5];linarith only[v9,t,v2,hg,lm,l,w7];linarith only[un,u0,w1]
       ·rcases h.vCases with u0|⟨u0,w9,k8,k9,w4,l0⟩;rcases h.uCases with o|⟨o,l4,k0,l5,l6⟩;obtain u2|u2:=step53 p 304;obtain u5|u5:=step53 T 340;obtain v0|v0:=step53 k 213;linarith only[t,un,ie,lm,j,y4,g0x0,wax0,m,u2,u5,v0];linarith only[ζ,s,h.bi,h.cz,v3,ie,j,g0x0,wax0,wax1,wax2,m,v1,u0,o,u2,u5,v0];obtain v0|v0:=step53 k 213;linarith only[ζ,s,t,h.bi,h.cz,v3,ie,j,y4,g0x0,wax0,wax1,wax2,m,v1,l,o,v0];linarith only[ζ,s,h.bi,h.cz,v3,ie,j,g0x0,wax0,wax1,wax2,m,v1,l,u0,o,u2,v0];obtain u5|u5:=step53 k 213;linarith only[ζ,s,t,h.bi,h.cz,ie,j,y4,g0x0,wax0,wax1,wax2,m,v1,l,o,u2,u5];linarith only[ζ,s,u6,u3,h.bi,h.cz,v3,j,g0x0,wax0,wax1,wax2,m,v1,l,u0,o,u5];obtain u2|u2:=step53 k 213;obtain u5|u5:=ubS (ubj a) (by decide) 1;linarith only[t,ay,ie,lm,j,g0x0,wax0,l,u2,u5];obtain v0|v0:=step53 r 172;linarith only[t,ya,hg,ie,lm,l,u5,v0];linarith only[ζ,s,h.bi,h.cz,v3,um,ie,j,y4,g0x0,wax0,wax1,wax2,m,v1,u0,u2,v0];obtain u5|u5:=step53 r 172;exact FQ.f5 Y2o 0 hg j wax0 k0 u2 u5;linarith only[ζ,s,u6,u3,h.bi,h.cz,v3,um,j,g0x0,wax0,wax1,wax2,m,v1,u0,u2,u5];exact g0 Yj 0 n w4
    ·rcases fee73 with ⟨d,m,y0,_⟩
     ·obtain x|x:=ubS y8 (by decide) 85;obtain l|l:=step53 r 170;linarith only[t,v2,v6,hg,lm,j,u1,l];rcases h.vCases with u0|⟨u0,w9,k8,k9,w4,l0⟩;obtain o|o:=step53 p 798;linarith only[v9,t,v2,j,g0x0,wax0,u1,u7,x,o];obtain u2|u2:=step53 k 213;linarith only[ζ,s,h.bi,h.cz,ut,j,g0x0,wax0,wax1,wax2,n,u8,y0,x,l,u0,o,u2];linarith only[ζ,s,u3,v6,h.bi,h.cz,ut,g0x0,wax1,wax2,n,u7,d,y0,x,l,u0,u2];linarith only[v9,v2,hg,j,y1,x,u0,w9];linarith only[ζ,s,u3,h.bi,h.cz,ut,ie,j,g0x0,wax0,wax1,wax2,n,u1,u8,u7,y0,x]
    ·rcases fee73 with ⟨d,m,y0,_⟩
     ·rcases h.vCases with x|⟨x,v4,v1,w6,k1,k2⟩;obtain l|l:=step53 b 0;obtain u0|u0:=step53 k 213;exact r0 Y2p 8 v9 lm j g0x0 wax0 u1 x u0;linarith only[ζ,s,v9,u3,v6,h.cz,ut,j,g0x0,wax0,wax1,wax2,n,u7,y0,x,l,u0];exact FQ.f4 Y1i 0 v9 h.bi u1 x l;linarith only[v9,u3,y1,u8,x,v4]
    ·rcases fee73 with ⟨d,m,y0,_⟩
     ·linarith only[ζ,s,u6,t,h.bi,h.cz,ut,ie,lm,j,g0x0,wax0,wax1,wax2,n,u1,u7,y0]
    ·rcases fee73 with ⟨d,m,y0,_⟩
     ·linarith only[ζ,s,u6,t,h.bi,h.cz,ut,ie,lm,j,g0x0,wax0,wax1,wax2,n,u1,u7,y0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨n,u1⟩|⟨n,u1,u8,u7⟩|⟨n,u1,u8,u7⟩|⟨n,u1,u8,u7,w0⟩|⟨n,u1,u8,u7,w0⟩
     ·rcases h.cash67 with d|⟨d,m⟩
      ·exact g0 Yj 0 n d
      ·rcases fee73 with ⟨x,v4⟩
       ·obtain l|l:=ubS y8 (by decide) 85;obtain u0|u0:=h.byT74 215;obtain o|o:=step53 r 170;linarith only[t,v2,v6,hg,ie,lm,o];linarith only[ζ,s,u4,h.bi,h.cz,v3,av,lm,j,y1,g0x0,wax0,y7,m,v4,l,u0,o];obtain o|o:=step53 r 170;linarith only[t,v2,v6,hg,ie,lm,o];rcases h.vCases with u2|⟨u2,k4,k5,k6,w1,k7⟩;linarith only[ζ,s,u4,v2,h.bi,h.cz,v3,av,lm,j,g0x0,wax0,y7,m,v4,l,o,u2];linarith only[un,u0,w1];rcases h.vCases with u0|⟨u0,w9,k8,k9,w4,l0⟩;rcases h.uCases with o|⟨o,l4,k0,l5,l6⟩;linarith only[ζ,s,u4,u6,u3,h.bi,h.cz,v3,lm,j,g0x0,wax0,y7,m,v4,l,u0,o];obtain u2|u2:=step53 k 277;linarith only[ζ,s,u4,t,h.bi,h.cz,v3,um,ie,j,y4,g0x0,wax0,y7,m,v4,l,u2];linarith only[ζ,s,u4,u6,u3,h.bi,h.cz,v3,um,j,g0x0,eq7,y7,m,v4,u0,k0,u2];exact g0 Yj 0 n w4
     ·rcases fee73 with ⟨d,m⟩
      ·linarith only[ζ,s,u4,u6,u3,t,h.bi,h.cz,ut,j,y1,g0x0,wax0,y7,n,u1,u7,m]
     ·rcases fee73 with ⟨d,m⟩
      ·linarith only[ζ,s,u4,u3,h.bi,h.cz,ut,ie,lm,j,y1,y4,g0x0,wax0,y7,n,u7,m]
     ·rcases fee73 with ⟨d,m⟩
      ·linarith only[ζ,s,u4,u6,t,h.bi,h.cz,ut,ie,lm,j,g0x0,wax0,y7,n,u1,u7,m]
     ·rcases fee73 with ⟨d,m⟩
      ·linarith only[ζ,s,u4,u6,t,h.bi,h.cz,ut,ie,lm,j,g0x0,wax0,y7,n,u1,u7,m]
    ·rcases h.ubv high with ⟨n,u1⟩|⟨n,u1,u8,u7⟩|⟨n,u1,u8,u7⟩|⟨n,u1,u8,u7,w0⟩|⟨n,u1,u8,u7,w0⟩
     ·rcases h.cash67 with d|⟨d,m⟩
      ·exact g0 Yj 0 n d
      ·rcases fee73 with ⟨x,v4⟩
       ·linarith only[ζ,s,u4,u6,u3,h.bi,h.cz,v3,av,ie,lm,j,y1,g0x0,wax1,ge8,m,v4]
     ·rcases fee73 with ⟨d,m⟩
      ·linarith only[ζ,s,u4,u6,u3,t,h.bi,h.cz,ut,j,y1,g0x0,wax1,ge8,n,u1,u7,m]
     ·rcases fee73 with ⟨d,m⟩
      ·linarith only[ζ,s,u4,u3,h.bi,h.cz,ut,ie,lm,j,y1,y4,g0x0,wax1,ge8,n,u7,m]
     ·rcases fee73 with ⟨d,m⟩
      ·linarith only[ζ,s,u4,u6,t,h.bi,h.cz,ut,ie,lm,j,g0x0,wax1,ge8,n,u1,u7,m]
     ·rcases fee73 with ⟨d,m⟩
      ·linarith only[ζ,s,u4,u6,t,h.bi,h.cz,ut,ie,lm,j,g0x0,wax1,ge8,n,u1,u7,m]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 g0x0 with n|⟨n,u1⟩|n;linarith only[ζ,u4,u6,u3,t,h.b0,h.so,h.cz,v8,ut,av,la,j,g0x0,g0x1,y,y2,n];linarith only[ζ,u6,u3,t,h.b0,h.so,h.cz,v8,ut,av,la,j,g0x0,g0x1,y,y2,n,u1];rcases h.ubv high with ⟨d,m⟩|⟨d,m,y0,y5⟩|⟨d,m,y0,y5⟩|⟨d,m,y0,y5,l7⟩|⟨d,m,y0,y5,l7⟩;rcases h.cash67 with x|⟨x,v4⟩;exact g0 Yj 0 d x;linarith only[ζ,u4,u6,u3,h.bi,h.cz,v3,av,ie,lm,j,y1,g0x0,g0x1,y,y2,n,v4];linarith only[ζ,u4,u6,u3,t,h.bi,h.cz,ut,j,y1,g0x0,g0x1,y,y2,n,d,m,y5];linarith only[ζ,u4,u3,h.bi,h.cz,ut,ie,lm,j,y1,y4,g0x0,g0x1,y,y2,n,d,y5];linarith only[ζ,u4,u6,t,h.bi,h.cz,ut,ie,lm,j,g0x0,g0x1,y,y2,n,d,m,y5];linarith only[ζ,u4,u6,t,h.bi,h.cz,ut,ie,lm,j,g0x0,g0x1,y,y2,n,d,m,y5]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 g0x0 with n|⟨n,u1,u8⟩|n;linarith only[ζ,u4,u6,u3,t,h.b0,h.so,h.cz,v8,ut,av,la,j,g0x0,g0x1,y,y2,n];linarith only[ζ,u6,u3,h.so,h.cz,v8,y6,un,av,lm,j,y1,g0x0,g0x1,y,y2,n,u1];linarith only[ζ,u4,u6,v6,h.bi,h.cz,y6,v3,av,ie,lm,j,y1,g0x0,g0x1,y,y2,n]
  ·have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear ζ;omega)
   simp only[ubq,psiSpec] at y2
   linarith only[ζ,u4,u6,u3,t,h.b0,h.so,h.cz,v8,ut,av,la,j,y1,g0x0,g0x1,y,y2]
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofG25663x100



section ProofsLocalPay72PriceProofG25663x162
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
@[reducible] private noncomputable def C1c:List FQ.C:=[⟨[X1,X4ty,X4tz],[2,1,1]⟩,⟨[Xtk,X71,X1pk],[4,1,1]⟩,⟨[Xtk,X71,X1pl],[4,1,1]⟩,⟨[Xtk,X71,X1pm],[4,1,1]⟩,⟨[X1,X2ct,X2m],[2,1,1]⟩,⟨[X1,X4u0,X2m],[2,1,1]⟩]
private theorem K1c:FQ.allOk 2 C1c=true:=by decide +kernel
@[reducible] private noncomputable def C1d:List FQ.C:=[⟨[Xw,X7,X22,X1f3,X26s,X4u1,X2la],[4,4,4,4,4,4,1]⟩,⟨[Xw,X7,X22,X1f3,X26s,X4u2,X2la],[4,4,4,4,4,4,1]⟩,⟨[Xw,X7,X22,X1f3,X26s,X4u3,X2la],[4,4,4,4,4,4,1]⟩,⟨[X1,X1y,X5,Xtc,Xtt,Xwa,X1t5],[3,2,3,4,1,1,6]⟩,⟨[Xw,X7,X22,Xtc,Xrg,X1dg,Xl9],[5,3,3,4,1,6,3]⟩,⟨[Xw,X7,X7y,X7z,X7f,X60],[2,1,1,1,-3,1]⟩]
private theorem K11:FQ.allOk 6 C1d=true:=by decide +kernel
@[reducible] private noncomputable def C1e:List FQ.C:=[⟨[X1,X1y,X5,X19d,X16x,Xy5,X4u4,X4u5],[39,38,1,8,1,1,1,4]⟩,⟨[Xva,Xvb,X217,X2bx,X3gd,X3ge,X16t,X8n],[4,12,8,-3,4,4,12,12]⟩,⟨[Xva,Xvb,X217,X2bx,X3gd,X3ge,X8n,X16t],[4,12,8,-3,4,4,12,12]⟩,⟨[X1,Xgc,Xtc,Xz3,X11c,X21s,X11d,X21t],[3,3,4,3,1,2,3,8]⟩,⟨[X1,X1y,X5,Xtc,Xwm,Xwn,Xwo,X20v],[3,3,5,6,1,-1,1,9]⟩,⟨[Xw,Xqn,Xtc,Xvg,Xvh,X1ee,X1j,X60],[3,1,2,-1,1,3,-5,-1]⟩]
private theorem K1d:FQ.allOk 7 C1e=true:=by decide +kernel
@[reducible] private noncomputable def C1f:List FQ.C:=[⟨[Xw,X7,X22,X1f3,X28b,X28c,X82,X3gf,X4u6,X4u7],[40,195,195,28,12,1,24,40,20,3]⟩,⟨[Xw,X7,X22,X1f3,X28b,X28c,X82,X3gf,X4u8,X4u9],[40,195,195,28,12,1,24,40,20,3]⟩,⟨[X1,Xi3,Xqv,Xwz,Xx0,X1ea,X2d0,X2d1,X1lo,Xw0],[3,1,3,1,4,4,-1,2,4,1]⟩,⟨[Xw,X7,X22,Xe6,X12n,X2d2,Xj7,Xka,X1ee,X2se],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem K1q:FQ.allOk 9 C1f=true:=by decide +kernel
@[reducible] private noncomputable def C1g:List FQ.C:=[⟨[Xw,X7,X5,Xe6,X12n,X2d2,X1h0,X1ee,X4ua,X2d8,X39r],[20,192,8,20,40,15,4,40,16,4,220]⟩,⟨[Xw,X7,X1bm,X2d3,X2sf,X1bn,X2sg,X2c4,X16y,X2sh,X2si],[20,40,20,40,15,4,40,4,192,16,220]⟩]
private theorem K1u:FQ.allOk 10 C1g=true:=by decide +kernel
@[reducible] private noncomputable def C1h:List FQ.C:=[⟨[X1,X7,Xhz,Xox,Xo5,X1kg,X1ur,Xoy,X2d4,Xh4,X2d5,X2sj],[21,30,21,55,180,140,-30,3,49,19,12,3]⟩,⟨[Xw,Xe7,X1f,X12o,X1kg,X2n2,X2db,X4ub,X4uc,Xak,X2d5,X4ud],[20,192,40,20,40,15,4,40,4,192,16,220]⟩,⟨[X1,X7,Xhz,Xox,Xo5,Xy2,X1kg,X1ur,Xoy,X2d6,X2d7,X1lo],[292,80,292,92,316,80,584,-139,8,8,32,236]⟩]
private theorem K1r:FQ.allOk 11 C1h=true:=by decide +kernel
@[reducible] private noncomputable def C1p:List FQ.C:=[⟨[Xau,X3a,Xc,Xd,X4a,X6,X4,X1g,X2,Xq,X7s,X43,X16v,X2g,X16w,Xb,X1mz,X1n0],[4,qL8,17968533236,117818940188,63144135036,qL9,400,qI7,27194886726,qI7,qH9,267347746764,qM0,94453912508,qK5,23939237326,42245186868,578692731]⟩,⟨[Xau,X3a,X1,X4a,X6,X4,X1g,X2,Xr,Xq,X7s,X43,Xh,X16v,X16w,Xb,X1wn,X1n0],[4,qL8,53120351592,63144135036,qL9,400,qI7,6528106268,41333560916,qI7,qH9,78439921748,76485379272,qM0,qK5,3272456868,52208725640,578692731]⟩,⟨[Xau,X3a,Xd,X12,X4a,X6,X4,Xa,X1g,X1w,X7s,X43,Xh,X16v,X2g,X16w,Xi,Xb4],[36,36309369420,407273982694,24837664887,98678025280,39567448836,3600,1303064221,16698541387,532118004992,1080000000000,1604050480620,223698117267,16501387536,449045592444,13381825788,449027792039,qH8]⟩,⟨[Xau,X3a,X9,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,X7s,X43,Xb3,X16v,X6j,X16w],[10,qY3,kF0,kF1,kM2,kM3,kF2,qY4,1000,qG1,kI7,kM4,kH3,415870116326,3712432703,kC3,kA3,kC4]⟩,⟨[Xau,X3a,X9,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,X7s,X43,X2r,Xn5,X6j,X7t],[10,qY3,kF0,kF1,kM2,kM3,kF2,qY4,1000,qG1,kI7,kM4,kH3,415870116326,qT9,kC3,kA3,kC4]⟩,⟨[Xau,X3a,X9,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,X2r,Xn5,X6j,Xh3,X1s,X7t],[10,qY3,kF0,kF1,kM2,kM3,kF2,qY4,1000,qG1,kI7,kM4,qT9,kC3,kA3,415870116326,-300000000000,kC4]⟩,⟨[Xau,X3a,X9,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,X2r,Xn5,X6j,Xj3,X2n,X7t],[10,qY3,kF0,kF1,kM2,kM3,kF2,qY4,1000,qG1,kI7,kM4,qT9,kC3,kA3,-315870116326,100000000000,kC4]⟩,⟨[Xau,X3a,X9,X1,X5,X12,X7,Xe,X4,Xa,X8,Xq,X2r,Xn5,X6j,Xrh,Xoj,X7t],[10,qY3,kF0,kF1,kM2,kM3,kF2,qY4,1000,qG1,kI7,kM4,qT9,kC3,kA3,115870116326,kH3,kC4]⟩,⟨[Xau,X3a,X1,X6,X4,X1g,X2,Xr,Xq,X7s,X43,Xh,X46,Xpt,X4r,X21f,Xgd,X7t],[2,qB5,54859786446,qD0,200,qF4,qH8,23939237326,qF4,qA9,42492417742,34970232768,3272456868,22831905952,31572067518,qC6,7438928479,qC3]⟩,⟨[Xau,X3a,X1,X6,X4,X1g,X2,Xr,Xq,X7s,X43,Xh,X46,Xpt,X4r,X1lk,X5q,X7t],[2,qB5,54859786446,qD0,200,qF4,qH8,23939237326,qF4,qA9,42492417742,34970232768,3272456868,22831905952,31572067518,4688697223,qC6,qC3]⟩,⟨[Xau,X3a,X1,X6,X4,X1g,X2,Xr,Xq,X7s,X43,Xh,X46,Xpt,X4r,Xg9,Xn5,X7t],[2,qB5,54859786446,qD0,200,qF4,qH8,23939237326,qF4,qA9,42492417742,34970232768,3272456868,22831905952,31572067518,4688697223,qC6,qC3]⟩,⟨[Xau,X0,X9,X1,X7,Xe,X4,Xa,X2,Xr,X43,Xh,X1d,Xj,X21g,X3m,X1dk,X9r],[2,qA9,2906325482,8921297822,kI8,qW3,200,qF4,qH8,qL4,52476731526,8141477428,1146628060,qB5,qC6,qP4,qP4,qC3]⟩,⟨[Xau,X0,X9,X1,X7,Xe,X4,Xa,X2,Xr,X43,Xh,X1d,Xla,X21h,X3m,X1dl,Xsn],[2,qA9,2906325482,8921297822,kI8,qW3,200,qF4,qH8,qL4,52476731526,8141477428,1146628060,qB5,qC6,qP4,qP4,qC3]⟩,⟨[Xau,X0,X9,X1,X7,Xe,X4,Xa,X2,Xr,Xh,X1d,X31,Xla,X15a,X3m,X18r,Xsn],[2,qA9,2906325482,8921297822,kI8,qW3,200,qF4,qH8,qL4,8141477428,1146628060,20780039126,qB5,qC6,qP4,qP4,qC3]⟩,⟨[Xau,X0,X5,X7,Xe,X4,Xa,X2,Xq,X43,Xh,X39,X7k,Xn,Xca,Xj,X2rx,X7t],[6,qF2,200081166138,112306987730,14982016016,600,qN6,kP3,qL4,96001047230,85103181990,51959773260,66197443586,-79170582304,25947946405,qH4,qG9,qH5]⟩,⟨[Xau,X0,X3a,X9,X1,X6,X4,Xa,X8,Xk,Xq,X43,Xh,Xn,Xsm,X78,X9r,X2sm],[2,qA9,qB5,48000,64743549674,qD0,200,qF4,qH8,116390258826,48952239090,77124439054,11047754910,-48952239090,-2507649411,qC6,qC3,qY4]⟩]
private theorem Ky:FQ.allOk 17 C1p=true:=by decide +kernel
@[reducible] private noncomputable def C1q:List FQ.C:=[⟨[Xau,X0,X3a,X5,X12,X7,Xe,X4,Xa,X8,Xh,Xn,X31,Xsm,X78,X9r,X2sk,Xo],[6,qF2,qH4,120910583834,12973138718,60347214470,66941789276,600,qN6,kP3,33143408730,-12973138718,36393839942,25947946405,qG9,qH5,132394887172,kE9]⟩,⟨[Xau,X0,X3a,X9,X1,X7,Xe,X4,Xa,X17,Xr,X43,Xn,Xsm,X78,X9r,X2d,X7m],[10,kH3,qY3,kF0,kF1,kF2,qY4,1000,qG1,122084401164,30247891056,115870116326,-109885155978,qT9,kC3,kC4,kI7,kA3]⟩,⟨[Xau,X0,X9,X1,X5,X7,Xe,X4,Xa,X2,Xq,X43,X39,Xn,X1av,Xj,X6l,Xqc],[30,900000000000,359318466364,37866195152,45310372052,362942607892,8712636494,3000,qT7,24417370500,qV3,347610348978,193601422714,-329655467934,63542288439,30257807850,13751156280,11151521490]⟩,⟨[Xau,X0,X3a,X5,X12,X7,X4,Xa,X2,Xq,X43,X39,Xn,Xu4,Xmi,Xsn,X1yw,X1o8],[24,qV2,qY1,59571144568,4691314268,308985618972,2400,13086286872,19533896400,108843236176,313072549572,167681959098,-281216509542,53749186617,qY2,kC2,300255594018,271102035360]⟩,⟨[Xau,X0,X3a,X9,X1,X7,Xe,X4,Xa,X2,Xq,Xh,Xn,X31,Xu4,Xmi,Xsn,X1t7],[9,270000000000,9077342355,82668366982,191368169644,31442213282,41334075491,900,4907357577,7325211150,kF3,63847457470,-40816213566,11877748935,9382615396,4125346884,3345456447,96800711357]⟩,⟨[Xau,X0,X6,X4,X15,Xn,X31,X50,Xj,X5q,X28,Xdt,Xnn,Xh4,Xi,Xo,X1ll,Xqw],[6,qF2,qI6,600,106040942252,334480685346,307137719062,-60920925495,qH4,qG9,qN6,qH5,155542209572,214225867724,179999982000,75089283696,kP7,82729040328]⟩,⟨[Xau,X0,X6,X4,X15,Xn,X31,X50,Xj,X5q,X28,Xdt,Xnn,Xh4,Xi,Xo,X2d9,Xqw],[24,qV2,kE8,2400,292918764656,903173664468,884032739824,-176010496611,qY1,qY2,kP3,kC2,449909770076,766672530404,719999928000,316762760328,kP7,388335850716]⟩,⟨[Xau,X0,X1,X12,X6,X4,X31,Xj,X5q,X28,X50,Xdt,Xnn,Xh4,Xi,Xo,X1ll,Xi0],[4,qH9,212081884504,qY5,qL9,400,41560078252,qL8,qM0,qI7,15132830561,qK5,33000844880,50312805528,qK7,50059522464,kP8,167834430012]⟩,⟨[Xau,X0,X4,Xh,X15,Xn,X31,X50,Xj,X5q,X28,Xdt,X1fx,Xh4,Xi,Xo,X2m,X5l],[6,qF2,600,127965862796,78464595476,251751645018,251985025510,-40238665413,qH4,qG9,qN6,qH5,kP7,58683658152,52034119204,75089283696,qI6,217289477930]⟩,⟨[Xau,X0,X6,X4,X15,Xn,X31,X50,Xj,X5q,X28,Xdt,Xnn,X1fx,Xh4,Xi,Xo,Xak],[6,qF2,89323615134,600,78464595476,251751645018,251985025510,-40238665413,qH4,qG9,qN6,qH5,127965862796,kP7,186649520948,179999982000,75089283696,82729040328]⟩,⟨[Xau,X0,X1,X12,X6,X4,X31,Xj,X5q,X28,X50,Xdt,Xnn,X1fx,Xh4,Xi,Xo,Xi0],[4,qH9,212081884504,qY5,qL9,400,41560078252,qL8,qM0,qI7,15132830561,qK5,33000844880,kP8,50312805528,qK7,50059522464,167834430012]⟩,⟨[Xau,X0,X4,X1g,Xh,Xn,X31,X50,Xj,X5q,X28,Xdt,Xh4,Xi,Xo,X2m,X5l,Xvu],[2,qA9,200,qV0,13766151516,2718348606,26216736338,4152557205,qB5,qC6,kO3,qC3,25029761232,46233842484,qY6,qD0,68003434621,48387615312]⟩,⟨[Xau,X0,X6,X4,X1g,Xn,X31,X50,Xj,X5q,X28,Xdt,Xnn,Xh4,Xi,Xo,Xak,Xvu],[2,qA9,54237283105,200,qV0,2718348606,26216736338,4152557205,qB5,qC6,kO3,qC3,13766151516,38795912748,qO3,qY6,52039091503,48387615312]⟩,⟨[Xau,X0,X1,X12,X4,X1g,X31,Xj,X5q,X50,Xdt,Xnn,X1dm,Xh4,Xi,Xo,X2m,Xi0],[4,qH9,44175490560,qI7,400,qI7,41560078252,qL8,qM0,6408639313,qK5,24276653632,3255649400,76485379272,qK7,54421618088,qL9,63144135036]⟩,⟨[Xau,X0,X4,Xh,X15,Xn,X31,X50,Xj,X5q,Xdt,X1dm,Xh4,Xi,Xo,X1pt,X2m,X5l],[2,qA9,200,17209729792,6161926882,18485780646,33103892890,-2507649411,qB5,qC6,qC3,qH8,qL3,42790264208,qL4,qF4,qD0,54617935512]⟩,⟨[Xau,X0,X6,X4,X15,Xn,X31,X50,Xj,X5q,Xdt,Xnn,X1dm,Xh4,Xi,Xo,X1pt,Xak],[2,qA9,37408205720,200,6161926882,18485780646,33103892890,-2507649411,qB5,qC6,qC3,17209729792,qH8,47676188236,qO3,qL4,qF4,35210014118]⟩]
private theorem Kz:FQ.allOk 17 C1q=true:=by decide +kernel
@[reducible] private noncomputable def C1r:List FQ.C:=[⟨[Xau,X0,X5,X6,X4,X1g,Xh,Xn,X2u,X31,X50,Xj,X5q,X28,Xdt,Xhq,Xo,Xqw],[16,480000000000,920387400996,17585532816,1600,kP8,1400387352996,21746788848,363340017004,1663093958720,-420954563615,16137497520,7333950016,3255649400,5947478128,563578106860,211175173552,1429599162524]⟩,⟨[Xau,X0,X6,X4,X1g,Xh,Xn,X31,X50,Xj,X5q,X28,Xdt,Xhq,Xi,Xo,X21u,Xi0],[256,7680000000000,281368525056,25600,450836686572,4602536814740,711288638572,4082422285272,804032334993,258199960320,117343200256,52090390400,95159650048,2477129403688,3077462417260,3378802776832,363340017004,10190354946980]⟩,⟨[Xau,X0,X5,X6,X4,Xh,Xn,X2u,X31,X50,Xj,X5q,X28,Xdt,Xhq,Xo,X2da,Xqw],[16,480000000000,1188345951548,17585532816,1600,1668345903548,kM5,450836686572,2002143553296,-534426806961,16137497520,7333950016,3255649400,5947478128,662011860124,211175173552,kP8,1927236470692]⟩,⟨[Xau,X0,X9,X1,X6,X4,X1g,Xn,X31,X50,Xj,X5q,X28,Xdt,Xhq,Xi,Xo,Xi0],[2,qA9,38795912748,52039091503,qD0,200,qV0,2718348606,26216736338,4152557205,qB5,qC6,kO3,qC3,25029761232,qO3,qY6,48387615312]⟩,⟨[Xau,X0,X6,X4,X1g,X17,Xh,Xn,X2u,X31,X50,Xj,X5q,X28,Xdt,Xi,Xqw,X1aw],[24,qV2,kE8,2400,kP7,316762760328,691635762344,32620183272,263220972076,1367484724360,-279195528635,qY1,qY2,kP3,kC2,28364165656,735453476636,563578106860]⟩,⟨[Xau,X0,X9,X1,X6,X4,X1g,X17,Xn,X31,X50,Xj,X5q,X28,Xdt,Xi,Xi0,X1aw],[2,qA9,13766151516,52039091503,qD0,200,qV0,qY6,2718348606,26216736338,4152557205,qB5,qC6,kO3,qC3,qO3,48387615312,25029761232]⟩,⟨[Xau,X0,X6,X4,X2,Xn,X31,X50,Xj,X5q,Xb,X5p,Xdt,Xnn,Xh4,Xi,X1ki,Xqw],[4,qH9,qL9,400,qL3,53695794764,148951667780,-22620305881,qL8,qM0,qL4,53695794764,qK5,129487195348,244115907000,66304193236,qI7,70420028236]⟩,⟨[Xau,X0,X1,X12,X6,X4,X2,X31,Xj,X5q,Xb,X3u,X50,Xdt,Xnn,Xh4,Xi,Xi0],[4,qH9,61589585476,qY5,qL9,400,qL3,41560078252,qL8,qM0,qL4,qF4,4227591501,qK5,22095605820,39407566468,qK7,80592517532]⟩,⟨[Xau,X0,X1,X6,X4,X2,Xh,Xn,X31,X50,Xj,X5q,Xb,X6c,X5p,X3u,Xdt,Xhq],[4,qH9,137503115917,qL9,400,qL3,105304502147,45748878296,133057834844,-15920537882,qL8,qM0,qL4,20148153383,14695485853,qF4,qK5,73966078004]⟩,⟨[Xau,X0,Xc,X1,X12,X4,X2,Xn,X31,X50,Xj,X5q,Xb,X6b,Xdt,Xi,X2m,Xi0],[4,qH9,21525350420,109606924920,qW2,400,qL3,-19561219384,2437639484,14570515877,qL8,qM0,qL4,qF4,qK5,141810466120,qL9,121964215036]⟩,⟨[Xau,X0,X9,X5,X6,X4,X2,Xh,X15,Xn,X31,X50,Xj,X5q,Xb,X55,X56,Xdt],[6,qF2,79900245328,80376742518,qI6,600,kM6,260376724518,117587034244,310435303170,212862586742,-40238665413,qH4,qG9,kF3,58683658152,qN6,qH5]⟩,⟨[Xau,X0,X3a,Xd,X6,X4,X1g,Xq,X15,Xn,X31,Xg9,Xro,X28,X7t,Xnn,Xh4,Xi],[18,540000000000,18154684710,46327404363,19783724418,1800,6152109579,79190690082,171559742630,459953675262,420688732138,71499119607,8250693768,3662605575,6690912894,295455106274,362341577198,414481851555]⟩,⟨[Xau,X0,X3a,X9,X1,X6,X4,X1g,X15,Xn,X31,Xg9,Xro,X28,X7t,Xhq,Xi,Xo],[2,qA9,qB5,54925117852,3651476191,qD0,200,qV0,16129205104,51105963918,58475146546,7944346623,qC6,kO3,qC3,25029761232,qO3,qY6]⟩,⟨[Xau,X0,X3a,X5,X6,X4,X1g,X17,Xh,Xn,X2u,X31,Xg9,Xro,X28,X7t,Xhq,X2sr],[16,480000000000,16137497520,920387400996,17585532816,1600,kP8,211175173552,1400387352996,21746788848,363340017004,1663093958720,420954563615,7333950016,3255649400,5947478128,563578106860,1429599162524]⟩,⟨[Xau,X0,X3a,X9,X1,X6,X4,X1g,X17,Xn,X31,X2ss,Xro,X28,X7t,Xi,X7m,X2st],[2,qA9,qB5,13766151516,52039091503,qD0,200,qV0,qY6,-9796532010,1186975106,7281277359,qC6,kO3,qC3,qO3,12514880616,60902495928]⟩,⟨[Xau,X0,X3a,X9,X1,X5,X6,X4,X2,Xn,Xu,X31,Xg9,Xro,Xb,X6c,X3u,X7t],[6,qF2,qH4,17860988878,18418300210,115864330016,qI6,600,kM6,31640278442,73966078004,125620674262,23880806823,qG9,kF3,15282419852,qO0,qH5]⟩]
private theorem Kk:FQ.allOk 17 C1r=true:=by decide +kernel
@[reducible] private noncomputable def C1s:List FQ.C:=[⟨[Xau,X0,X3a,X1,X6,X4,X2,Xh,X15,Xn,Xu,X2u,X31,Xg9,Xro,Xb,X6b,X7t],[12,qG8,qH1,7127143816,qH6,1200,kE9,31420222804,2862450174,-24128366658,98502793889,46566911945,251241348524,47761613646,qI4,kM0,qN6,qI5]⟩,⟨[Xau,X0,X3a,X9,X5,X6,X4,X2,Xh,X15,Xn,X31,Xg9,Xro,Xb,X55,X56,X7t],[6,qF2,qH4,79900245328,80376742518,qI6,600,kM6,260376724518,117587034244,310435303170,212862586742,40238665413,qG9,kF3,58683658152,qN6,qH5]⟩,⟨[Xau,X0,X3a,X9,X1,X6,X4,X1g,Xq,Xh,X15,Xn,Xu,X31,Xn5,Xo1,X28,X7t],[6,qF2,qH4,26632081248,48978655953,qI6,600,2050703193,qY6,64421124074,49754750774,131022401446,22295490308,125365917174,qG9,23833039869,kP4,qH5]⟩,⟨[Xau,X0,X3a,X9,X1,X5,X6,X4,X2,Xn,Xu,X31,Xn5,Xo1,Xb,X6c,X3u,X7t],[6,qF2,qH4,17860988878,18418300210,115864330016,qI6,600,kM6,31640278442,73966078004,125620674262,qG9,23880806823,kF3,15282419852,qO0,qH5]⟩,⟨[Xau,X0,X3a,X1,X6,X4,X2,Xh,X15,Xn,Xu,X2u,X31,Xn5,Xo1,Xb,X6b,X7t],[12,qG8,qH1,7127143816,qH6,1200,kE9,31420222804,2862450174,-24128366658,98502793889,46566911945,251241348524,qI4,47761613646,kM0,qN6,qI5]⟩,⟨[Xau,X0,X3a,X9,X5,X6,X4,X2,Xh,X15,Xn,X31,Xn5,Xo1,Xb,X55,X56,X7t],[6,qF2,qH4,79900245328,80376742518,qI6,600,kM6,260376724518,117587034244,310435303170,212862586742,qG9,40238665413,kF3,58683658152,qN6,qH5]⟩,⟨[Xau,X3a,X9,X1,X5,X7,Xe,X4,Xa,X2,Xq,X39,Xn,Xu,Xno,X1s,X6l,Xqc],[3,kP9,18987236386,37675840016,38420257706,6641192851,5107416212,300,qO0,2441737050,qF5,2415532021,-16020936543,qT9,-90871814397,-90000000000,kQ0,1115152149]⟩,⟨[Xau,X3a,X9,X1,X5,X7,Xe,X4,Xa,X2,Xq,X39,Xn,Xu,Xj3,X2n,X6l,Xqc],[3,kP9,18987236386,37675840016,38420257706,6641192851,5107416212,300,qO0,2441737050,qF5,2415532021,-16020936543,qT9,-60871814397,qX8,kQ0,1115152149]⟩,⟨[Xau,X3a,X9,X1,X5,X7,Xe,X4,Xa,X2,Xq,X39,Xn,Xu,Xrh,Xoj,X6l,Xqc],[3,kP9,18987236386,37675840016,38420257706,6641192851,5107416212,300,qO0,2441737050,qF5,2415532021,-16020936543,qT9,871814397,90000000000,kQ0,1115152149]⟩]
private theorem K12:FQ.allOk 17 C1s=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uCg8:MixRules62 .psi 1024 ⟨27946993183,26847897382,-29999997000,5015298822,19460820723,-24476103545,-4227591501,0,30000000000,30000005000,545261953,813912350,-10390019563,100,1008593595,0,458371876⟩ 371717383:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hc
  have x:=h.q.hL
  have y:=h.q.hr
  have o:=h.q.hv.1
  have u0:=h.limit
  have u1:=h.q.he.1
  have u5:=h.q.hv.2
  have u8:=h.q.hi
  have v1:=h.pay.pole.1
  have v4:=hz.hw
  have v5:=h.q.he.2
  have v7:=h.pay.floor
  have y2:=h.pay.pos
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun ζ=>?_
  rcases cost with ⟨n,s,y8,y5⟩|⟨n,s⟩|⟨n,s⟩|⟨n,s⟩|⟨n,s⟩
  ·have fee73:=uo5 (by decide) n mix
   try simp only[ubq,psiSpec] at fee73
   rcases fee73 with ⟨u7,v6,v8,y1⟩|⟨u7,v6,v8,y1,y6⟩;linarith only[ζ,t,u8,h.q.hs,h.bi,h.cz,y2,v1,un,ue,ezr,erz,n,s,y5,y1];linarith only[ζ,t,u8,h.q.hs,h.bi,y2,v1,un,ue,ezr,erz,n,s,y5,y1,y6]
  ·have fee73:=ukU (by decide) n mix
   try simp only[ubq,psiSpec] at fee73
   rcases h.noGPay with u7|⟨u7,v6⟩|u7
   ·exact r0 Y1s 0 u1 o u5 h.b0 h.so az v4 n u7
   ·rcases h.cash67 with m|⟨m,u3⟩;exact g0 Y1h 0 u7 m;rcases fee73 with ⟨u6,j⟩|⟨u6,j,v2⟩;obtain d|d:=step53 T 2049;obtain l|l:=h.byT74 512;linarith only[ζ,t,x,u8,y,h.bi,h.cz,ue,ezr,erz,az,v4,n,s,u3,j,l];linarith only[un,d,l];obtain l|l:=h.byT74 512;linarith only[ζ,t,x,u1,o,h.bi,h.cz,v7,ezr,erz,az,n,s,u3,j,d,l];obtain u2|u2:=step53 w 0;linarith only[ζ,t,x,y,h.q.ha,h.bi,h.cz,v7,re,ue,ezr,erz,n,s,j,l,u2];obtain y3|y3:=h.byT74 514;rcases h.uCases with y0|⟨y0,y9,w0,w1,w2⟩;obtain y4|y4:=step53 p 1976;linarith only[ζ,t,x,u1,o,h.bi,h.cz,erz,az,n,s,u3,j,u2,y3,y0,y4];linarith only[ζ,t,x,u1,o,h.bi,h.cz,v7,erz,az,n,s,u3,j,u2,y0,y4];linarith only[ζ,t,x,u1,o,h.bi,h.cz,v7,ezr,erz,az,n,s,u3,j,l,y0];linarith only[ζ,t,x,o,y,h.bi,h.cz,v7,ez,ezr,erz,az,v4,n,s,j,y3];linarith only[ζ,t,x,o,y,h.bi,v7,ue,ezr,erz,az,v4,n,s,u3,j,v2]
   ·rcases h.ucJ with ⟨m,u3⟩|⟨m,u3⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩
    ·rcases h.cash67 with u6|⟨u6,j⟩;exact g0 Y1h 0 m u6;rcases fee73 with ⟨d,v3⟩|⟨d,v3,y7⟩;linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,av,ezr,erz,n,s,u7,j,v3];linarith only[ζ,t,x,u1,o,u5,y,h.bi,av,ezr,erz,n,s,u7,j,v3,y7]
    ·rcases fee73 with ⟨u6,j⟩|⟨u6,j,v2⟩;linarith only[ζ,t,x,v5,u8,h.bi,h.cz,u0,v1,un,ez,ezr,n,s,u7,u3,j];linarith only[ζ,t,x,v5,u8,h.bi,u0,v1,un,ez,ezr,n,s,u7,u3,j,v2]
    ·rcases fee73 with ⟨u6,j⟩|⟨u6,j,v2⟩;rcases h.ucM with d|d|d|d|⟨d,v3⟩|d|d|d;exact g0 Y1h 1 m d;exact p0 Y1n 0 u3 d;linarith only[ζ,t,x,u1,u8,o,y,h.bi,h.cz,ut,erz,n,s,m,u4,j,d];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,d];linarith only[ζ,t,x,o,y,h.bi,h.cz,u0,ut,ezr,erz,n,s,m,j,d,v3];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,ut,erz,n,s,m,u9,j,d];linarith only[ζ,t,x,o,u5,y,h.bi,h.cz,u0,ut,ezr,erz,n,s,m,j,d];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,d];linarith only[ζ,t,x,u1,o,u5,y,h.bi,u0,ut,erz,n,s,m,u4,j,v2]
    ·rcases fee73 with ⟨u6,j⟩|⟨u6,j,v2⟩;rcases h.zero66 with d|d|d|d;exact g0 Y1h 1 m d;exact p0 Y1n 0 u3 d;rcases h.zero67 with l|l|l|⟨l,v0⟩|l|l|l;exact g0 Y1h 1 m l;exact p0 Y1n 0 u3 l;rcases h.ucM with u2|u2|u2|u2|⟨u2,v9⟩|u2|u2|u2;exact g0 Y1h 1 m u2;exact p0 Y1n 0 u3 u2;linarith only[ζ,t,x,u1,u8,y,h.bi,h.cz,ut,erz,v4,n,s,m,j,l,u2];linarith only[ζ,t,x,u1,u5,y,h.bi,h.cz,u0,ut,erz,v4,n,s,m,j,u2];linarith only[ζ,t,x,y,h.bi,h.cz,u0,ut,ezr,erz,n,s,m,j,d,u2,v9];linarith only[ζ,t,x,y,h.bi,h.cz,ut,erz,v4,n,s,m,u9,u4,j,d,u2];linarith only[ζ,t,x,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,d,u2];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,u2];rcases h.ucM with u2|u2|u2|u2|⟨u2,v9⟩|u2|u2|u2;exact g0 Y1h 1 m u2;exact p0 Y1n 0 u3 u2;linarith only[ζ,t,x,u8,y,h.bi,h.cz,ut,ezr,erz,n,s,m,j,d,v0,u2];linarith only[ζ,t,x,u1,u5,y,h.bi,h.cz,u0,ut,erz,v4,n,s,m,j,u2];linarith only[ζ,t,x,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,d,u2,v9];linarith only[ζ,t,x,o,y,h.bi,h.cz,ut,erz,n,s,m,u9,u4,j,d,u2];linarith only[ζ,t,x,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,d,u2];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,u2];linarith only[ζ,t,x,u8,y,h.bi,h.cz,ut,av,erz,n,s,m,u4,j,d,l];rcases h.ucM with u2|u2|u2|u2|⟨u2,v9⟩|u2|u2|u2;exact g0 Y1h 1 m u2;exact p0 Y1n 0 u3 u2;linarith only[ζ,t,x,y,h.bi,h.cz,ut,ezr,erz,n,s,m,u4,j,d,l,u2];linarith only[ζ,t,x,u1,u5,y,h.bi,h.cz,u0,ut,erz,v4,n,s,m,j,u2];linarith only[ζ,t,x,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,d,u2,v9];linarith only[ζ,t,x,o,y,h.bi,h.cz,ut,erz,n,s,m,u9,u4,j,d,u2];linarith only[ζ,t,x,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,d,u2];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,u2];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,l];rcases h.zero67 with l|l|l|⟨l,v0⟩|l|l|l;exact g0 Y1h 1 m l;exact p0 Y1n 0 u3 l;linarith only[ζ,t,x,u1,u8,o,y,h.bi,h.cz,ut,erz,n,s,m,j,d,l];linarith only[ζ,t,x,o,y,h.bi,h.cz,ut,ue,ezr,erz,n,s,m,j,d,v0];linarith only[ζ,t,x,o,y,h.q.ha,h.bi,h.cz,re,ut,erz,n,s,m,u4,j,l];linarith only[ζ,t,x,y,h.bi,h.cz,re,ut,ezr,erz,n,s,m,u9,j,d,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,ut,erz,n,s,m,u9,j,d,l];linarith only[ζ,t,x,v5,u8,o,h.bi,u0,v1,un,ezr,erz,n,s,u4,j,v2]
    ·rcases fee73 with ⟨u6,j⟩|⟨u6,j,v2⟩;linarith only[ζ,t,x,o,y,h.bi,h.cz,re,ut,ez,erz,n,s,m,u9,u4,j];linarith only[ζ,t,x,o,y,h.bi,re,ut,ez,erz,n,s,m,u9,u4,j,v2]
    ·rcases fee73 with ⟨u6,j⟩|⟨u6,j,v2⟩;rcases h.zero67 with d|d|d|⟨d,v3⟩|d|d|d;exact g0 Y1h 1 m d;exact p0 Y1n 0 u3 d;rcases h.ucM with l|l|l|l|⟨l,v0⟩|l|l|l;exact g0 Y1h 1 m l;exact p0 Y1n 0 u3 l;linarith only[ζ,t,x,u1,u8,o,y,h.bi,h.cz,ut,erz,n,s,m,j,d,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,o,y,h.bi,h.cz,u0,ut,ezr,erz,n,s,m,j,l,v0];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,ut,ez,erz,n,s,m,u4,j,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];rcases h.ucM with l|l|l|l|⟨l,v0⟩|l|l|l;exact g0 Y1h 1 m l;exact p0 Y1n 0 u3 l;linarith only[ζ,t,x,u8,o,y,h.bi,h.cz,ut,ezr,erz,n,s,m,j,v3,l];linarith only[ζ,t,x,u1,y,h.bi,h.cz,u0,ut,ez,erz,v4,n,s,m,j,l];linarith only[ζ,t,x,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l,v0];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,ut,erz,n,s,m,u4,j,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,ut,ez,erz,n,s,m,u4,j,d];rcases h.ucM with l|l|l|l|⟨l,v0⟩|l|l|l;exact g0 Y1h 1 m l;exact p0 Y1n 0 u3 l;linarith only[ζ,t,x,o,y,h.bi,h.cz,ut,ezr,erz,n,s,m,u4,j,d,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l,v0];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,ut,erz,n,s,m,u4,j,l];linarith only[ζ,t,x,o,u5,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,l];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,d];linarith only[ζ,t,x,v5,u8,h.bi,u0,v1,un,ez,ezr,n,s,u7,u4,j,v2]
    ·rcases fee73 with ⟨u6,j⟩|⟨u6,j,v2⟩;rcases h.zero67 with d|d|d|⟨d,v3⟩|d|d|d;exact g0 Y1h 1 m d;exact p0 Y1n 0 u3 d;rcases h.ucM with l|l|l|l|⟨l,v0⟩|l|l|l;exact g0 Y1h 1 m l;exact p0 Y1n 0 u3 l;linarith only[ζ,t,x,u1,u8,o,y,h.bi,h.cz,ut,erz,n,s,m,j,d,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,v0];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,ut,ez,erz,n,s,m,u4,j,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];rcases h.ucM with l|l|l|l|⟨l,v0⟩|l|l|l;exact g0 Y1h 1 m l;exact p0 Y1n 0 u3 l;linarith only[ζ,t,x,u8,o,y,h.bi,h.cz,ut,ezr,erz,n,s,m,j,v3,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,o,u5,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,v0];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,ut,erz,n,s,m,u4,j,l];linarith only[ζ,t,x,o,u5,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,l];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,ut,erz,n,s,m,u4,j,d];rcases h.ucM with l|l|l|l|⟨l,v0⟩|l|l|l;exact g0 Y1h 1 m l;exact p0 Y1n 0 u3 l;linarith only[ζ,t,x,o,y,h.bi,h.cz,ut,ezr,erz,n,s,m,u4,j,d,l];linarith only[ζ,t,x,u1,o,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,o,u5,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,v0];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,ut,erz,n,s,m,u4,j,l];linarith only[ζ,t,x,o,u5,y,h.bi,h.cz,u0,ut,ez,erz,n,s,m,j,l];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,l];linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,j,d];linarith only[ζ,t,x,v5,u8,h.bi,u0,v1,un,ez,ezr,n,s,u7,u4,j,v2]
  ·have fee73:=uih (by decide) n mix
   try simp only[ubq,psiSpec] at fee73
   rcases h.noGPay with u7|⟨u7,v6⟩|u7
   ·exact r0 Y1s 1 u1 o u5 h.b0 h.so az v4 n u7
   ·rcases h.cash67 with m|⟨m,u3⟩
    ·exact g0 Y1h 0 u7 m
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,o,y,h.bi,h.cz,v7,ue,ezr,erz,az,v4,n,s,u3,j]
   ·rcases h.ucJ with ⟨m,u3⟩|⟨m,u3⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩
    ·rcases h.cash67 with u6|⟨u6,j⟩
     ·exact g0 Y1h 0 m u6
     ·rcases fee73 with ⟨d,v3⟩
      ·linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,av,ezr,erz,n,s,u7,j,v3]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,v5,u8,h.bi,h.cz,u0,v1,un,ez,ezr,n,s,u7,u3,j]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,u4,j]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,v5,u8,o,h.bi,h.cz,u0,v1,un,ezr,erz,n,s,u4,j]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,o,y,h.bi,h.cz,re,ut,ez,erz,n,s,m,u9,u4,j]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,v5,u8,h.bi,h.cz,u0,v1,un,ez,ezr,n,s,u7,u4,j]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,v5,u8,h.bi,h.cz,u0,v1,un,ez,ezr,n,s,u7,u4,j]
  ·have fee73:=uiS (by decide) n mix
   try simp only[ubq,psiSpec] at fee73
   rcases h.noGPay with u7|⟨u7,v6⟩|u7
   ·exact r0 Y1s 2 u1 o u5 h.b0 h.so az v4 n u7
   ·rcases h.cash67 with m|⟨m,u3⟩
    ·exact g0 Y1h 0 u7 m
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,o,y,h.bi,h.cz,v7,ue,ezr,erz,az,v4,n,s,u3,j]
   ·rcases h.ucJ with ⟨m,u3⟩|⟨m,u3⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩|⟨m,u3,u9,u4⟩
    ·rcases h.cash67 with u6|⟨u6,j⟩
     ·exact g0 Y1h 0 m u6
     ·rcases fee73 with ⟨d,v3⟩
      ·linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,av,ezr,erz,n,s,u7,j,v3]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,v5,u8,h.bi,h.cz,u0,v1,un,ez,ezr,n,s,u7,u3,j]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,u1,o,u5,y,h.bi,h.cz,u0,ut,erz,n,s,m,u4,j]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,v5,u8,o,h.bi,h.cz,u0,v1,un,ezr,erz,n,s,u4,j]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,o,y,h.bi,h.cz,re,ut,ez,erz,n,s,m,u9,u4,j]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,v5,u8,h.bi,h.cz,u0,v1,un,ez,ezr,n,s,u7,u4,j]
    ·rcases fee73 with ⟨u6,j⟩
     ·linarith only[ζ,t,x,v5,u8,h.bi,h.cz,u0,v1,un,ez,ezr,n,s,u7,u4,j]
  ·have fee73:=ums (by decide) n mix
   try simp only[ubq,psiSpec] at fee73
   rcases fee73 with ⟨u7,v6,v8⟩|⟨u7,v6,v8⟩|⟨u7,v6⟩;linarith only[ζ,t,x,u8,h.bi,h.cz,y2,ut,uv,uk,ez,kz,kwz,n,s,v8];linarith only[ζ,t,x,u8,h.bi,y2,ut,uv,uk,ez,kz,kwz,n,s,v6,v8];linarith only[ζ,t,x,u8,h.bi,h.cz,y2,ut,uv,uk,ez,kz,kwz,s,u7,v6]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hL
  have d:=h.q.hv.1
  have u0:=h.q.hv.2
  have u1:=h.q.hi
  have u2:=h.q.hK
  have u5:=h.pay.pos
  have u9:=h.q.he.2
  have v2:=h.q.ha
  have v3:=h.pay.floor
  have v8:=h.q.he.1
  have y0:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun ζ=>?_
  rcases cost with ⟨m,n⟩|⟨m,n⟩|⟨m,n,v6⟩|⟨m,n,v6⟩|⟨m,n⟩
  ·have fee73:=uib.low mix m
   rcases hf with j|j
   ·rcases fee73 with ⟨y,x⟩
    ·rcases h.fix with l|⟨l,o,v1⟩;obtain s|s:=h.byR74 1023;obtain u7|u7:=step53 p 40909;obtain u6|u6:=step53 w (-10246);linarith only[d,u0,v2,u2,v3,ie,u7,u6];obtain u4|u4:=ubV hb0 (by decide) (-49);linarith only[u9,d,u0,u2,s,u6,u4];linarith only[ζ,t,u9,u0,u2,h.bi,h.cz,v3,ut,av,cm,hg,n,j,x,l,s,u4];obtain u6|u6:=step53 w (-10246);obtain u4|u4:=step53 p 40913;linarith only[u9,d,u0,u2,uk,lf,l,s,u6,u4];obtain v7|v7:=step53 w (-10247);obtain v0|v0:=step53 p 40920;linarith only[u9,d,u0,u2,uk,lf,l,s,v7,v0];obtain v9|v9:=step53 w (-10248);obtain u8|u8:=ubV hb0 (by decide) (-49);linarith only[ζ,t,d,u0,u2,h.bi,h.cz,ut,cm,hg,lf,n,j,x,l,s,u8];linarith only[ζ,t,d,u0,h.bi,h.cz,ut,cm,hg,lf,n,j,x,l,s,v9,u8];obtain u8|u8:=ubV hb0 (by decide) (-49);linarith only[u9,d,u0,u2,s,v9,u8];linarith only[ζ,t,d,u0,h.bi,h.cz,ut,cm,hg,lf,n,j,x,l,s,v7,u8];obtain v0|v0:=ubV hb0 (by decide) (-49);linarith only[u9,d,u0,u2,s,v7,v0];linarith only[ζ,t,d,u0,h.bi,h.cz,ut,cm,hg,lf,n,j,x,l,s,u6,v0];obtain u4|u4:=ubV hb0 (by decide) (-49);linarith only[u9,d,u0,u2,s,u6,u4];linarith only[ζ,t,u9,u2,h.bi,h.cz,ut,cm,hg,ie,n,j,x,l,s,u7,u4];obtain u7|u7:=ubV hb0 (by decide) (-49);linarith only[ζ,t,u0,u2,h.bi,h.cz,ut,uv,cm,hg,ie,lf,n,x,l,s,u7];linarith only[ζ,t,u1,u2,h.bi,h.cz,v3,ut,uv,av,cm,hg,ie,n,x,l,s,u7];linarith only[ζ,t,u0,v2,u2,h.bi,h.cz,u5,v3,uk,cm,hg,ie,n,j,x,o,v1]
   ·rcases fee73 with ⟨y,x⟩
    ·linarith only[ζ,t,v8,u1,d,v2,h.b0,h.so,h.cz,u5,y0,av,cm,hg,m,n,j,x]
  ·have fee73:=uib.one mix m (by decide)
   rcases hf with j|j
   ·rcases h.far1 hg more m with y|y
    ·rcases fee73 with ⟨l,o,v1⟩
     ·linarith only[ζ,t,u1,h.b0,h.so,h.cz,u5,um,ut,uv,cm,hg,ie,m,n,j,v1]
    ·rcases h.bucket hg with l|⟨l,o⟩|⟨l,o⟩|⟨l,o⟩
     ·exact g0 Y1h 2 y l
     ·rcases fee73 with ⟨s,v4,u3⟩
      ·linarith only[ζ,t,u1,h.b0,h.so,h.cz,u5,um,ut,uv,ie,m,n,j,y,o,u3]
     ·rcases fee73 with ⟨s,v4,u3⟩
      ·linarith only[ζ,t,u1,h.b0,h.so,h.cz,u5,um,ut,uv,ie,m,n,j,l,o,u3]
     ·rcases fee73 with ⟨s,v4,u3⟩
      ·linarith only[ζ,t,u1,h.b0,h.so,h.cz,u5,um,ut,uv,ie,m,n,j,l,o,u3]
   ·rcases h.far1 hg more m with y|y
    ·rcases fee73 with ⟨l,o,v1⟩
     ·linarith only[ζ,t,v8,u1,d,v2,h.b0,h.so,h.cz,u5,y0,av,cm,hg,m,n,j,v1]
    ·rcases h.bucket hg with l|⟨l,o⟩|⟨l,o⟩|⟨l,o⟩
     ·exact g0 Y1h 2 y l
     ·rcases fee73 with ⟨s,v4,u3⟩
      ·linarith only[ζ,t,v8,u1,d,v2,h.b0,h.so,h.cz,u5,y0,av,m,n,j,y,o,u3]
     ·rcases fee73 with ⟨s,v4,u3⟩
      ·linarith only[ζ,t,v8,u1,d,v2,h.b0,h.so,h.cz,u5,y0,av,m,n,j,l,o,u3]
     ·rcases fee73 with ⟨s,v4,u3⟩
      ·linarith only[ζ,t,v8,u1,d,v2,h.b0,h.so,h.cz,u5,y0,av,m,n,j,l,o,u3]
  ·have fee73:=uib.middle mix m (by decide) hp
   rcases id hp with j|⟨j,v5⟩|j;exact p0 Y1n 1 m j;rcases fee73 with ⟨y,x,y1⟩|⟨y,x⟩;linarith only[ζ,v8,u1,h.b0,h.cz,u5,ut,uv,cm,hg,ie,ef,gr,m,v6,v5,y1];exact p0 Y1n 2 j y;rcases fee73 with ⟨y,x,y1⟩|⟨y,x⟩;exact p0 Y1n 3 j y;linarith only[ζ,t,u1,h.bi,h.cz,v3,ut,uv,av,cm,hg,ie,gr,her,hw,v6,j,x]
  ·have fee73:=uib.high mix m (by decide) (by decide)
   rcases fee73 with ⟨j,v5⟩
   ·linarith only[ζ,t,u1,h.bi,h.cz,v3,ut,uv,av,cm,hg,ie,gr,her,hw,m,v6,v5]
  ·have fee73:=uib.high mix m (by decide) (by decide)
   rcases fee73 with ⟨j,v5⟩
   ·linarith only[ζ,t,u1,h.bi,h.cz,v3,ut,uv,av,cm,hg,ie,gr,her,hw,m,n,v5]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.he.1
  have s:=h.q.hi
  have x:=h.pay.pos
  have u0:=h.pay.pole.1
  have u1:=h.q.hc
  have u4:=h.q.ha
  have u7:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun ζ=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[ubq,psiSpec,Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u3⟩:=mixCell
     linarith only[ζ,u1,n,s,u7,u4,h.b0,h.so,h.cz,x,u0,av,hg,hs,hL,wax1,j,l,u3]
    ·rcases uca nuq with m|⟨m,d⟩
     ·have l:=j
      obtain ⟨o,u2⟩:=mixCell
      linarith only[ζ,u1,n,s,h.b0,h.so,h.cz,x,ut,uv,hg,ie,hs,hL,wax1,j,o,u2]
     ·have l:=j
      obtain ⟨o,u2⟩:=mixCell
      linarith only[hg,d,o]
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u3,u5,u8⟩:=mixCell
     linarith only[ζ,u1,n,s,u7,u4,h.b0,h.so,h.cz,x,u0,av,hg,hs,wax1,wax3,j,l,u8]
    ·rcases uca nuq with m|⟨m,d⟩
     ·have l:=j
      obtain ⟨o,u2,u9,u6⟩:=mixCell
      linarith only[ζ,u1,n,s,h.b0,h.so,h.cz,x,ut,uv,hg,ie,hs,wax1,wax3,j,o,u6]
     ·have l:=j
      obtain ⟨o,u2,u9,u6⟩:=mixCell
      linarith only[hg,d,o]
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u3,u5,u8⟩:=mixCell
     linarith only[ζ,u1,n,s,u7,u4,h.b0,h.so,h.cz,x,u0,av,hg,hs,wax1,wax3,j,l,u8]
    ·rcases uca nuq with m|⟨m,d⟩
     ·have l:=j
      obtain ⟨o,u2,u9,u6⟩:=mixCell
      linarith only[ζ,u1,n,s,h.b0,h.so,h.cz,x,ut,uv,ie,hs,g0x0,wax1,wax3,j,m,u6]
     ·have l:=j
      obtain ⟨o,u2,u9,u6⟩:=mixCell
      linarith only[hg,d,o]
   ·rcases nu with j|j
    ·have m:=j
     obtain ⟨l,u3,u5⟩:=mixCell
     linarith only[ζ,u1,n,s,h.q.hs,h.bi,h.cz,x,u0,av,uk,ur,hs,rv,lmu,g0x0,wax2,j,u5]
    ·have m:=j
     obtain ⟨l,u3,u5⟩:=mixCell
     linarith only[ζ,u1,n,s,h.bi,h.cz,x,u0,ut,uk,ur,hs,rv,g0x0,wax0,wax2,u5]
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear ζ;omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by clear ζ;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain j|j:=nu2;rcases nu with m|m;linarith only[ζ,n,s,u7,u4,h.b0,h.so,h.cz,x,u0,av,cm,hs,hL,lmu2,g0x0,y2,y,j,m];linarith only[ζ,n,s,u4,h.b0,h.so,h.cz,x,u0,av,ue,cm,ie,hs,lmu2,g0x0,y2,y,j,m];rcases uca nuq2 with m|⟨m,d⟩;rcases nu with l|l;linarith only[ζ,n,s,u7,u4,h.b0,h.so,h.cz,x,u0,av,cm,hs,lmu,g0x0,y2,y,j,m,l];linarith only[ζ,n,s,h.b0,h.so,h.cz,x,ut,uv,cm,ie,hs,lmu2,g0x0,y2,y,j,m,l];rcases nu with l|l;linarith only[ζ,n,s,u4,h.b0,h.so,h.cz,x,u0,av,ur,cm,hs,rv,lmu,g0x0,y2,y,d,l];linarith only[ζ,n,s,h.bi,h.cz,x,ut,uk,ur,cm,ie,hs,rv,g0x0,y2,y,m,d,l]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=high.eq
  have m:=h.q.hc
  have o:=h.q.hv.1
  have u7:=h.q.hi
  have v0:=h.q.hL
  have v1:=h.q.he.1
  have v4:=h.q.hv.2
  have v5:=h.pay.floor
  have v6:=h.q.ha
  have v9:=h.q.he.2
  have y1:=high.w2
  have y3:=h.pay.pos
  have y4:=high.w5
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have both73:=unV (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[ubq,psiSpec,Mode53.spec,ubL,ubM] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact XF (r0 Y1s 3 o v4 v6 h.b0 h.so hg hw j wax0)
   ·exact XF (r0 Y1s 4 o v4 v6 h.b0 h.so hg hw j wax0)
   ·rcases fee73 with ⟨t,d,u9⟩
    ·exact LB fun ζ=>j0 Ky 14 ζ m o h.b0 h.so h.cz y3 ut av hg ie la hw j wax0 wax1 wax2 u9
   ·rcases fee73 with ⟨t,d⟩
    ·obtain u2|u2:=step53 w 1126;exact LB fun ζ=>j0 Ky 15 ζ m v0 v1 u7 h.bi h.cz y3 h.pay.pole.1 un av hg ie j wax0 wax1 d u2;rcases h.uCases with u4|⟨u4,v7,u8,k2,k3⟩;exact LB fun ζ=>j0 Kz 0 ζ m v0 o v6 h.b0 h.so h.cz y3 h.pay.pole.1 ie j g0x0 wax0 wax1 d u2 u4;exact LB fun ζ=>j0 Kz 1 ζ m v0 v1 u7 h.b0 h.so h.cz y3 um uv hg j wax0 wax1 d v7 u8
   ·rcases fee73 with ⟨t,d,u9,u3⟩
    ·exact LB fun ζ=>j0 Kz 2 ζ m v1 u7 o h.b0 h.so h.cz y3 ut av hg la j wax0 wax1 wax3 u3
   ·rcases fee73 with ⟨t,d,u9⟩
    ·obtain u2|u2:=h.byR74 358;obtain u4|u4:=step53 r 716;exact XF (r0 Y1s 5 o v4 v6 h.b0 h.so hg j wax0 u4);exact LB fun ζ=>j0 Kz 3 ζ m v0 o v6 h.b0 h.cz y3 ut av hg la j wax0 wax2 u9 u2 u4;exact LB fun ζ=>j0 Kz 4 ζ m v0 v1 u7 h.b0 h.so h.cz y3 ut av ie j g0x0 wax0 wax2 u9 u2
   ·rcases h.ubv high with ⟨t,d⟩|⟨t,d,u9,u3⟩|⟨t,d,u9,u3⟩|⟨t,d,u9,u3,y5⟩|⟨t,d,u9,u3,y5⟩
    ·rcases h.cash67 with u2|⟨u2,l⟩
     ·exact XF (g0 Y1h 0 t u2)
     ·rcases fee73 with ⟨u4,v7,u8,_⟩
      ·obtain s|s:=h.byR74 341
       ·obtain u0|u0:=h.byT74 343;obtain n|n:=step53 r 682;exact XF (t0 K11 3 o v4 v6 hg ie lm n);rcases h.vCases with x|⟨x,w4,w6,w7,y6,w8⟩;rcases h.uCases with u1|⟨u1,k4,y9,k5,k6⟩;obtain u6|u6:=h.byT74 342;obtain v3|v3:=step53 p 1346;obtain u5|u5:=step53 k 853;exact LB fun ζ=>j0 Kz 5 ζ m h.bi h.cz lm j g0x0 wax0 wax1 wax2 l u8 s n x u1 u6 u5;exact XF (FQ.f10 K1u 0 v9 u7 un j g0x0 wax0 l s u6 v3 u5);obtain u5|u5:=step53 k 853;exact LB fun ζ=>j0 Kz 6 ζ m h.bi h.cz lm j g0x0 wax0 wax1 wax2 l u8 s n x u1 v3 u5;exact LB fun ζ=>j0 Kz 7 ζ m u7 v6 h.bi h.cz g0x0 wax1 wax2 l u4 u8 s n x u1 u6 u5;obtain v3|v3:=step53 k 853;obtain u5|u5:=step53 b 0;obtain v2|v2:=step53 i 0;exact XF (FQ.f7 K1d 1 lm j g0x0 wax0 s n v3 v2);exact LB fun ζ=>j0 Kz 8 ζ m h.cz ie lm j g0x0 wax0 wax1 wax2 l u8 u0 n x u1 u5 v2;exact LB fun ζ=>j0 Kz 9 ζ m h.bi h.cz lm j g0x0 wax0 wax1 wax2 l u8 s u0 n x u1 u5;exact LB fun ζ=>j0 Kz 10 ζ m u7 v6 h.bi h.cz g0x0 wax1 wax2 l u4 u8 s u0 n x u1 v3;exact XF (t0 K11 4 v9 o v4 hg lm s y9);exact XF (g0 Y1h 0 t y6);obtain n|n:=step53 r 682;exact XF (t0 K11 3 o v4 v6 hg ie lm n);rcases h.vCases with x|⟨x,w4,w6,w7,y6,w8⟩;rcases h.uCases with u1|⟨u1,k4,y9,k5,k6⟩;obtain u6|u6:=step53 p 1310;obtain v3|v3:=step53 b 0;obtain u5|u5:=step53 i 0;exact XF (r0 Y1s 6 v5 j y4 g0x0 wax0 s n u6 u5);obtain v2|v2:=step53 T 1379;obtain v8|v8:=step53 p 1295;exact XF (FQ.f11 K1r 0 o un ie lm j g0x0 wax0 l s n v2 v8);obtain w0|w0:=step53 k 852;exact XF (r0 Y1s 7 o v4 ie lm j g0x0 wax0 w0);exact XF (FQ.f10 K1u 1 v9 un j g0x0 wax0 l s u6 u5 v2 w0);obtain v8|v8:=step53 k 852;exact XF (r0 Y1s 7 o v4 ie lm j g0x0 wax0 v8);exact LB fun ζ=>j0 Kz 11 ζ m h.cz v5 ie j g0x0 wax0 wax1 wax2 l u8 n x u1 v3 u5 v8;obtain u5|u5:=step53 T 1379;obtain v2|v2:=step53 p 1295;exact XF (FQ.f11 K1r 0 o un ie lm j g0x0 wax0 l s n u5 v2);obtain v8|v8:=step53 k 852;exact XF (r0 Y1s 7 o v4 ie lm j g0x0 wax0 v8);exact XF (FQ.f11 K1r 1 v9 h.bi un j g0x0 wax0 l s u6 v3 u5 v8);obtain v2|v2:=step53 k 852;exact XF (r0 Y1s 7 o v4 ie lm j g0x0 wax0 v2);exact LB fun ζ=>j0 Kz 12 ζ m h.bi h.cz v5 j g0x0 wax0 wax1 wax2 l u8 s n x u1 v3 v2;obtain v3|v3:=step53 b 0;obtain u5|u5:=step53 i 0;obtain v2|v2:=step53 k 853;exact XF (FQ.f7 K1d 2 lm j g0x0 wax0 s n u5 v2);exact LB fun ζ=>j0 Kz 13 ζ m u7 v6 h.cz v5 g0x0 wax1 wax2 u4 u8 s u0 n x u1 v3 v2;exact LB fun ζ=>j0 Kz 14 ζ m h.cz ie lm j g0x0 wax0 wax1 wax2 u8 u0 n x u1 u6 v3 u5;exact LB fun ζ=>j0 Kz 15 ζ m h.bi h.cz lm j g0x0 wax0 wax1 wax2 u8 s u0 n x u1 u6 v3;exact XF (t0 K11 4 v9 o v4 hg lm s y9);exact XF (FQ.f2 K1c 4 un u0 y6)
       ·rcases h.vCases with u0|⟨u0,w1,w9,k0,y8,k1⟩;rcases h.uCases with n|⟨n,k7,w3,k8,k9⟩;obtain x|x:=step53 p 1328;obtain u1|u1:=step53 T 1364;obtain u6|u6:=step53 k 853;exact XF (FQ.f11 K1r 2 o un ie lm j y4 g0x0 wax0 l x u1 u6);linarith only[m,h.bi,h.cz,v5,ie,j,g0x0,wax0,wax1,wax2,l,u8,u0,n,x,u1,u6];obtain u6|u6:=step53 k 853;exact LB fun ζ=>j0 Kk 0 ζ m o h.bi h.cz v5 ie j y4 g0x0 wax0 wax1 wax2 l u8 s n u6;exact LB fun ζ=>j0 Kk 1 ζ m h.bi h.cz v5 ie j g0x0 wax0 wax1 wax2 l u8 s u0 n x u6;obtain u1|u1:=step53 k 853;exact LB fun ζ=>j0 Kk 2 ζ m o h.bi h.cz ie j y4 g0x0 wax0 wax1 wax2 l u8 s n x u1;exact LB fun ζ=>j0 Kk 3 ζ m v1 u7 h.bi h.cz v5 j g0x0 wax0 wax1 wax2 l u8 s u0 n u1;obtain x|x:=step53 k 853;obtain u1|u1:=ubS (ubj a) (by decide) 1;exact XF (FQ.f9 K1q 2 o ay ie lm j g0x0 wax0 s x u1);obtain u6|u6:=step53 r 684;exact XF (FQ.f7 K1d 3 o ya hg ie lm s u1 u6);exact LB fun ζ=>j0 Kk 4 ζ m h.bi h.cz v5 um ie j y4 g0x0 wax0 wax1 wax2 l u8 u0 x u6;obtain u1|u1:=step53 r 684;exact XF (FQ.f5 Y1q 0 hg j wax0 w3 x u1);exact LB fun ζ=>j0 Kk 5 ζ m v1 u7 h.bi h.cz v5 um j g0x0 wax0 wax1 wax2 l u8 u0 x u1;exact XF (g0 Y1h 0 t y8)
    ·rcases fee73 with ⟨u2,l,y0,_⟩
     ·obtain u4|u4:=h.byR74 341;obtain s|s:=step53 r 682;exact XF (FQ.f7 K1d 4 o v4 v6 hg lm j d s);rcases h.vCases with u0|⟨u0,w1,w9,k0,y8,k1⟩;obtain n|n:=step53 p 3358;exact XF (FQ.f9 K1q 3 v9 o v4 j g0x0 wax0 d u3 u4 n);obtain x|x:=step53 k 853;exact LB fun ζ=>j0 Kk 6 ζ m h.bi h.cz ut j g0x0 wax0 wax1 wax2 t u9 y0 u4 s u0 n x;exact LB fun ζ=>j0 Kk 7 ζ m u7 v6 h.bi h.cz ut g0x0 wax1 wax2 t u3 u2 y0 u4 s u0 x;exact XF (FQ.f7 K1d 5 v9 v4 hg j y1 u4 u0 w1);exact LB fun ζ=>j0 Kk 8 ζ m u7 h.bi h.cz ut ie j g0x0 wax0 wax1 wax2 t d u9 u3 y0 u4
    ·rcases fee73 with ⟨u2,l,y0,_⟩
     ·rcases h.vCases with u4|⟨u4,v7,u8,k2,k3,l0⟩;obtain s|s:=step53 b 0;obtain u0|u0:=step53 k 853;exact XF (r0 Y1s 8 v9 lm j g0x0 wax0 d u4 u0);exact LB fun ζ=>j0 Kk 9 ζ m v9 u7 v6 h.cz ut j g0x0 wax0 wax1 wax2 t u3 y0 u4 s u0;exact XF (FQ.f4 Y1i 0 v9 h.bi d u4 s);exact XF (t0 K11 5 v9 u7 y1 u9 u4 v7)
    ·rcases fee73 with ⟨u2,l,y0,_⟩
     ·exact LB fun ζ=>j0 Kk 10 ζ m v1 o h.bi h.cz ut ie lm j g0x0 wax0 wax1 wax2 t d u3 y0
    ·rcases fee73 with ⟨u2,l,y0,_⟩
     ·exact LB fun ζ=>j0 Kk 10 ζ m v1 o h.bi h.cz ut ie lm j g0x0 wax0 wax1 wax2 t d u3 y0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨t,d⟩|⟨t,d,u9,u3⟩|⟨t,d,u9,u3⟩|⟨t,d,u9,u3,y5⟩|⟨t,d,u9,u3,y5⟩
     ·rcases h.cash67 with u2|⟨u2,l⟩
      ·exact XF (g0 Y1h 0 t u2)
      ·rcases fee73 with ⟨u4,v7⟩
       ·obtain s|s:=h.byR74 341;obtain u0|u0:=h.byT74 855;obtain n|n:=step53 r 682;exact XF (t0 K11 3 o v4 v6 hg ie lm n);linarith only[m,v0,h.bi,h.cz,v5,av,lm,j,y1,g0x0,wax0,y7,l,v7,s,u0,n];obtain n|n:=step53 r 682;exact XF (t0 K11 3 o v4 v6 hg ie lm n);rcases h.vCases with x|⟨x,w4,w6,w7,y6,w8⟩;exact LB fun ζ=>j0 Kk 11 ζ m v0 v4 h.bi h.cz v5 av lm j g0x0 wax0 y7 l v7 s n x;exact XF (FQ.f2 K1c 5 un u0 y6);rcases h.vCases with u0|⟨u0,w1,w9,k0,y8,k1⟩;rcases h.uCases with n|⟨n,k7,w3,k8,k9⟩;exact LB fun ζ=>j0 Kk 12 ζ m v0 v1 u7 h.bi h.cz v5 lm j g0x0 wax0 y7 l v7 s u0 n;obtain x|x:=step53 k 1109;exact LB fun ζ=>j0 Kk 13 ζ m v0 o h.bi h.cz v5 um ie j y4 g0x0 wax0 y7 l v7 s x;exact LB fun ζ=>j0 Kk 14 ζ m v0 v1 u7 h.bi h.cz v5 um j g0x0 eq7 y7 l v7 u0 w3 x;exact XF (g0 Y1h 0 t y8)
     ·rcases fee73 with ⟨u2,l⟩
      ·exact LB fun ζ=>j0 Kk 15 ζ m v0 v1 u7 o h.bi h.cz ut j y1 g0x0 wax0 y7 t d u3 l
     ·rcases fee73 with ⟨u2,l⟩
      ·exact LB fun ζ=>j0 K12 0 ζ m v0 u7 h.bi h.cz ut ie lm j y1 y4 g0x0 wax0 y7 t u3 l
     ·rcases fee73 with ⟨u2,l⟩
      ·exact LB fun ζ=>j0 K12 1 ζ m v0 v1 o h.bi h.cz ut ie lm j g0x0 wax0 y7 t d u3 l
     ·rcases fee73 with ⟨u2,l⟩
      ·exact LB fun ζ=>j0 K12 1 ζ m v0 v1 o h.bi h.cz ut ie lm j g0x0 wax0 y7 t d u3 l
    ·rcases h.ubv high with ⟨t,d⟩|⟨t,d,u9,u3⟩|⟨t,d,u9,u3⟩|⟨t,d,u9,u3,y5⟩|⟨t,d,u9,u3,y5⟩
     ·rcases h.cash67 with u2|⟨u2,l⟩
      ·exact XF (g0 Y1h 0 t u2)
      ·rcases fee73 with ⟨u4,v7⟩
       ·exact LB fun ζ=>j0 K12 2 ζ m v0 v1 u7 h.bi h.cz v5 av ie lm j y1 g0x0 wax1 ge8 l v7
     ·rcases fee73 with ⟨u2,l⟩
      ·exact LB fun ζ=>j0 K12 3 ζ m v0 v1 u7 o h.bi h.cz ut j y1 g0x0 wax1 ge8 t d u3 l
     ·rcases fee73 with ⟨u2,l⟩
      ·exact LB fun ζ=>j0 K12 4 ζ m v0 u7 h.bi h.cz ut ie lm j y1 y4 g0x0 wax1 ge8 t u3 l
     ·rcases fee73 with ⟨u2,l⟩
      ·exact LB fun ζ=>j0 K12 5 ζ m v0 v1 o h.bi h.cz ut ie lm j g0x0 wax1 ge8 t d u3 l
     ·rcases fee73 with ⟨u2,l⟩
      ·exact LB fun ζ=>j0 K12 5 ζ m v0 v1 o h.bi h.cz ut ie lm j g0x0 wax1 ge8 t d u3 l
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   exact LB fun ζ=>j0 K12 6 ζ v0 v1 u7 o h.b0 h.so h.cz y3 ut av la j y1 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   exact LB fun ζ=>j0 K12 7 ζ v0 v1 u7 o h.b0 h.so h.cz y3 ut av la j y1 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   exact LB fun ζ=>j0 K12 8 ζ v0 v1 u7 o h.b0 h.so h.cz y3 ut av la j y1 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end ProofsLocalPay72PriceProofG25663x162
