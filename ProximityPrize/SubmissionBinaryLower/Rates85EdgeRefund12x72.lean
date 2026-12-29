import Mathlib.Tactic.Linarith
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85AlignCore85
import ProximityPrize.SubmissionBinaryLower.Rates85OuterBand72
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
import ProximityPrize.SubmissionBinaryLower.Rates85TMoveShape69
import ProximityPrize.SubmissionBinaryLower.VC77
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.W75.VC77
open ProximityPrize.SubmissionBinaryLower.W75 (Zaa Zac Zag Zah Zai Zal Zay ZbP gk yk)
noncomputable section
open ProximityPrize.SubmissionBinaryLower.uiD
section
section

namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000








































end
end ProximityPrize.SubmissionBinaryLower
end
end
section
section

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
theorem uChI:MixRules62 .psi 32 ⟨40000003000,28980354650,-39999997000,12708981370,19810349184,-32519330154,-7298116980,0,49389897,120,289459795,370338461,-10822990459,10,1160958962,0,29907432⟩ 984997987:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.hc
  have e6:=h.bi
  have e7:=h.q.hL
  have e8:=h.cz
  have e9:=h.q.hr
  have f0:=h.q.hv.1
  have g0:=h.q.hv.2
  have g1:=h.q.he.1
  have g2:=h.q.hi
  have g3:=h.pay.pos
  have g4:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨J,S,b8,c7⟩|⟨J,S⟩|⟨J,S⟩|⟨J,S⟩|⟨J,S⟩
  ·have mixZ:=uo5 (by decide) J mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨N,K,l,a9⟩|⟨N,K,l,a9,b6⟩;exact A3O 0 h.q.hs e6 J erz ue ezr re e5 f0 e8 g3 g4 S c7 a9;exact A3O 1 h.q.hs e6 J erz ue ezr re e5 f0 g3 g4 S c7 a9 b6
  ·have mixZ:=ukU (by decide) J mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨N,K⟩|⟨N,K,l⟩
   ·rcases h.noGPay with I|⟨I,W⟩|I
    ·rcases h.ucJ with ⟨F,U⟩|⟨F,U⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩
     ·rcases h.cash67 with D|⟨D,B⟩;exact yk 6 F D;obtain O|O:=h.byT74 17;exact A3T 0 I B O ezr e6 J erz e8 S K e7 e5 h.q.ha f0 g1 e9;obtain Q|Q:=step53 w 0;exact A3T 1 ez e6 ezr B I e5 e7 J e9 h.q.ha e8 g3 un S K Q;exact A3T 2 az e6 I erz J ezr O e5 e7 g1 f0 e8 g3 S K Q
     ·exact A3T 3 J I e8 S e5 g3 K e7 ut F h.so ez U h.limit g0 f0
     ·rcases h.ucM with D|D|D|D|⟨D,B⟩|D|D|D;exact yk 6 D F;exact gk 0 U D;exact A3T 4 erz e6 j I J e5 e7 f0 re e9 e8 ut S K F D;exact A3T 5 e5 e7 D J erz g1 e6 h.limit g0 f0 e9 e8 ut S K F;exact A3T 6 D e6 B h.limit erz J e5 e7 f0 re e9 e8 ut S K F;exact A3T 7 e5 e7 e6 D J a1 erz g0 f0 re e9 e8 ut S K F;exact A3T 8 e5 e7 e6 D h.limit J erz ez ezr f0 e9 e8 ut S K F;exact A3T 9 e5 e7 e6 D h.limit J erz ez ezr f0 e9 e8 ut S K F
     ·rcases h.zero66 with D|D|D|D;exact yk 6 D F;exact gk 0 U D;rcases h.ufO F U with ⟨O,alignedPay⟩|⟨⟨O,b1⟩,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩;rcases alignedPay with Q|Q;exact A3T 10 erz e6 j I J e5 e7 ezr e9 e8 ut S K F D Q;exact A3T 11 erz e6 Q h.limit J hz.hw g0 ezr e5 e7 e8 g4 un S K D;rcases alignedPay with Q|⟨Q,b3⟩;exact A3T 10 erz e6 j I J e5 e7 ezr e9 e8 ut S K F D Q;exact A3T 12 e5 e7 e6 b3 h.limit J erz g0 f0 e9 e8 ut S K F D;exact A3T 13 j e6 erz O I hz.hw J e5 e7 e9 e8 ut S K F D;rcases alignedPay with Q|Q;exact A3T 10 erz e6 j I J e5 e7 ezr e9 e8 ut S K F D Q;exact A3T 14 e5 e7 e6 Q h.limit J erz g0 f0 e9 e8 ut S K F D;rcases alignedPay with Q|Q;exact A3T 10 erz e6 j I J e5 e7 ezr e9 e8 ut S K F D Q;exact A3T 15 e5 e7 e6 Q h.limit J erz g0 f0 e9 e8 ut S K F D;exact A3T 16 ez erz e6 j I J a1 D e5 e7 f0 e8 ut S K F
     ·exact A3T 17 e5 e7 e6 j J a1 erz ez f0 re e9 e8 ut S K F
     ·rcases h.zero66 with D|D|D|D;exact yk 6 D F;exact gk 0 U D;rcases h.ufO F U with ⟨O,alignedPay⟩|⟨⟨O,b1⟩,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩;rcases alignedPay with Q|Q;exact A3T 18 erz e6 j I J e5 e7 ezr e9 e8 ut S K F D Q;exact A3T 5 e5 e7 Q J erz g1 e6 h.limit g0 f0 e9 e8 ut S K F;rcases alignedPay with Q|⟨Q,b3⟩;exact A3T 18 erz e6 j I J e5 e7 ezr e9 e8 ut S K F D Q;exact A3T 19 Q e6 b3 h.limit erz hz.hw J e5 e7 e9 e8 ut S K F D;exact A3T 20 j O e5 e7 e6 J erz g0 f0 e9 e8 ut S K F D;rcases alignedPay with Q|Q;exact A3T 18 erz e6 j I J e5 e7 ezr e9 e8 ut S K F D Q;exact A3T 14 e5 e7 e6 Q h.limit J erz g0 f0 e9 e8 ut S K F D;rcases alignedPay with Q|Q;exact A3T 18 erz e6 j I J e5 e7 ezr e9 e8 ut S K F D Q;exact A3T 15 e5 e7 e6 Q h.limit J erz g0 f0 e9 e8 ut S K F D;exact A3T 21 ez erz e6 j I J a1 D e5 e7 f0 e8 ut S K F
     ·rcases h.zero66 with D|D|D|D;exact yk 6 D F;exact gk 0 U D;rcases h.ufO F U with ⟨O,alignedPay⟩|⟨⟨O,b1⟩,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩;rcases alignedPay with Q|Q;exact A3T 22 erz e6 j I J e5 e7 ezr e9 e8 ut S K F D Q;exact A3T 5 e5 e7 Q J erz g1 e6 h.limit g0 f0 e9 e8 ut S K F;rcases alignedPay with Q|⟨Q,b3⟩;exact A3T 22 erz e6 j I J e5 e7 ezr e9 e8 ut S K F D Q;exact A3T 12 e5 e7 e6 b3 h.limit J erz g0 f0 e9 e8 ut S K F D;exact A3T 23 j O e5 e7 e6 J erz g0 f0 e9 e8 ut S K F D;rcases alignedPay with Q|Q;exact A3T 22 erz e6 j I J e5 e7 ezr e9 e8 ut S K F D Q;exact A3T 14 e5 e7 e6 Q h.limit J erz g0 f0 e9 e8 ut S K F D;rcases alignedPay with Q|Q;exact A3T 22 erz e6 j I J e5 e7 ezr e9 e8 ut S K F D Q;exact A3T 15 e5 e7 e6 Q h.limit J erz g0 f0 e9 e8 ut S K F D;exact A3T 24 ez erz e6 j I J a1 D e5 e7 f0 e8 ut S K F
    ·rcases h.cash67 with F|⟨F,U⟩;exact yk 6 I F;obtain D|D:=h.byT74 17;obtain O|O:=step53 w 0;obtain Q|Q:=step53 T 65;obtain s|s:=h.byT74 16;exact A3T 25 e5 e7 e6 erz U ue g1 J e9 h.q.ha e8 s un S K O;exact A3n 0 s Q un;obtain s|s:=h.byT74 16;exact A3T 26 e8 S e5 U K av e7 J e6 ezr g1 s Q O f0 g2;exact A3T 27 ue e6 h.pay.floor erz ezr s e5 e7 re J e9 h.q.ha e8 S K O;exact A3U 0 h.pay.floor e8 S e5 U D K az e7 J ezr e6 erz O g1 f0;obtain O|O:=step53 w 0;exact A3U 1 ue e6 h.pay.floor av erz ezr D e5 e7 re J e9 e8 S K O;exact A3U 2 h.pay.floor e6 az erz J ezr D e5 e7 g1 f0 e8 g3 S K O
    ·rcases h.ucJ with ⟨F,U⟩|⟨F,U⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩;rcases h.cash67 with D|⟨D,B⟩;exact yk 6 F D;exact A3U 3 e5 e7 e6 B I av J erz ez ezr g1 f0 e9 e8 S K;exact A3U 4 J I U e5 e7 h.limit ezr ez h.q.he.2 e6 g2 e8 g4 un S K;rcases h.ucM with D|D|D|D|⟨D,B⟩|D|D|D;exact yk 6 D F;exact gk 0 U D;exact A3U 5 e5 e7 e6 j J erz g2 f0 re e9 e8 ut S K F D;exact A3T 5 e5 e7 D J erz g1 e6 h.limit g0 f0 e9 e8 ut S K F;exact A3T 6 D e6 B h.limit erz J e5 e7 f0 re e9 e8 ut S K F;exact A3T 7 e5 e7 e6 D J a1 erz g0 f0 re e9 e8 ut S K F;exact A3U 6 e5 e7 e6 D h.limit J erz ez f0 re e9 e8 ut S K F;exact A3U 7 e5 e7 e6 D h.limit J erz ez f0 re e9 e8 ut S K F;rcases h.zero66 with D|D|D|D;exact yk 6 D F;exact gk 0 U D;rcases h.ufO F U with ⟨O,alignedPay⟩|⟨⟨O,b1⟩,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩;rcases alignedPay with Q|Q;exact A3U 8 e5 e7 e6 O erz J hz.hw g2 e9 e8 ut S K F D Q;exact A3T 11 erz e6 Q h.limit J hz.hw g0 ezr e5 e7 e8 g4 un S K D;rcases alignedPay with Q|⟨Q,b3⟩;exact A3U 9 e5 e7 e6 b1 J erz g2 f0 e9 e8 ut S K F D Q;exact A3U 10 Q e6 b3 h.limit erz J e5 e7 f0 e9 e8 ut S K F D;exact A3U 11 j O e5 e7 e6 J erz g2 f0 e9 e8 ut S K F D;rcases alignedPay with Q|Q;exact A3U 12 j e8 O S e5 Q K e7 J e6 erz f0 D ut F e9;exact A3T 14 e5 e7 e6 Q h.limit J erz g0 f0 e9 e8 ut S K F D;rcases alignedPay with Q|Q;exact A3U 13 O e8 j S e5 Q K e7 J e6 erz D ut F f0 e9;exact A3T 15 e5 e7 e6 Q h.limit J erz g0 f0 e9 e8 ut S K F D;rcases h.zero67 with O|O|O|⟨O,b1⟩|O|O|O;exact yk 6 O F;exact gk 0 U O;exact A3U 14 e5 e7 O J erz g1 e6 g2 f0 D e9 e8 ut S K F;exact A3U 15 e5 e7 b1 J erz f0 e6 ue re D e9 e8 ut S K F;exact A3U 16 j e6 O erz J e5 e7 f0 re e9 h.q.ha e8 ut S K F;exact A3U 17 e5 e7 e6 O erz f0 re J a1 D e9 e8 ut S K F;exact A3U 18 e5 e7 e6 O erz f0 re J a1 D e9 e8 ut S K F;exact A3T 17 e5 e7 e6 j J a1 erz ez f0 re e9 e8 ut S K F;rcases h.ufO F U with ⟨D,alignedPay⟩|⟨⟨D,B⟩,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩;rcases alignedPay with O|O;exact A3U 19 e5 e7 D J erz g1 e6 g2 f0 e9 e8 ut S K F O;exact A3T 5 e5 e7 O J erz g1 e6 h.limit g0 f0 e9 e8 ut S K F;rcases alignedPay with O|⟨O,b1⟩;exact A3U 20 e5 e7 B J erz f0 e6 ue re e9 e8 ut S K F O;exact A3U 21 e5 e7 e6 b1 h.limit J erz ez f0 re e9 e8 ut S K F;exact A3U 22 j D e5 e7 e6 J erz ez ezr f0 e9 e8 ut S K F;rcases alignedPay with O|O;exact A3U 23 j e6 D erz J e5 e7 f0 re e9 e8 ut S K F O;exact A3T 8 e5 e7 e6 O h.limit J erz ez ezr f0 e9 e8 ut S K F;rcases alignedPay with O|O;exact A3U 24 j e6 D erz J e5 e7 f0 re e9 e8 ut S K F O;exact A3T 9 e5 e7 e6 O h.limit J erz ez ezr f0 e9 e8 ut S K F;rcases h.ufO F U with ⟨D,alignedPay⟩|⟨⟨D,B⟩,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩;rcases alignedPay with O|O;exact A3U 19 e5 e7 D J erz g1 e6 g2 f0 e9 e8 ut S K F O;exact A3T 5 e5 e7 O J erz g1 e6 h.limit g0 f0 e9 e8 ut S K F;rcases alignedPay with O|⟨O,b1⟩;exact A3U 20 e5 e7 B J erz f0 e6 ue re e9 e8 ut S K F O;exact A3U 21 e5 e7 e6 b1 h.limit J erz ez f0 re e9 e8 ut S K F;exact A3U 25 j D e5 e7 e6 J erz ez ezr f0 e9 e8 ut S K F;rcases alignedPay with O|O;exact A3U 26 j e8 D S e5 O K e7 ut F J e6 erz re e9 f0;exact A3T 8 e5 e7 e6 O h.limit J erz ez ezr f0 e9 e8 ut S K F;rcases alignedPay with O|O;exact A3U 27 D e8 j S e5 O K e7 ut F J e6 erz re f0 e9;exact A3T 9 e5 e7 e6 O h.limit J erz ez ezr f0 e9 e8 ut S K F
   ·exact A3Z 0 ya K S e5 yn h.pay.floor g3 g4 l e7 J e6 erz ezr re e9 f0
  ·have mixZ:=uih (by decide) J mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨N,K⟩
   ·rcases h.fix with I|⟨I,W,a3⟩;exact A3O 2 e8 S e5 rb K e7 J erz ez e6 g0 ut I e9 f0;exact A3W 0 e5 e7 e6 a3 h.pay.floor ezr J erz ez g0 f0 e9 h.q.ha e8 S K
  ·rcases h.fix with N|⟨N,K,l⟩
   ·have mixZ:=uiS (by decide) J mix
    try simp only[ubq,psiSpec] at mixZ
    rcases mixZ with ⟨I,W⟩
    ·exact A3O 3 e8 S e5 rb W e7 J erz ez e6 g0 ut N e9 f0
   ·rcases h.cash67 with I|⟨I,W⟩
    ·exact yk 6 N I
    ·have mixZ:=uiS (by decide) J mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨F,U⟩
     ·exact A3W 1 e5 e7 W h.pay.floor av ezr J erz g1 e6 g0 f0 e9 e8 S U
  ·have mixZ:=ums (by decide) J mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨N,K,l⟩|⟨N,K,l⟩|⟨N,K⟩;exact A3O 4 e8 S e5 g4 g3 l e7 J kwz uk kz ez h.q.he.2 e6 g2;exact A3O 5 K S e5 g4 g3 l e7 J kwz uk kz ez h.q.he.2 e6 g2;obtain I|I:=h.byR74 7;exact Zai 6 f0 N kwz ez I;exact A3O 6 uv e8 S e5 ut g3 K N e7 I uk kz e6 ez g2
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.he.2
  have e6:=h.bi
  have e7:=h.cz
  have e8:=h.q.hL
  have e9:=h.so
  have f0:=h.pay.pos
  have g0:=h.q.hi
  have g1:=h.pay.pole.1
  have g2:=h.q.hv.2
  have g3:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨J,S⟩|⟨J,S⟩|⟨J,S,b8⟩|⟨J,S,b8⟩|⟨J,S⟩;rcases ucN mix hp with ⟨N,K⟩|⟨N,K,l⟩|⟨N,K,l⟩|⟨N,K⟩;rcases hf with I|I;exact A3W 2 e7 S cm g1 f0 K e8 e9 e6 I uv h.q.hK g2 g0 hg e5;exact A3Z 1 e9 S K J I e8 e5 e6 g0 av g3 h.q.ha e7 f0 g1 cm hg;rcases hf with I|I;exact A3W 3 e9 S J e8 e6 I ie e5 e7 f0 ut uv um cm hg l;exact A3Z 2 e9 S J I e8 e5 e6 g0 av g3 h.q.ha e7 f0 g1 cm hg l;exact A3r 0 J N;exact A3r 1 J N;rcases h.far1 hg more J with N|N;rcases ucN mix hp with ⟨I,W⟩|⟨I,W,a3⟩|⟨I,W,a3⟩|⟨I,W⟩;exact A3r 2 J I;rcases hf with F|F;exact A3W 4 e9 J e8 e6 F ie e5 e7 f0 ut uv um cm hg S a3;exact A3Z 3 e9 J F e8 e5 e6 g0 av g3 h.q.ha e7 f0 g1 cm hg S a3;exact A3r 3 J I;exact A3r 4 J I;rcases hf with I|I;rcases h.bucket hg with F|⟨F,U⟩|⟨F,U⟩|⟨F,U⟩;exact A3k 0 N F;rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;exact A3r 2 J D;exact A3W 5 e9 J e8 e5 e6 I g2 e7 f0 ut uv um S U N a2;exact A3r 3 J D;exact A3r 4 J D;rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;exact A3r 2 J D;exact A3W 6 e9 J e8 e5 e6 I g2 e7 f0 ut uv um S U F a2;exact A3r 3 J D;exact A3r 4 J D;rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;exact A3r 2 J D;exact A3W 7 e9 J e8 e6 I ie e5 e7 f0 ut uv um S F U a2;exact A3r 3 J D;exact A3r 4 J D;rcases h.bucket hg with F|⟨F,U⟩|⟨F,U⟩|⟨F,U⟩;exact A3k 0 N F;rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;exact A3r 2 J D;exact A3Z 4 e9 J I e8 e5 e6 g0 av g3 h.q.ha e7 f0 g1 S U N a2;exact A3r 3 J D;exact A3r 4 J D;rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;exact A3r 2 J D;exact A3Z 5 e9 J I e8 e5 e6 g0 av g3 h.q.ha e7 f0 g1 S U F a2;exact A3r 3 J D;exact A3r 4 J D;rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;exact A3r 2 J D;exact A3Z 6 e9 J I e8 e5 e6 g0 av g3 h.q.ha e7 f0 g1 S F U a2;exact A3r 3 J D;exact A3r 4 J D;rcases ucN mix hp with ⟨N,K⟩|⟨N,K,l⟩|⟨N,K,l⟩|⟨N,K⟩;exact A3r 5 J N;exact A3r 6 J K;exact A3W 8 e9 b8 N cm gr her e5 uv g2 e6 g0 e7 f0 g1 K l;exact A3Z 7 e8 h.pay.floor cm gr b8 N hw her e5 av uv g2 e6 g0 e7 g1 K;rcases ucN mix hp with ⟨N,K⟩|⟨N,K,l⟩|⟨N,K,l⟩|⟨N,K⟩;exact A3r 7 J N;exact A3r 8 J K;exact A3r 9 J N;exact A3Z 8 e8 h.pay.floor cm gr J hw her e5 av uv g2 e6 g0 e7 g1 b8 K;rcases ucN mix hp with ⟨N,K⟩|⟨N,K,l⟩|⟨N,K,l⟩|⟨N,K⟩;exact A3r 10 J N;exact A3r 11 J K;exact A3r 12 J N;exact A3Z 9 e8 h.pay.floor cm gr J hw her e5 av uv g2 e6 g0 e7 g1 S K
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.he.2
  have e6:=h.cz
  have e7:=h.bi
  have e8:=h.pay.pos
  have e9:=h.q.hc
  have f0:=h.so
  have g0:=h.pay.pole.1
  have g1:=h.q.hi
  have g2:=h.q.hv.1
  have g4:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain V|V:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=unO (by decide) V cost mix mix (by decide) (by decide) (by decide)
   simp only[ubq,psiSpec,Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨⟨o,a0⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5,b4⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5,b4⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5⟩,mixCell,jetCell⟩
   ·rcases nu with N|N
    ·have I:=N
     obtain ⟨F,U⟩:=mixCell
     exact A3h 0 F e6 a0 e9 g0 e8 U hL N hs f0 av e7 g2 g1 hg h.q.ha e5
    ·have I:=N
     obtain ⟨F,U⟩:=mixCell
     exact A3Z 10 hk e6 a0 e9 e8 ut U hL f0 e7 N ie uv um F hg e5
   ·rcases nu with N|N
    ·have I:=N
     obtain ⟨F,U,a1,j⟩:=mixCell
     exact A3h 1 F e6 b4 e9 g0 e8 j a0 N hs f0 av e7 g2 g1 hg h.q.ha e5
    ·have I:=N
     obtain ⟨F,U,a1,j⟩:=mixCell
     exact A3Z 11 hk e6 b4 e9 e8 ut j a0 f0 e7 N ie uv um F hg e5
   ·rcases nu with N|N
    ·have I:=N
     obtain ⟨F,U,a1,j⟩:=mixCell
     exact A3h 2 F e6 b4 e9 g0 e8 j a0 N hs f0 av e7 g2 g1 hg h.q.ha e5
    ·have I:=N
     obtain ⟨F,U,a1,j⟩:=mixCell
     rcases h.cash67 with D|⟨D,B⟩
     ·obtain O|O:=h.byR74 7;exact A3Z 12 hk e6 b4 e9 e8 j a0 f0 e7 g4 N O ut D F e5 hg;exact A3W 9 e9 f0 hs O e5 e7 g1 e6 e8 g0 uv un V a0 b4 j
     ·obtain O|O:=step53 T 2
      ·obtain Q|Q:=step53 w 10;exact A3h 3 ie e6 b4 e9 B O j a0 av uv f0 e7 hk N Q F e5 hg;exact A3Z 13 e6 b4 e9 D e8 j a0 f0 hk N ie F g2 Q hg um e5
      ·obtain Q|Q:=step53 w 10
       ·rcases h.vCases with s|⟨s,c3,d8,d9,d2,e0⟩
        ·exact A3h 4 e9 B e5 e7 hk N g4 e6 e8 av um hg a0 b4 F j Q s
        ·have vr:=hv s
         exact A3k 1 O d2
       ·exact A3W 10 e6 b4 e9 O e8 j a0 f0 hk hs V ie um Q g2 e5
   ·rcases nu with N|N
    ·have I:=N
     obtain ⟨F,U,a1⟩:=mixCell
     exact A3h 5 e9 f0 lmu N av hs rv ue e5 e7 g1 e6 e8 g0 un V a5 a1
    ·have I:=N
     obtain ⟨F,U,a1⟩:=mixCell
     rcases h.vCases with D|⟨D,B,a2,a6,c4,c0⟩
     ·obtain O|O:=step53 w 0;exact A3h 6 h.oddLimit yn e7 ue re hk e9 e6 e8 g0 un V o a5 a1 D O;rcases h.uCases with Q|⟨Q,b3,b9,c1,d1⟩;obtain s|s:=step53 i 0;rcases uca nuq with a7|⟨a7,c9⟩;exact A3Z 14 e9 e5 f0 e7 e6 e8 g0 hs N a7 V o a5 a1 D Q s;obtain b2|b2:=step53 k 0;exact A3v 0 f0 b2 h.b0 O s g2;exact A3W 11 e6 a5 e9 g0 e8 a1 o Q hk O V e7 b2 g1 e5 D;exact A3W 12 hk e6 a5 e9 e8 g0 a1 o f0 e7 V s Q D re e5;rcases h.cash67 with s|⟨s,c3⟩;exact yk 6 b3 s;obtain a7|a7:=step53 T 7;obtain b2|b2:=h.byT74 1;exact A3Z 15 e9 c3 hk ue e5 e7 uk g4 e6 V o a5 a1 D b2 Q b9;exact A3n 1 b2 a7 Q;obtain b2|b2:=h.byT74 1;exact A3n 2 b2 a7 um;exact A3W 13 e9 hk ue e5 e7 uk g4 e6 e8 V o a5 a1 D b2 Q
     ·have vr:=hv D
      rcases uca nuq with O|⟨O,b1⟩;exact A3Z 16 e9 e5 f0 e7 hs N g4 e6 e8 g0 O V o a5 a1 D c0;obtain Q|Q:=h.byR74 0;exact A3n 3 e5 Q vr;exact A3W 14 e9 f0 hs Q e5 e7 g1 e6 e8 g0 V o a5 a1 D c0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain N|N:=nu2;rcases nu with I|I;exact A3i 0 hL e6 y cm I g0 e8 lmu2 y2 N hs f0 av e7 g2 g1 V h.q.ha e5;exact A3i 1 I e6 y cm e8 lmu g0 y2 lmu2 N hs f0 av e7 g1 h.q.ha g2 V e5;rcases nu with I|I;exact A3i 2 f0 lmu y I av hs rv y2 N ue e5 e7 g1 e6 e8 g0 un cm V;exact A3h 7 e7 uv f0 ut ue hk hs rv lmu2 y2 N I y e5 e6 e8 cm V
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.cz
  have e6:=h.q.he.2
  have e7:=h.bi
  have e8:=h.q.hL
  have e9:=h.q.hi
  have f0:=h.pay.pos
  have g0:=h.q.hv.2
  have g1:=h.q.hc
  have g2:=h.q.hv.1
  have g3:=h.q.ha
  have g4:=h.so
  have g5:=h.pay.pole.1
  have g6:=h.b0
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with V|⟨V,a4⟩|⟨V,a4⟩|⟨V,a4⟩
  ·have oneAll:=unV (by decide) (one V) (mainY V) (mainY V)
   simp only[ubq,psiSpec,Mode53.spec,ubL,ubM] at oneAll
   rcases oneAll with ⟨⟨o,a0,a5,b4⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5⟩,mixCell,jetCell⟩|⟨⟨o,a0⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5,b4⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5,_⟩,mixCell,jetCell⟩|⟨⟨o,a0⟩,mixCell,jetCell⟩
   ·exact Zaa 6 g2 g3 o high.eq g4 g0 hw g6 hg
   ·exact Zaa 13 g2 g3 o high.eq g4 g0 hw g6 hg
   ·obtain ⟨N,K,l⟩:=mixCell
    exact A3Z 17 g4 ut av la high.eq o hw g1 e6 g2 g6 e5 f0 hg a0 a5 l
   ·obtain ⟨N,K⟩:=mixCell
    rcases h.uCases with I|⟨I,W,a3,a8,b5⟩;obtain F|F:=h.byR74 13;exact Zah 13 e6 o g4 g6 high.eq F g0 g3 g2 hg;obtain D|D:=step53 i 0;exact A3Z 18 la o high.eq g1 e8 e6 g2 g3 g6 e5 f0 g5 hg a0 K I D;exact A3W 15 o e5 a0 g1 f0 g5 K e8 g4 e7 V F I g0 e6 D;exact A3Z 19 g4 o high.eq g1 e8 e6 e7 e9 g2 e5 f0 um hg a0 K W a3
   ·obtain ⟨N,K,l,a9⟩:=mixCell
    exact A3Z 20 o e5 b4 g1 ut f0 a9 av high.eq la g4 e9 a0 g6 g2 hg e6
   ·obtain ⟨N,K,l⟩:=mixCell
    rcases h.uCases with I|⟨I,W,a3,a8,b5⟩;obtain F|F:=h.byR74 10;exact Zah 22 e6 o g4 g6 high.eq F g0 g3 g2 hg;exact A3Z 21 g4 la high.eq o g1 e8 F e6 e9 g6 e5 f0 g5 hg a5 l I;exact A3Z 22 g4 o high.eq g1 e8 e6 e7 e9 g2 e5 f0 um hg a5 l W a3
   ·obtain ⟨N,K,l,_⟩:=mixCell
    rcases h.vCases with I|⟨I,W,a3,a8,b5,c8⟩;rcases h.ubv high with ⟨F,U⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j,c2⟩|⟨F,U,a1,j,c2⟩;rcases h.cash67 with D|⟨D,B⟩;exact yk 6 F D;exact A3Z 23 h.pay.floor e7 B lm o high.eq g1 e6 av g3 e5 f0 V a0 a5 l I;obtain D|D:=step53 p 53;exact A3Z 24 U j e5 a5 g1 l a0 ut F D e7 o high.eq g0 g2 e6 V;exact A3Z 25 high.w2 e7 o a1 high.eq g1 e6 g3 e5 ut V a0 a5 l I F D;exact A3Z 26 g1 e7 j o high.eq lm U e6 g3 e5 ut V a0 a5 l I F;exact A3Z 27 high.eq j o U lm g1 e7 ie g0 e5 ut V a0 a5 l I F;exact A3Z 27 high.eq j o U lm g1 e7 ie g0 e5 ut V a0 a5 l I F;exact A3c 0 high.eq h.pay.floor o high.w2 g1 e6 e7 e9 e5 g5 V a0 a5 l I W c8
   ·rcases se V o with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨N,K⟩:=mixCell
     rcases h.ubv high with ⟨I,W⟩|⟨I,W,a3,a8⟩|⟨I,W,a3,a8⟩|⟨I,W,a3,a8,b5⟩|⟨I,W,a3,a8,b5⟩;rcases h.cash67 with F|⟨F,U⟩;exact yk 6 I F;exact A3c 1 high.eq e7 U h.pay.floor o high.w2 lm av uv ie g1 e8 e6 e5 V y7 K;exact A3c 2 a3 e5 y7 g1 a8 K e8 o high.eq high.w2 e7 g0 ut I e6 V g2;exact A3c 3 high.eq high.w5 e5 y7 g1 a8 lm K e8 o high.w2 g0 e7 ut I V e6;exact A3c 4 W a3 e5 y7 g1 a8 K e8 ut I o high.eq lm ie e7 g0 V;exact A3c 5 W a3 e5 y7 g1 a8 K e8 ut I o high.eq lm e7 ie V e6
    ·rcases h.ubv high with ⟨N,K⟩|⟨N,K,l,a9⟩|⟨N,K,l,a9⟩|⟨N,K,l,a9,b6⟩|⟨N,K,l,a9,b6⟩
     ·rcases h.cash67 with I|⟨I,W⟩
      ·exact yk 6 N I
      ·obtain ⟨F,U⟩:=mixCell
       exact A3c 6 high.eq e7 W h.pay.floor ge8 high.w2 lm av uv ie g1 e8 e6 e5 V a0 U
     ·obtain ⟨I,W⟩:=mixCell
      exact A3c 7 l e5 a0 g1 a9 W e8 ge8 high.eq high.w2 e7 g0 ut N e6 V g2
     ·obtain ⟨I,W⟩:=mixCell
      exact A3c 8 high.eq high.w5 e5 a0 g1 a9 lm W e8 ge8 high.w2 ie e7 ut N V e6
     ·obtain ⟨I,W⟩:=mixCell
      exact A3c 9 K l e5 a0 g1 a9 W e8 ut N ge8 high.eq lm ie e7 g0 V
     ·obtain ⟨I,W⟩:=mixCell
      exact A3c 9 K l e5 a0 g1 a9 W e8 ut N ge8 high.eq lm ie e7 g0 V
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases h.vCases with N|⟨N,K,l,a9,b6,c5⟩
   ·rcases h.uCases with I|⟨I,W,a3,a8,b5⟩
    ·rcases hb2 V with F|⟨F,U⟩|F;exact A3c 10 g4 la F high.eq e8 e6 g2 g3 g6 e5 f0 g5 a4 V y y2 I;exact A3c 11 g4 la F high.eq e6 g2 g3 g6 e5 f0 g5 a4 V y y2 I U;rcases h.ubv high with ⟨D,B⟩|⟨D,B,a2,a6⟩|⟨D,B,a2,a6⟩|⟨D,B,a2,a6,c4⟩|⟨D,B,a2,a6,c4⟩;rcases h.cash67 with O|⟨O,b1⟩;exact yk 6 D O;obtain Q|Q:=step53 k 45;obtain s|s:=step53 r 42;exact A3w 0 lm ie g3 g0 g2 s V;obtain a7|a7:=step53 T 23;obtain b2|b2:=step53 b 0;exact A3c 12 e8 b1 lm e6 e5 high.eq a4 V y y2 N I F Q s a7 b2;exact A3c 13 e8 b1 F high.eq lm e6 e7 e5 f0 a4 V y y2 N I s b2;obtain b2|b2:=step53 b 0;exact A3c 14 e8 lm e6 e5 f0 high.eq a4 V y y2 N I F Q s a7 b2;exact A3c 15 e8 F high.eq lm e6 e7 e5 f0 a4 V y y2 N I s a7 b2;obtain s|s:=step53 T 28;obtain a7|a7:=step53 p 1;obtain b2|b2:=step53 w 85;exact A3c 16 e8 e7 b1 e9 F high.eq g3 e5 un a4 V y y2 N s a7 b2;exact A3c 17 lm e5 y a4 b1 f0 y2 e8 e7 high.eq b2 Q I e9 N V e6;obtain b2|b2:=step53 r 42;exact A3w 0 lm ie g3 g0 g2 b2 V;obtain b7|b7:=step53 T 27;obtain c6|c6:=step53 w 85;exact A3c 18 e5 y a4 b1 b7 y2 g3 e8 c6 I V e7 b2 Q e6 N e9;exact A3c 19 lm e5 y a4 b1 a7 y2 e8 e7 high.eq c6 Q I e9 N V e6;obtain c6|c6:=step53 w 85;exact A3c 20 e5 y a4 b1 s y2 g3 e8 c6 I V e7 b2 Q e6 N e9;exact A3c 21 lm e5 y a4 b7 a7 y2 e8 high.eq c6 Q I e7 e9 V e6 N;obtain a7|a7:=h.byT74 7;exact A3n 4 a7 s I;obtain b2|b2:=step53 r 42;exact A3w 0 lm ie g3 g0 g2 b2 V;exact A3c 22 e5 y a4 a7 f0 y2 e8 high.eq lm b2 Q I V e7 e9 e6 N;obtain O|O:=h.byR74 20;exact Zal 21 e6 lm O g0 g2 g3 V;obtain Q|Q:=step53 a 0;obtain s|s:=step53 k 45;obtain a7|a7:=step53 r 42;exact A3v 1 O B high.eq V g3 a7;exact A3v 2 F s high.eq Q a7 V;exact A3c 23 high.eq e5 y a4 a6 g5 y2 e8 a2 V e7 g3 e9 s I e6 N;exact A3c 24 B F a2 high.eq e8 e7 g0 e5 f0 g5 a4 V y y2 N I Q;obtain O|O:=step53 b 0;obtain Q|Q:=step53 k 45;exact A3y 0 F high.eq lm B N Q V e6;obtain s|s:=step53 p 32;obtain a7|a7:=step53 w 85;exact A3z 0 a2 a6 e6 high.eq V N F Q s a7;exact A3c 25 lm e5 y a4 a6 g5 y2 e8 high.eq a7 O Q I V e9 N e6;obtain a7|a7:=step53 r 42;exact A3x 0 high.w2 B lm e6 high.eq g3 V a7;obtain b2|b2:=step53 w 85;exact A3c 26 e5 y a4 a6 g5 y2 high.eq e8 V b2 O I a7 Q N e9 e6;exact A3c 27 lm e5 y a4 s g5 y2 e8 high.eq b2 Q O I V e9 e6 N;exact A3s 0 B N e7 O e6;exact A3d 0 high.eq a6 F B lm e8 e7 ie g0 e5 g5 a4 V y y2 N I;exact A3d 0 high.eq a6 F B lm e8 e7 ie g0 e5 g5 a4 V y y2 N I
    ·rcases hb2 V with F|⟨F,U⟩|F;exact A3d 1 g4 F high.eq e8 e6 e7 e9 g2 e5 f0 um a4 V y y2 W a3;exact A3d 2 g4 F high.eq e6 e7 e9 g2 e5 f0 um a4 V y y2 W a3 U;rcases h.fix with D|⟨D,B,a2⟩;exact yk 6 W D;rcases h.cash67 with O|⟨O,b1⟩;exact yk 6 W O;obtain Q|Q:=h.byT74 5;obtain s|s:=h.byR74 21;exact A3w 1 lm s e6 g0 g2 V a3;exact A3d 3 f0 e5 y a4 b1 Q y2 e8 high.eq F high.w5 s e7 e9 um N V;obtain s|s:=h.byR74 21;exact A3w 1 lm s e6 g0 g2 V a3;exact A3W 16 e8 F high.w5 s e6 e7 e9 e5 f0 Q um a4 V y y2 N
   ·rcases hb2 V with I|⟨I,W⟩|I;exact A3d 4 g4 I high.eq e8 e6 e7 e9 e5 f0 g5 a4 V y y2 N K c5;exact A3d 5 g4 I high.eq e6 e7 e9 e5 f0 g5 a4 V y y2 N K c5 W;exact A3d 6 high.eq h.pay.floor I high.w2 e8 e6 e7 e9 e5 g5 a4 V y y2 N K c5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 V with N|⟨N,K,l⟩|N;exact A3d 7 N e5 a4 y ut f0 y2 av high.eq la g4 e9 e8 g6 g2 V e6;exact A3d 8 g4 ut av la N high.eq lm e6 e9 g6 e5 f0 a4 V y y2 K;exact A3d 9 high.w2 e5 a4 y ut h.pay.floor y2 e8 N high.eq lm av uv g0 e7 V e6
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   exact A3d 10 g4 e5 y a4 f0 ut la av high.w2 high.eq lm e7 y2 V e8 e9 e6

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
end
section
section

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
theorem uChH:MixRules62 .psi 32 ⟨30438450427,30438450427,-32104143378,7166552869,19053318788,-26219871258,-5273189846,0,1453037005,40000000120,689006442,990446953,-10741994980,10,1165195095,0,0⟩ 1013535800:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.hc
  have e6:=h.q.hL
  have e7:=h.cz
  have e8:=h.q.hr
  have e9:=h.q.hv.1
  have f0:=h.q.he.1
  have g0:=h.q.hv.2
  have g1:=h.pay.pole.1
  have g2:=h.q.hi
  have g3:=h.pay.pos
  have g4:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨J,S,b8,c7⟩|⟨J,S⟩|⟨J,S⟩|⟨J,S⟩|⟨J,S⟩
  ·have mixZ:=uo5 (by decide) J mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨N,K,l,a9⟩|⟨N,K,l,a9,b6⟩;exact A3N 0 h.q.hs e7 g3 a9 S g1 e5 J erz ezr ue un g2;exact A3N 1 h.q.hs a9 g3 b6 S g1 e5 J erz ezr ue un g2
  ·have mixZ:=ukU (by decide) J mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨N,K⟩|⟨N,K,l⟩
   ·rcases h.noGPay with I|⟨I,W⟩|I
    ·rcases h.ucJ with ⟨F,U⟩|⟨F,U⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩
     ·rcases h.cash67 with D|⟨D,B⟩;exact yk 6 F D;exact A3O 7 I e7 B g3 K h.q.ha e6 e5 J ezr erz e8 f0 e9
     ·exact A3O 8 J I e7 K g3 e6 e5 ut F ez U h.limit g0 e9
     ·rcases h.ucM with D|D|D|D|⟨D,B⟩|D|D|D;exact yk 6 D F;exact gk 0 U D;exact A3O 9 e5 e6 j J erz f0 g0 e9 e8 e7 ut K F D;exact A3O 10 e5 e6 D J erz f0 h.limit g0 e9 e8 e7 ut K F;exact A3O 11 e5 e6 B J erz f0 h.limit g0 e9 e8 e7 ut K F;exact A3O 12 e5 e6 D J a1 erz f0 g0 e9 e8 e7 ut K F;exact A3O 13 e7 D K e6 e5 h.limit ut F J erz e8 g0 f0 e9;exact A3O 14 e7 D K h.limit e6 e5 ut F J erz e8 g0 f0 e9
     ·rcases h.zero66 with D|D|D|D;exact yk 6 D F;exact gk 0 U D;rcases h.ufO F U with ⟨O,alignedPay⟩|⟨⟨O,b1⟩,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩;rcases alignedPay with Q|Q;exact A3O 15 erz j I J e5 e6 ezr e8 e7 g1 un K D Q;exact A3O 10 e5 e6 Q J erz f0 h.limit g0 e9 e8 e7 ut K F;rcases alignedPay with Q|⟨Q,b3⟩;exact A3O 15 erz j I J e5 e6 ezr e8 e7 g1 un K D Q;exact A3O 11 e5 e6 b3 J erz f0 h.limit g0 e9 e8 e7 ut K F;exact A3O 16 j O e5 e6 J erz f0 g0 e9 e8 e7 ut K F;rcases alignedPay with Q|Q;exact A3O 15 erz j I J e5 e6 ezr e8 e7 g1 un K D Q;exact A3O 13 e7 Q K e6 e5 h.limit ut F J erz e8 g0 f0 e9;rcases alignedPay with Q|Q;exact A3O 15 erz j I J e5 e6 ezr e8 e7 g1 un K D Q;exact A3O 14 e7 Q K h.limit e6 e5 ut F J erz e8 g0 f0 e9;exact A3O 17 erz I e7 j K e6 e5 ez g0 ut F J a1 D
     ·exact A3O 18 e5 e6 j J a1 erz ez f0 e9 e8 e7 ut K F
     ·rcases h.ufO F U with ⟨D,alignedPay⟩|⟨⟨D,B⟩,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩;rcases alignedPay with O|O;exact A3O 19 D e7 j I K J g1 e6 e5 ezr re O un e8;exact A3O 10 e5 e6 O J erz f0 h.limit g0 e9 e8 e7 ut K F;rcases alignedPay with O|⟨O,b1⟩;exact A3O 20 D e7 j I K g1 J e6 e5 ezr re O un e8;exact A3O 21 O e7 b1 K e6 e5 ut F J erz h.limit g0 e9 e8;exact A3O 22 j D e5 e6 erz J hz.hw g0 e9 e8 e7 ut K F;rcases alignedPay with O|O;exact A3O 23 D e7 j I K g1 J e6 e5 ezr re O un e8;exact A3O 24 e7 O K e6 e5 h.limit J erz hz.hw g0 e9 ut F e8;rcases alignedPay with O|O;exact A3O 25 D e7 j I K g1 e6 J e5 ezr re un O e8;exact A3O 26 e7 O K h.limit e6 e5 J erz hz.hw g0 e9 ut F e8
     ·rcases h.zero66 with D|D|D|D
      ·exact yk 6 D F
      ·exact gk 0 U D
      ·rcases h.vCases with O|⟨O,b1,d0,d3,d4,e1⟩
       ·rcases h.ufO F U with ⟨Q,alignedPay⟩|⟨⟨Q,b3⟩,alignedPay⟩|⟨Q,alignedPay⟩|⟨Q,alignedPay⟩|⟨Q,alignedPay⟩;rcases alignedPay with s|s;exact A3O 27 I e7 j K J erz e6 e5 ut F s O D e8;exact A3Q 0 e5 e6 s h.limit J erz ez f0 e9 e8 e7 ut K F;rcases alignedPay with s|⟨s,c3⟩;exact A3O 27 I e7 j K J erz e6 e5 ut F s O D e8;exact A3Q 1 e7 c3 K e6 e5 h.limit ut F J erz ez e8 e9 f0;exact A3Q 2 j e7 Q K e6 e5 ut F J erz ez e8 e9 f0;rcases alignedPay with s|s;exact A3O 27 I e7 j K J erz e6 e5 ut F s O D e8;exact A3Q 3 e7 s K e6 e5 h.limit ut F J erz ez e8 e9 f0;rcases alignedPay with s|s;exact A3O 27 I e7 j K J erz e6 e5 ut F s O D e8;exact A3Q 4 e7 s K h.limit e6 e5 ut F J erz ez e8 f0 e9
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv O
        exact A3x 1 f0 I g0 J a1 O vr vw
      ·exact A3Q 5 erz I e7 j K ez g0 e6 e5 J a1 D ut F
    ·rcases h.cash67 with F|⟨F,U⟩;exact yk 6 I F;exact A3Q 6 g3 e7 U h.pay.floor K h.q.ha e6 e5 J ezr erz e8 f0 e9
    ·rcases h.ucJ with ⟨F,U⟩|⟨F,U⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩|⟨F,U,a1,j⟩;rcases h.cash67 with D|⟨D,B⟩;exact yk 6 F D;exact A3Q 7 az e7 B I K e6 av ezr e5 J erz ez f0 e9;exact A3Q 8 J I U e5 e6 h.limit ezr ez g2 e7 g1 uv un K;rcases h.ucM with D|D|D|D|⟨D,B⟩|D|D|D;exact yk 6 D F;exact gk 0 U D;exact A3O 9 e5 e6 j J erz f0 g0 e9 e8 e7 ut K F D;exact A3O 10 e5 e6 D J erz f0 h.limit g0 e9 e8 e7 ut K F;exact A3O 11 e5 e6 B J erz f0 h.limit g0 e9 e8 e7 ut K F;exact A3O 12 e5 e6 D J a1 erz f0 g0 e9 e8 e7 ut K F;exact A3O 13 e7 D K e6 e5 h.limit ut F J erz e8 g0 f0 e9;exact A3O 14 e7 D K h.limit e6 e5 ut F J erz e8 g0 f0 e9;rcases h.zero66 with D|D|D|D;exact yk 6 D F;exact gk 0 U D;rcases h.ufO F U with ⟨O,alignedPay⟩|⟨⟨O,b1⟩,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩|⟨O,alignedPay⟩;rcases alignedPay with Q|Q;exact A3Q 9 erz O j hz.hw J e5 e6 f0 e8 e7 ut K F Q;exact A3O 10 e5 e6 Q J erz f0 h.limit g0 e9 e8 e7 ut K F;rcases alignedPay with Q|⟨Q,b3⟩;exact A3Q 10 j b1 erz J e5 e6 ezr e8 e7 ut K F D Q;exact A3O 11 e5 e6 b3 J erz f0 h.limit g0 e9 e8 e7 ut K F;exact A3O 16 j O e5 e6 J erz f0 g0 e9 e8 e7 ut K F;rcases alignedPay with Q|Q;exact A3Q 11 O e7 j K J erz ezr e6 D e5 Q ut F e8;exact A3O 13 e7 Q K e6 e5 h.limit ut F J erz e8 g0 f0 e9;rcases alignedPay with Q|Q;exact A3Q 12 j O erz J e5 e6 ezr e8 e7 ut K F D Q;exact A3O 14 e7 Q K h.limit e6 e5 ut F J erz e8 g0 f0 e9;exact A3Q 13 e7 j K g1 e6 e5 J erz D ezr e9 g4 un g2;exact A3O 18 e5 e6 j J a1 erz ez f0 e9 e8 e7 ut K F;rcases h.ufO F U with ⟨D,alignedPay⟩|⟨⟨D,B⟩,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩;rcases alignedPay with O|O;exact A3Q 14 j e7 D K e6 e5 O ut F J erz e8 e9 f0;exact A3O 10 e5 e6 O J erz f0 h.limit g0 e9 e8 e7 ut K F;rcases alignedPay with O|⟨O,b1⟩;exact A3Q 15 D B erz J e5 e6 ezr f0 e8 e7 ut K F O;exact A3Q 16 O e7 b1 K e6 J erz ez h.limit f0 e5 ut F e8;exact A3O 22 j D e5 e6 erz J hz.hw g0 e9 e8 e7 ut K F;rcases alignedPay with O|O;exact A3Q 17 j D erz J e5 e6 ezr re e8 e7 ut K F O;exact A3O 24 e7 O K e6 e5 h.limit J erz hz.hw g0 e9 ut F e8;rcases alignedPay with O|O;exact A3Q 18 j D erz J e5 e6 ezr re e8 e7 ut K F O;exact A3O 26 e7 O K h.limit e6 e5 J erz hz.hw g0 e9 ut F e8;rcases h.ufO F U with ⟨D,alignedPay⟩|⟨⟨D,B⟩,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩|⟨D,alignedPay⟩;rcases alignedPay with O|O;exact A3Q 19 j e7 D K e6 e5 J O ut F erz e8 e9 f0;exact A3O 10 e5 e6 O J erz f0 h.limit g0 e9 e8 e7 ut K F;rcases alignedPay with O|⟨O,b1⟩;exact A3Q 20 j B erz J e5 e6 ezr re e8 e7 ut K F O;exact A3O 11 e5 e6 b1 J erz f0 h.limit g0 e9 e8 e7 ut K F;exact A3Q 21 j e7 D K e6 e5 J erz hz.hw g0 e9 ut F e8;rcases alignedPay with O|O;exact A3Q 22 j D erz J e5 e6 ezr re e8 e7 ut K F O;exact A3O 24 e7 O K e6 e5 h.limit J erz hz.hw g0 e9 ut F e8;rcases alignedPay with O|O;exact A3Q 23 j D erz J e5 e6 ezr re e8 e7 ut K F O;exact A3O 14 e7 O K h.limit e6 e5 ut F J erz e8 g0 f0 e9
   ·exact A3Q 24 h.pay.floor erz J e5 e6 ezr e9 re e8 h.q.ha g3 g1 K l
  ·have mixZ:=uih (by decide) J mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨N,K⟩
   ·rcases h.fix with I|⟨I,W,a3⟩;rcases h.noGPay with F|⟨F,U⟩|F;exact A3Q 25 F e7 K g3 e6 e5 ut I az J erz f0 g0 e9;exact yk 6 F I;rcases h.ucJ with ⟨D,B⟩|⟨D,B⟩|⟨D,B,a2,a6⟩|⟨D,B,a2,a6⟩|⟨D,B,a2,a6⟩|⟨D,B,a2,a6⟩|⟨D,B,a2,a6⟩;exact yk 6 D I;exact A3Q 26 J F B e5 e6 h.limit ezr ez g2 e7 g1 uv un K;exact A3Q 27 e5 e6 a6 J erz f0 h.limit g0 e9 e8 e7 ut K I;exact A3R 0 e5 e6 a6 h.limit J erz ezr g4 g2 e9 e7 g1 un K;exact A3R 1 e5 e6 a6 J a2 erz ez g0 e9 e8 e7 ut K I;exact A3R 2 F a6 h.limit J erz ezr ez e5 e6 g2 e7 g1 un K;exact A3R 3 F a6 J e5 e6 h.limit ezr ez g2 e7 g1 uv un K;rcases h.cash67 with F|⟨F,U⟩;exact yk 6 I F;exact A3R 4 e5 e6 U h.pay.floor av ezr J erz f0 g0 e9 e8 e7 K
  ·rcases h.fix with N|⟨N,K,l⟩
   ·have mixZ:=uiS (by decide) J mix
    try simp only[ubq,psiSpec] at mixZ
    rcases mixZ with ⟨I,W⟩
    ·exact A3N 2 re rb erz J hz.hw e5 e6 g0 e9 e7 ut N W
   ·rcases h.cash67 with I|⟨I,W⟩
    ·exact yk 6 N I
    ·have mixZ:=uiS (by decide) J mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨F,U⟩
     ·exact A3R 5 erz W h.pay.floor J hz.hw ez ezr e5 e6 e9 h.q.ha e7 un U
  ·have mixZ:=ums (by decide) J mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨N,K,l⟩|⟨N,K,l⟩|⟨N,K⟩
   ·exact A3N 3 uv ut uk ez kz J kwz e5 e6 g2 e7 g3 l
   ·exact A3N 4 uv ut uk ez kz J kwz e5 e6 g2 g3 K l
   ·rcases h.vCases with I|⟨I,W,a3,a8,b5,c8⟩
    ·obtain F|F:=h.byR74 7;exact Zai 6 e9 N kwz ez F;rcases h.uCases with D|⟨D,B,a2,a6,c4⟩;obtain O|O:=ubV hb0 (by decide) (-3);exact A3N 5 h.so K O kwz e5 e6 g4 g2 h.b0 e7 g3 g1 I D;rcases h.ucJ with ⟨Q,b3⟩|⟨Q,b3⟩|⟨Q,b3,b9,c1⟩|⟨Q,b3,b9,c1⟩|⟨Q,b3,b9,c1⟩|⟨Q,b3,b9,c1⟩|⟨Q,b3,b9,c1⟩;exact A3N 6 O e7 Q K g3 h.so e6 e5 h.b0 F g4 D I g2;obtain s|s:=ubS (ubj a) (by decide) 0;exact A3W 17 ay O e6 e5 s g3 K e7 b3 g1 D h.so g2 F I h.b0;obtain a7|a7:=step53 w 0;exact A3N 7 e5 e6 K F O h.q.hK g2 e7 g3 g1 I D a7;exact A3N 8 e7 K g1 g3 e6 e5 N D h.so ez h.b0 a7 e9 g4;exact A3R 6 N K b9 b3 h.so e5 e6 g4 g2 h.b0 e7 g3 g1 I D;exact A3R 7 N K b9 c1 b3 h.so e5 e6 g4 g2 h.b0 e7 g1 I D;exact A3R 6 N K b9 b3 h.so e5 e6 g4 g2 h.b0 e7 g3 g1 I D;exact A3R 8 N K c1 b9 b3 h.so e5 e6 ez g4 h.b0 e7 g1 I D;exact A3R 9 N K c1 b9 b3 h.so e5 e6 ez g4 e9 h.b0 e7 g1 D;rcases h.fix with O|⟨O,b1,d0⟩;exact yk 6 B O;rcases h.cash67 with Q|⟨Q,b3⟩;exact yk 6 B Q;exact A3R 10 e7 b3 g3 K a2 N e6 e5 uk D F g2 g4 I
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv I
     exact A3N 9 e5 e6 K N kwz kz g2 e7 g3 g1 I c8 ve
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.hi
  have e6:=h.cz
  have e7:=h.q.hL
  have e8:=h.b0
  have e9:=h.pay.pos
  have f0:=h.so
  have g0:=h.q.he.1
  have g1:=h.q.hv.1
  have g3:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨J,S⟩|⟨J,S⟩|⟨J,S,b8⟩|⟨J,S,b8⟩|⟨J,S⟩;rcases ucN mix hp with ⟨N,K⟩|⟨N,K,l⟩|⟨N,K,l⟩|⟨N,K⟩;rcases hf with I|I;exact A3R 11 e6 K ut e9 cm f0 e8 e7 uk uv I ie h.q.hv.2 hg e5;exact A3W 18 J e6 e9 K cm g3 e7 I f0 av g1 h.q.ha hg e8 e5 g0;rcases hf with I|I;exact A3R 12 f0 J e7 ie I e5 e8 e6 e9 ut uv um cm hg l;exact A3W 19 J e6 e9 l cm g3 e7 I f0 av g1 h.q.ha hg e8 e5 g0;exact A3r 0 J N;exact A3r 1 J N;rcases h.far1 hg more J with N|N;rcases ucN mix hp with ⟨I,W⟩|⟨I,W,a3⟩|⟨I,W,a3⟩|⟨I,W⟩;exact A3r 2 J I;rcases hf with F|F;exact A3R 13 f0 J e7 ie F e5 e8 e6 e9 ut uv um cm hg a3;exact A3W 20 J e6 e9 a3 cm g3 e7 F f0 av g1 h.q.ha hg e8 e5 g0;exact A3r 3 J I;exact A3r 4 J I;rcases hf with I|I;rcases h.bucket hg with F|⟨F,U⟩|⟨F,U⟩|⟨F,U⟩;exact A3k 0 N F;rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;exact A3r 2 J D;exact A3R 14 f0 J e7 ie I e5 e8 e6 e9 ut uv um U N a2;exact A3r 3 J D;exact A3r 4 J D;rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;exact A3r 2 J D;exact A3R 15 f0 J e7 ie I e5 e8 e6 e9 ut uv um U F a2;exact A3r 3 J D;exact A3r 4 J D;rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;exact A3r 2 J D;exact A3R 16 f0 J e7 ie I e5 e8 e6 e9 ut uv um F U a2;exact A3r 3 J D;exact A3r 4 J D;rcases h.bucket hg with F|⟨F,U⟩|⟨F,U⟩|⟨F,U⟩;exact A3k 0 N F;rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;exact A3r 2 J D;exact A3W 21 J e6 e9 a2 U g3 e7 I f0 av g1 h.q.ha N e8 e5 g0;exact A3r 3 J D;exact A3r 4 J D;rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;exact A3r 2 J D;exact A3W 22 J e6 U a2 g3 e9 e7 f0 I av g1 e8 h.q.ha e5 F g0;exact A3r 3 J D;exact A3r 4 J D;rcases ucN mix hp with ⟨D,B⟩|⟨D,B,a2⟩|⟨D,B,a2⟩|⟨D,B⟩;exact A3r 2 J D;exact A3W 23 J e6 e9 a2 U g3 e7 I f0 av g1 h.q.ha F e8 e5 g0;exact A3r 3 J D;exact A3r 4 J D;rcases ucN mix hp with ⟨N,K⟩|⟨N,K,l⟩|⟨N,K,l⟩|⟨N,K⟩;exact A3r 5 J N;exact A3r 6 J K;exact A3R 17 ef J ie e5 e8 e6 e9 ut um cm her gr hg K l;exact A3W 24 e7 h.pay.floor ut av uv cm ie gr N hw her h.q.he.2 e5 e6 K;rcases ucN mix hp with ⟨N,K⟩|⟨N,K,l⟩|⟨N,K,l⟩|⟨N,K⟩;exact A3r 7 J N;exact A3r 8 J K;exact A3r 9 J N;exact A3W 25 e7 h.pay.floor ut av uv cm ie gr J hw her h.q.he.2 e5 e6 K;rcases ucN mix hp with ⟨N,K⟩|⟨N,K,l⟩|⟨N,K,l⟩|⟨N,K⟩;exact A3r 10 J N;exact A3r 11 J K;exact A3r 12 J N;exact A3W 26 e7 h.pay.floor ut av uv cm ie gr J hw her h.q.he.2 e5 e6 K
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.q.hi
  have e9:=h.pay.pos
  have f0:=h.q.hc
  have g0:=h.q.he.1
  have g1:=h.pay.pole.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain V|V:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=unO (by decide) V cost mix mix (by decide) (by decide) (by decide)
   simp only[ubq,psiSpec,Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨⟨o,a0⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5,b4⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5,b4⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5⟩,mixCell,jetCell⟩
   ·rcases nu with N|N
    ·have I:=N
     obtain ⟨F,U⟩:=mixCell
     exact A3d 11 N h.cz e9 U hL g1 hs h.so f0 F av h.q.hv.1 h.b0 h.q.ha hg e5 g0
    ·have I:=N
     obtain ⟨F,U⟩:=mixCell
     exact A3W 27 f0 h.so ie hs N e5 h.b0 h.cz e9 ut uv um hg hL F U
   ·rcases nu with N|N
    ·have I:=N
     obtain ⟨F,U,a1,j⟩:=mixCell
     exact A3d 12 N h.cz e9 j a0 g1 hs h.so f0 F av h.q.hv.1 h.b0 h.q.ha hg e5 g0
    ·have I:=N
     obtain ⟨F,U,a1,j⟩:=mixCell
     exact A3X 0 f0 h.so ie hs N e5 h.b0 h.cz e9 ut uv um hg a0 F j
   ·rcases nu with N|N
    ·have I:=N
     obtain ⟨F,U,a1,j⟩:=mixCell
     exact A3d 13 N h.cz e9 j a0 g1 hs h.so f0 F av h.q.hv.1 h.b0 h.q.ha hg e5 g0
    ·have I:=N
     obtain ⟨F,U,a1,j⟩:=mixCell
     exact A3X 1 f0 h.so ie hs N e5 h.b0 h.cz e9 ut uv um hg a0 F j
   ·rcases nu with N|N
    ·have I:=N
     obtain ⟨F,U,a1⟩:=mixCell
     exact A3d 14 h.cz a1 g1 e9 lmu N V h.so hs f0 av rv h.b0 ue un e5 g0
    ·have I:=N
     obtain ⟨F,U,a1⟩:=mixCell
     exact A3R 18 f0 h.so ue hs ie g0 e5 h.q.hr h.b0 h.cz e9 g1 V o a1
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain N|N:=nu2;exact A3d 15 lmu2 h.cz hL e9 y2 cm g1 N hs h.so av h.q.hv.1 h.b0 h.q.ha V e5 g0;exact A3X 2 h.so ur hs lmu2 y2 N rv ie g0 e5 h.b0 h.cz e9 g1 cm V
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have e5:=h.cz
  have e6:=h.q.hc
  have e7:=h.q.hv.1
  have e8:=h.q.hi
  have e9:=h.q.he.1
  have f0:=h.q.hL
  have g0:=h.b0
  have g1:=h.so
  have g2:=h.pay.pos
  have g3:=h.pay.pole.1
  have g4:=h.q.ha
  have g5:=h.q.he.2
  have g6:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with V|⟨V,a4⟩|⟨V,a4⟩|⟨V,a4⟩
  ·have oneAll:=unV (by decide) (one V) (mainY V) (mainY V)
   simp only[ubq,psiSpec,Mode53.spec,ubL,ubM] at oneAll
   rcases oneAll with ⟨⟨o,a0,a5,b4⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5⟩,mixCell,jetCell⟩|⟨⟨o,a0⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5,b4⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5⟩,mixCell,jetCell⟩|⟨⟨o,a0,a5,_⟩,mixCell,jetCell⟩|⟨⟨o,a0⟩,mixCell,jetCell⟩
   ·exact Zaa 6 e7 g4 o high.eq g1 g6 hw g0 hg
   ·exact Zaa 13 e7 g4 o high.eq g1 g6 hw g0 hg
   ·obtain ⟨N,K,l⟩:=mixCell
    exact A3X 3 hw ie g1 o high.eq e6 av e7 g0 e5 g2 g3 un hg a0 l
   ·obtain ⟨N,K⟩:=mixCell
    obtain I|I:=h.byR74 14;obtain F|F:=step53 r 28;exact A3y 1 o g1 g0 high.eq g4 g6 F hg e7;rcases h.uCases with D|⟨D,B,a2,a6,c4⟩;exact A3X 4 e6 f0 la av o high.eq g4 g0 e5 g2 g3 hg K I F D;exact Zay 10 g5 o g1 g0 high.eq I g6 a2 e7 hg;rcases h.uCases with F|⟨F,U,a1,j,c2⟩;exact A3R 19 o e5 K g3 g2 g1 f0 e6 g0 F V ie I e9 e8;obtain D|D:=step53 r 30;exact A3z 1 o g1 g0 high.eq a1 ie I hg e7 D;exact A3R 20 g1 o e6 f0 e9 e8 g0 e5 g2 uv V K F U D
   ·obtain ⟨N,K,l,a9⟩:=mixCell
    exact A3X 5 g1 o e5 g2 a9 a0 la high.eq av g3 e8 e6 e7 hg g0 e9
   ·obtain ⟨N,K,l⟩:=mixCell
    obtain I|I:=step53 r 22;obtain F|F:=h.byR74 10;exact Zah 22 g5 o g1 g0 high.eq F g6 g4 e7 hg;exact A3z 2 o g1 g0 ie F high.eq g4 hg e7 I;rcases h.uCases with F|⟨F,U,a1,j,c2⟩;rcases h.vCases with D|⟨D,B,a2,a6,c4,c0⟩;obtain O|O:=h.byR74 11;exact A3R 21 o e5 l g3 g2 f0 e6 g1 g0 O D F V I e8;exact A3R 22 o e5 l g3 g2 f0 e6 g1 g0 D F V O e8 e9;obtain O|O:=h.byR74 11;exact Zal 1 g5 o a6 high.eq O B hg;exact A3X 6 e5 l h.pay.floor g3 f0 e6 o F high.eq B O ie D V e8;obtain D|D:=step53 k 21;exact A3X 7 o e5 g2 U l f0 e6 high.eq ie g1 D a1 hg um g0 e7;exact A3X 8 o e5 U l g2 high.eq f0 e6 hg a1 e9 D uv F e8
   ·obtain ⟨N,K,l,_⟩:=mixCell
    rcases h.ubv high with ⟨I,W⟩|⟨I,W,a3,a8⟩|⟨I,W,a3,a8⟩|⟨I,W,a3,a8,b5⟩|⟨I,W,a3,a8,b5⟩;rcases h.cash67 with F|⟨F,U⟩;exact yk 6 I F;obtain D|D:=h.byR74 10;exact A3X 9 e6 U o high.w2 lm D g5 av e7 g4 e5 g2 hg a0 l;rcases h.uCases with O|⟨O,b1,d0,d3,d4⟩;obtain Q|Q:=h.byT74 10;obtain s|s:=step53 p 18;obtain a7|a7:=step53 a 1;exact A30 0 s U Q un o high.eq a7 e8 D V e9;obtain b2|b2:=ubS (ubj a) (by decide) 0;exact A3n 5 ay b2 a7;obtain b7|b7:=step53 k 26;exact A33 0 lm high.w5 s U Q un high.eq o ie b7 e7 V;exact A3X 10 high.eq ie U high.w5 o e6 e8 e5 V a0 l Q O s b7;obtain a7|a7:=step53 k 26;exact A3X 11 o e5 U l Q a0 e6 high.eq O high.w5 D ie e7 a7 V;exact A3X 12 high.w2 e5 U l a0 Q e6 high.eq o D O ie V a7 e8;obtain s|s:=step53 k 26;exact A3X 13 high.w5 e5 U g2 l a0 high.eq e6 O o D ie e7 s V;rcases h.vCases with a7|⟨a7,c9,e2,e3,d5,e4⟩;obtain b2|b2:=step53 T 46;obtain b7|b7:=h.byT74 11;exact A3X 14 e5 U l b7 a0 e6 high.eq o D O a7 V e9 s e8;exact A3n 6 b7 b2 un;obtain b7|b7:=h.byT74 11;exact A3n 7 b7 b2 O;exact A3X 15 e6 h.pay.floor high.eq o D e9 e8 e5 V a0 l b7 O s a7;exact Zac 0 un Q d5;obtain Q|Q:=h.byR74 11;exact A3X 16 ie e5 U g2 l a0 e6 o lm Q high.eq V d0 uv O;exact A3X 17 e6 U h.pay.floor high.eq o high.w5 ie Q e9 e5 uv V a0 l O;obtain F|F:=h.byR74 10;obtain D|D:=step53 p 53;exact ZbP 4 g5 a8 F o W high.eq D g6 e7 V;exact A3X 18 high.w2 o a3 lm F e6 e7 g4 e5 ut hg a0 l I D;rcases h.vCases with D|⟨D,B,a2,a6,c4,c0⟩;obtain O|O:=step53 p 79;exact A3X 19 a8 F e5 l O a0 e6 ut I ie o W high.eq D V;exact A3X 20 W e5 O l a0 o e6 high.eq ut I D F V e8 e9;exact A3X 21 e5 a8 l g3 a0 e6 o c0 high.eq B F ie D V e8;rcases h.vCases with F|⟨F,U,a1,j,c2,d6⟩;exact A3X 22 e6 a8 o high.eq lm W e8 g4 e5 ut V a0 l I F;exact Zag 9 g5 a3 high.w2 e8 U F;exact A3X 23 W e5 a8 l a0 e6 ut I o high.eq lm ie e7 e9 V;exact A3X 23 W e5 a8 l a0 e6 ut I o high.eq lm ie e7 e9 V
   ·rcases se V o with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨N,K⟩:=mixCell
     rcases h.ubv high with ⟨I,W⟩|⟨I,W,a3,a8⟩|⟨I,W,a3,a8⟩|⟨I,W,a3,a8,b5⟩|⟨I,W,a3,a8,b5⟩;rcases h.cash67 with F|⟨F,U⟩;exact yk 6 I F;exact A3X 24 high.w2 e5 U h.pay.floor K f0 o av high.eq lm e6 ie e8 e9 V;exact A3X 25 W e5 a8 K f0 e6 o high.eq high.w2 e8 ut I e9 e7 V;exact A3X 26 high.w2 a8 high.eq o high.w5 e6 f0 ie e8 e5 uv ut V K I;exact A3X 27 W e5 a8 K f0 e6 ut I o high.eq lm ie e7 e9 V;exact A3X 27 W e5 a8 K f0 e6 ut I o high.eq lm ie e7 e9 V
    ·rcases h.ubv high with ⟨N,K⟩|⟨N,K,l,a9⟩|⟨N,K,l,a9⟩|⟨N,K,l,a9,b6⟩|⟨N,K,l,a9,b6⟩
     ·rcases h.cash67 with I|⟨I,W⟩
      ·exact yk 6 N I
      ·obtain ⟨F,U⟩:=mixCell
       exact A3Y 0 high.w2 e5 W h.pay.floor U f0 ge8 av high.eq lm e6 ie e8 e9 V
     ·obtain ⟨I,W⟩:=mixCell
      exact A3Y 1 K e5 a9 W f0 e6 ge8 high.eq high.w2 e8 ut N e9 e7 V
     ·rcases h.vCases with I|⟨I,W,a3,a8,b5,c8⟩
      ·obtain ⟨F,U⟩:=mixCell
       exact A3Y 2 e6 f0 a9 ge8 high.eq lm K e8 g4 e5 ut V N I U
      ·exact Zag 9 g5 l high.w2 e8 W I
     ·obtain ⟨I,W⟩:=mixCell
      exact A3Y 3 K e5 W a9 f0 e6 ut N ge8 high.eq lm ie e7 e9 V
     ·obtain ⟨I,W⟩:=mixCell
      exact A3Y 3 K e5 W a9 f0 e6 ut N ge8 high.eq lm ie e7 e9 V
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 V with N|⟨N,K⟩|N;exact A3Y 4 g1 N e5 g2 y2 a4 la high.eq av g3 e8 f0 e7 V g0 e9;exact A3Y 5 g1 N e5 g2 K y2 a4 la high.eq av g3 e8 e7 V g0 e9;rcases h.ubv high with ⟨I,W⟩|⟨I,W,a3,a8⟩|⟨I,W,a3,a8⟩|⟨I,W,a3,a8,b5⟩|⟨I,W,a3,a8,b5⟩;rcases h.cash67 with F|⟨F,U⟩;exact yk 6 I F;exact A3Y 6 high.w2 e5 U g2 y2 f0 a4 N av high.eq lm ie e9 V e8;exact A3Y 7 W e5 a8 y2 a4 f0 N high.eq high.w2 e8 ut I e9 e7 V;exact A3Y 8 lm a8 e5 g2 y2 a4 f0 N W ut I high.w2 high.eq V e8;exact A3Y 9 W e5 a8 y2 a4 f0 ut I N high.eq lm ie e7 e9 V;exact A3Y 9 W e5 a8 y2 a4 f0 ut I N high.eq lm ie e7 e9 V
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 V with N|⟨N,K,l⟩|N;exact A3Y 10 g1 la N high.eq av f0 e9 e8 e7 g0 e5 g2 g3 a4 V y2;exact A3Y 11 g1 N high.w2 av lm e9 e8 g0 e5 g2 g3 un a4 V y2 K;exact A3Y 12 high.eq h.pay.floor N high.w2 lm av ie f0 e9 e5 g3 un a4 V y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   exact A3Y 13 g1 av la high.eq high.w2 f0 e9 e8 e7 g0 e5 g2 g3 cm a4 y2

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
end
