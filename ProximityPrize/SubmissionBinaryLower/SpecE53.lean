import ProximityPrize.SubmissionBinaryLower.PointHigh1663
import ProximityPrize.SubmissionBinaryLower.GroupOfEBook45
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 3600000
set_option maxRecDepth 5400
theorem beginE53 (book:PriceBookE45) (t:Window) (d:FifthJet.Branch) (k:FifthJet.Trial)
  (H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S:ℤ)
  (db dt back:ℤ) (dbn:0≤ db) (dtn:0≤ dt)
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hx:4*xT≤8*zDen+degY)
  (hv:V≤FifthJet.Price d zDen degY)
  (hi:low≤nLow)
  (hzz:0≤zDen)
  (hs41:2*S≤k.price42 zDen (degY-4*zDen) (8*zDen+2*degK-4*degU-4*degR))
  (h:Retained43 t d k→0≤(table t d (selected43 t)).score K degU (524288+zDen-degR) (524288+zDen) degY c Λ xT V zDen
   nThree low nOne joint S)
  (skip41:k=.skip→171966464+244*zDen+134*degY+640*nThree≤118*degK+304*degU+152*degR+640*nLow)
  (range:t.bound H) (hrange:t=.h512→H=512∨1024≤ H)
  (minY:4*zDen+2*H≤ degY)
  (caps:B6444Jet.Caps47 H zDen degY joint)
  (a0 S2:ℤ)
  (pair:a0=0∨(a0=(if H=64 then 2 else 3)∧S2≤ S-H))
  (cdv:H∣c)
  (hs256:H=256→degY=512→zDen=0 →
   2*S≤k.price42 zDen (degY-4*zDen-512) (8*zDen+2*degK-4*degU-4*degR))
  (allD:k=.psi → ∀ (a t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→a=a0 →
   Range43 t' H→(t'= -512→zDen=0)→P.V=0 →
   ValidD50 t' a (dSpec47 a) P Q→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db)
    (524288+zDen) degY c Λ xT V zDen nThree low nOne joint ((14-a)*S+a*S2)+Q*back)
  (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0 →
   ValidE50 t' (specE45 k) P Q→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back) (a65:ℚ)
  (credits65:H=16→k≠.skip→ (k=.aux→ledgerA65 degR zDen degK degU degY nLow nOne nThree) ∧ (k=.psi→ledgerP65 degR zDen degK degU degY nLow nOne nThree a65)):
  Erows45 degR zDen degK degU degY nLow nOne nThree a65 ∧ (DirectCaps67 degR zDen degK degU degY nLow nOne nThree a65 ∨ H=16 ∧ k=.psi) ∨
  (PERows49 db dt back degR zDen degK degU degY nLow nOne nThree∧32≤H∧k≠.skip):=by
 have hH:16≤ H:=by
  clear * - range
  cases t<;>simp only[Window.bound] at range<;>omega
 have hzeta:4*zDen+32≤degY:=by linarith only[hH,minY]
 by_cases ks:k=.skip
 ·exact .inl ⟨(.skip (by exact_mod_cast hzeta) (by exact_mod_cast skip41 ks)),.inl (.skip (by exact_mod_cast hzeta) (by exact_mod_cast skip41 ks))⟩
 by_cases hh:H=16
 ·cases k
  ·rcases pair with hα | ⟨hα,hs2⟩
   ·have paid:=allD rfl 0 16 ⟨10883,13850,4992,9705,7258,635,1572,0,0,0,29516,64746,32357,0,41⟩ 0 (by decide) hα.symm (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE49Flat16BigR0.fee50 (by decide)
    simp only[Weight.score] at paid
    simp only[FifthJet.Trial.price42] at hs41
    rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
    ·rw[max_eq_left cut] at hs41
     have am:30821943552+47064*zDen+22657*degY+118064*nThree+129428*nOne≤21766*degK+55400*degU+19968*degR+258984*nLow:=by linarith only[hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
     exact .inl ⟨(.flat16m0 (by exact_mod_cast hzeta) (by exact_mod_cast cut) (by exact_mod_cast am) ((credits65 hh ks).2 rfl)),.inr ⟨hh,rfl⟩⟩
    ·rw[max_eq_right cut] at hs41
     have am:30821943552+28696*zDen+22657*degY+118064*nThree+129428*nOne≤26358*degK+46216*degU+10784*degR+258984*nLow:=by linarith only[hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
     exact .inl ⟨(.flat16m1 (by exact_mod_cast hzeta) (by exact_mod_cast cut) (by exact_mod_cast am) ((credits65 hh ks).2 rfl)),.inr ⟨hh,rfl⟩⟩
   ·rcases caps.level16_64 hh with further | further
    ·have paid:=allD rfl 3 16 ⟨35617,43779,23175,21120,79396,1570,2109,0,0,0,95461,100000,0,0,151⟩ 0 (by decide) (by clear * - hh hα;split at hα<;>omega) (by simpa [Range43] using hh) (fun h=> by omega) rfl validUpper16_64.fee50 (by decide)
     simp only[Weight.score] at paid
     simp only[FifthJet.Trial.price42] at hs41
     rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
     ·rw[max_eq_left cut] at hs41
      have am:46446755904+68538*zDen+147437*degY+190922*nThree≤35617*degK+87558*degU+46350*degR+200000*nLow:=by linarith only[further,hs2,hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
      exact .inl ⟨(.upper16m0 (by exact_mod_cast hzeta) (by exact_mod_cast further) (by exact_mod_cast cut) (by exact_mod_cast am)),.inr ⟨hh,rfl⟩⟩
     ·rw[max_eq_right cut] at hs41
      have am:46446755904+34714*zDen+147437*degY+190922*nThree≤44073*degK+70646*degU+29438*degR+200000*nLow:=by linarith only[further,hs2,hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
      exact .inl ⟨(.upper16m1 (by exact_mod_cast hzeta) (by exact_mod_cast further) (by exact_mod_cast cut) (by exact_mod_cast am)),.inr ⟨hh,rfl⟩⟩
    ·have paid:=allD rfl 3 16 ⟨15272,17768,10804,8839,10427,2768,803,0,0,0,39720,40000,0,3463,67⟩ 0 (by decide) (by clear * - hh hα;split at hα<;>omega) (by simpa [Range43] using hh) (fun h=> by omega) rfl validLower16_64.fee50 (by decide)
     simp only[Weight.score] at paid
     simp only[FifthJet.Trial.price42] at hs41
     rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
     ·rw[max_eq_left cut] at hs41
      have am:1970069770240+2519616*zDen+1186859*degY+7626240*nThree≤1466112*degK+3411456*degU+2074368*degR+7680000*nLow:=by linarith only[further,hs2,hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
      exact .inl ⟨(.lower16m0 (by exact_mod_cast hzeta) (by exact_mod_cast cut) (by exact_mod_cast am) ((credits65 hh ks).2 rfl)),.inr ⟨hh,rfl⟩⟩
     ·rw[max_eq_right cut] at hs41
      have am:1970069770240+1078848*zDen+1186859*degY+7626240*nThree≤1826304*degK+2691072*degU+1353984*degR+7680000*nLow:=by linarith only[further,hs2,hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
      exact .inl ⟨(.lower16m1 (by exact_mod_cast hzeta) (by exact_mod_cast cut) (by exact_mod_cast am) ((credits65 hh ks).2 rfl)),.inr ⟨hh,rfl⟩⟩
  ·have paid:=all 16 ⟨12380,12380,2893,11800,8852,6489,1012,0,0,3120,29516,64774,32357,0,520⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE49Aux16BigR0.fee50 (by decide)
   simp only[Weight.score] at paid
   simp only[FifthJet.Trial.price42] at hs41
   have am:30813519104+3696*zDen+23719*degY+118064*nThree+129428*nOne≤24760*degK+49520*degU+11572*degR+259096*nLow:=by linarith only[hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
   exact .inl ⟨(.aux16m0 (by exact_mod_cast hzeta) (by exact_mod_cast am) ((credits65 hh ks).1 rfl)),.inl (.aux16m0 (by exact_mod_cast hzeta) (by exact_mod_cast am) ((credits65 hh ks).1 rfl))⟩
  ·exact (ks rfl).elim
 have h32:32≤ H:=by
  clear * - range hh
  cases t<;>simp only[Window.bound] at range<;>omega
 exact (rowE45_of_scores book t d k H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S db dt back dbn dtn hk hc hl hx hv hi hzz hs41 h range hrange minY caps a0 S2 pair cdv hs256 allD ks hh all a65).imp (fun r=>⟨r.1,.inl r.2⟩) (fun r=>⟨r,h32,ks⟩)
def picked53:FifthJet.Trial → Mode53
 | .psi => .p
 | .aux => .a
 | .skip => .a
theorem picked53.ne (k:FifthJet.Trial):picked53 k≠.even:=by cases k<;>decide
theorem picked53.ng (k:FifthJet.Trial):picked53 k≠.g:=by cases k<;>decide
theorem picked53.nf (k:FifthJet.Trial):picked53 k≠.f:=by cases k<;>decide
theorem picked53.bare (k:FifthJet.Trial) (b:ℤ):(picked53 k).bare b=0:=by cases k<;>rfl
variable {m b ν y z:ℤ}
private theorem psiInfo53 (h:FifthJet.Trial.HigherE45 .psi m b ν y)
  (pole:m=0→0< z→min 0 b≤ y):Info psiSpecE45 m b ν y z:=by
 have x:=psiInfo h.1 pole
 exact ⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,
  fun a b=> (h.2.2.1 rfl a b).1,x.n4,x.m0,x.m1,x.m2,fun a=> (h.2.1 rfl a).2,x.m4,x.m5,
  fun a b=> ⟨(h.2.1 rfl a).1 b,rfl⟩,x.m7,x.pos,x.mn,fun a b=> (h.2.2.1 rfl a b).2⟩
private theorem auxInfo53 (h:FifthJet.Trial.HigherE45 .aux m b ν y):
  Info auxSpecE45 m b ν y z:=by
 have x:=auxInfo (z:=z) h.1
 exact ⟨x.floor,x.mult,x.plain,x.pole,x.left,x.right,x.n1,x.n2,x.n4,
  x.m0,x.m1,x.m2,x.m3,x.m4,x.m5,x.m6,x.m7,x.pos,x.mn,h.2.2.2 rfl⟩
theorem picked53.read {k:FifthJet.Trial} {H G:ℤ} (ks:k≠.skip)
  (w:FifthJet.Trial.HigherE45 k (G/H) b ν y)
  (pole:k=.psi→G/H=0→0<z→min 0 b≤ y) :
  (picked53 k).book H G z b ν y:=by
 cases k with
 | psi=>exact psiInfo53 w (pole rfl)
 | aux=>exact auxInfo53 w
 | skip=>exact (ks rfl).elim
theorem picked53.fee {k:FifthJet.Trial} {S z y Δ:ℤ} (ks:k≠.skip)
  (h:2*S≤k.price42 z (y-4*z) Δ):
  Fee53 (picked53 k) z y Δ S:=by
 cases k with
 | psi=>simp only[Fee53,picked53,FifthJet.Trial.price42] at h ⊢;exact_mod_cast h
 | aux=>simp only[Fee53,picked53,FifthJet.Trial.price42] at h ⊢;exact_mod_cast h
 | skip=>exact (ks rfl).elim
