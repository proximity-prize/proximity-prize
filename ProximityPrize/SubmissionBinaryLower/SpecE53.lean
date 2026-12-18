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
  (skip41:d≠.z→k=.skip→52428800+55*degY+208*nThree≤32*degK+108*degU+76*degR+208*nLow+8*zDen)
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
  (zscore:d=.z→(H≤32 → 0≤108*K+195*degU-14*(524288+zDen-degR)-162*(524288+zDen)-116*degY+81*c+27*Λ-355*nThree+369*low) ∧
   (64≤H → 0≤184*K+320*degU-16*(524288+zDen-degR)-276*(524288+zDen)-192*degY+138*c+46*Λ-601*nThree+630*low))
  (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0 →
   ValidE50 t' (specE45 k) P Q→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back):
  Erows45 degR zDen degK degU degY nLow nOne nThree ∨
  (PERows49 db dt back degR zDen degK degU degY nLow nOne nThree ∧ 32≤H ∧ k≠.skip):=by
 have hH:16≤ H:=by
  clear * - range
  cases t <;> simp only [Window.bound] at range <;> omega
 have hzeta:4*zDen+32≤degY:=by linarith only [hH,minY]
 by_cases ks:k=.skip
 ·by_cases z:d=.z
  ·rcases le_or_gt H 32 with small|large
   ·have amount:369100480+380*zDen+383*degY+1420*nThree≤216*degK+780*degU+56*degR+1476*nLow:=by
     linarith only [hk,hc,hl,hi,hH,(zscore z).1 small]
    exact .inl (.znew (by exact_mod_cast hzeta) (by exact_mod_cast amount))
   have high : 64≤ H:=by
    clear * - range large
    cases t <;> simp only [Window.bound] at range <;> omega
   have amount:306190080+308*zDen+315*degY+1202*nThree≤184*degK+640*degU+32*degR+1260*nLow:=by
    linarith only [hk,hc,hl,hi,high,(zscore z).2 high]
   have floor : 4*zDen+128≤ degY:=by linarith only [minY,high]
   exact .inl (.zhigh (by exact_mod_cast floor) (by exact_mod_cast amount))
  exact .inl (.skip (by exact_mod_cast hzeta) (by exact_mod_cast skip41 z ks))
 by_cases hh:H=16
 ·cases k
  ·rcases pair with hα | ⟨hα,hs2⟩
   ·have paid:=allD rfl 0 16 ⟨10883,13850,4992,9705,7258,635,1572,0,0,0,29516,64746,32357,0,41⟩ 0 (by decide) hα.symm (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE49Flat16BigR0.fee50 (by decide)
    simp only [Weight.score] at paid
    simp only [FifthJet.Trial.price42] at hs41
    rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
    ·rw [max_eq_left cut] at hs41
     have am:30821943552+47064*zDen+22657*degY+118064*nThree+129428*nOne≤21766*degK+55400*degU+19968*degR+258984*nLow:=by linarith only [hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
     exact .inl (.flat16m0 (by exact_mod_cast hzeta) (by exact_mod_cast cut) (by exact_mod_cast am))
    ·rw [max_eq_right cut] at hs41
     have am:30821943552+28696*zDen+22657*degY+118064*nThree+129428*nOne≤26358*degK+46216*degU+10784*degR+258984*nLow:=by linarith only [hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
     exact .inl (.flat16m1 (by exact_mod_cast hzeta) (by exact_mod_cast cut) (by exact_mod_cast am))
   ·have paid:=allD rfl 3 16 ⟨11438,13363,8002,6556,6876,1912,606,0,0,0,29516,64814,32357,0,50⟩ 0 (by decide) (by clear * - hh hα;split at hα <;> omega) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE49High16BigR0.fee50 (by decide)
    simp only [Weight.score] at paid
    simp only [FifthJet.Trial.price42] at hs41
    rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
    ·rw [max_eq_left cut] at hs41
     have am:30530387200+39384*zDen+18592*degY+118064*nThree+129428*nOne≤22876*degK+53452*degU+32008*degR+259256*nLow:=by linarith only [hs2,hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
     exact .inl (.high16m0 (by exact_mod_cast hzeta) (by exact_mod_cast cut) (by exact_mod_cast am))
    ·rw [max_eq_right cut] at hs41
     have am:30530387200+16984*zDen+18592*degY+118064*nThree+129428*nOne≤28476*degK+42252*degU+20808*degR+259256*nLow:=by linarith only [hs2,hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
     exact .inl (.high16m1 (by exact_mod_cast hzeta) (by exact_mod_cast cut) (by exact_mod_cast am))
  ·have paid:=all 16 ⟨12380,12380,2893,11800,8852,6489,1012,0,0,3120,29516,64774,32357,0,520⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE49Aux16BigR0.fee50 (by decide)
   simp only [Weight.score] at paid
   simp only [FifthJet.Trial.price42] at hs41
   have am:30813519104+3696*zDen+23719*degY+118064*nThree+129428*nOne≤24760*degK+49520*degU+11572*degR+259096*nLow:=by linarith only [hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
   exact .inl (.aux16m0 (by exact_mod_cast hzeta) (by exact_mod_cast am))
  ·exact (ks rfl).elim
 have h32:32≤ H:=by
  clear * - range hh
  cases t <;> simp only [Window.bound] at range <;> omega
 exact (rowE45_of_scores book t d k H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S db dt back dbn dtn hk hc hl hx hv hi hzz hs41 h skip41 range hrange minY caps a0 S2 pair cdv hs256 allD zscore all).imp_right (fun r=>⟨r,h32,ks⟩)
def picked53 : FifthJet.Trial → Mode53
 | .psi => .p
 | .aux => .a
 | .skip => .a
theorem picked53.ne (k:FifthJet.Trial):picked53 k≠.even:=by cases k <;> decide
theorem picked53.ng (k:FifthJet.Trial):picked53 k≠.g:=by cases k <;> decide
theorem picked53.nf (k:FifthJet.Trial):picked53 k≠.f:=by cases k <;> decide
theorem picked53.bare (k:FifthJet.Trial) (b:ℤ):(picked53 k).bare b=0:=by cases k <;> rfl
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
 | psi=>simp only [Fee53,picked53,FifthJet.Trial.price42] at h ⊢;exact_mod_cast h
 | aux=>simp only [Fee53,picked53,FifthJet.Trial.price42] at h ⊢;exact_mod_cast h
 | skip=>exact (ks rfl).elim
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
