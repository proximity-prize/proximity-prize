import ProximityPrize.SubmissionBinaryLower.GroupOfEBook45
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
section
set_option maxHeartbeats 3600000
set_option maxRecDepth 5000
open Point39
theorem Point39.validHigh16Price63:ValidED47 16 3 (dSpec47 3) ⟨244,284,164,148,144,36,16,0,0,0,656,874,190,0,1⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  norm_num[ZeroED47,oneED47] at cost
  clear hsp
  have zlo:16≤H:=by clear * - range;omega
  have vre:e+2*v≤r:=by clear * - hr hp he hv hv3 hi;by_cases h:v=1<;>omega
  have vrw:e+2*v-i≤r-w:=by clear * - hi hv hw hv3 gap he;by_cases h:v=1<;>omega
  have vk:2*v-i≤K:=by clear * - hi hK hv hv1 hv3;omega
  have vw:v-i≤K+w:=by
   clear * - hi hK hn hv hv3 vk
   by_cases vv:v=1
   ·have:=hv3 vv
    by_cases neg:w<0
    ·have:=(hv3 vv).2.2.2 neg
     omega
    omega
   omega
  have vi0:i+v+e≤1:=by
   clear * - hi hv hv3 src he
   by_cases vv:v=1
   ·have:=hv3 vv;omega
   by_cases ii:i=1
   ·have:=src ii;omega
   omega
  have pos:244*(K-r+w)≤244*K+284*r-164*w-144*e-656*v+874*i-190*b:=by
   linarith
  have neg: -284*(K-r+w)-144≤244*K+284*r-164*w-144*e-656*v+874*i-190*b:=by
   linarith
  have negE:(K-r+w)%2=0 → -284*(K-r+w)≤244*K+284*r-164*w-144*e-656*v+874*i-190*b:=by
   intro tm
   have hk:e+2*v-i≤K:=by
    clear * - vk tm hi hv hp he so b0 hn hv3 src
    by_cases h:v=1
    ·have:=hv3 h;omega
    by_cases h:i=1
    ·have:=src h;omega
    omega
   have hu:e+2*v≤K+w:=by
    clear * - tm hp he vw vi0 hi hv
    omega
   linarith
  rcases cost with h|h|h|h|h|h
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·linarith
  ·linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·have bg:=negE (by clear * - h mod16;omega)
   linarith
  ·by_cases eq:4*(K-r+w)= -2*H
   ·have bg:=negE (by clear * - eq mod16;omega)
    linarith
   have more:4*(K-r+w)≤ -2*H-4:=by clear * - h eq mod16;omega
   linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hw hcase parity hfar hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  norm_num[FarED47] at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:16≤H:=by clear * - range;omega
  have hiH:H≤16:=by clear * - range;omega
  rcases hY with hY|hY
  ·have hq:=hfar (by clear * - hH hY;omega)
   rcases hq with xf|xf<;>rcases hcase with h|h <;>
    linarith
  rcases hcase with h|h
  ·linarith
  ·rcases parity with pa|pa|pa<;>linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Near,dSpec47] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  clear qn50
  have lo:16≤H:=by clear * - range;omega
  have hiH:H≤16:=by clear * - range;omega
  have hf:0≤244*K+284*r-164*w-144*e-656*v+874*i-190*b:=by
   clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
   by_cases sm:r≤1
   ·by_cases rr:r=1
    ·have:=hw1 rr
     omega
    omega
   by_cases odd:e=1
   ·have ge:3≤ r:=by omega
    linarith
   have even:e=0:=by omega
   linarith
  rcases hG with h|h|h
  ·have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   ·rcases hM with hm|hm<;>linarith
   ·rcases hM with hm|hm<;>linarith
   ·have wr:3*w≤2*r+3*i-4*v-b:=by linarith
    have ve:i+v≤ e:=by
     have vp:=hv3.2
     clear * - hi hv he vp src
     by_cases h:v=1
     ·have:=vp h;omega
     by_cases h:i=1
     ·have:=src h;omega
     omega
    have rh:H≤2*(r+i):=by
     rcases hM with hm|hm
     ·linarith
     ·linarith
    have ev:H+2*e≤2*r+4*i:=by
     obtain ⟨l,hl⟩:=hv3.1
     clear * - hl hp rh he hi
     omega
    linarith
   ·linarith
  ·have hY:=hY0 (by clear * - h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
  ·have hY:=hY0 (by clear * - h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    linarith
   ·linarith
   ·have hh:=hhi big
    linarith
   ·linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Main,dSpec47] at hmt ht
  have rlo:16≤ H:=by clear * - range;omega
  have rhi:H≤16:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have hstep:r+1≤w:=by omega
  have cut7:0≤400+1560*y-2040*a+4370*i-3280*v-950*b-720*e:=by
   clear * - he hi hv b0 bi ha va hy hy3
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   omega
  unfold y at cut7 hy hy' hy3
  unfold s at ext
  rcases hmc with h|h|h|h
  ·obtain u|u|u|u|u|u|u|u:=ht h
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·have modM:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutM:1584≤768*a+936*s+1562*i+464*v-14*b-720*e:=by
     clear * - he hi hv b0 bi ie ha va hs0 modM
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals rcases numA4 ha with av|av|av|av|av<;>omega
    unfold s at cutM
    linarith only[range,h,hwr,hL,hc,cutM,u]
   ·linarith
   ·rcases h7 h u.1 with h7|h7
    ·linarith
    ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt3 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
  ·have vm:=hmt (by linarith)
   by_cases lg:G≤5*H
   all_goals linarith
end
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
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
   ValidE50 t' (specE45 k) P Q→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back):
  Erows45 degR zDen degK degU degY nLow nOne nThree ∨
  (PERows49 db dt back degR zDen degK degU degY nLow nOne nThree∧32≤H∧k≠.skip):=by
 have hH:16≤ H:=by
  clear * - range
  cases t<;>simp only[Window.bound] at range<;>omega
 have hzeta:4*zDen+32≤degY:=by linarith only[hH,minY]
 by_cases ks:k=.skip
 ·exact .inl (.skip (by exact_mod_cast hzeta) (by exact_mod_cast skip41 ks))
 by_cases hh:H=16
 ·cases k
  ·rcases pair with hα | ⟨hα,hs2⟩
   ·have paid:=allD rfl 0 16 ⟨10883,13850,4992,9705,7258,635,1572,0,0,0,29516,64746,32357,0,41⟩ 0 (by decide) hα.symm (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE49Flat16BigR0.fee50 (by decide)
    simp only[Weight.score] at paid
    simp only[FifthJet.Trial.price42] at hs41
    rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
    ·rw[max_eq_left cut] at hs41
     have am:30821943552+47064*zDen+22657*degY+118064*nThree+129428*nOne≤21766*degK+55400*degU+19968*degR+258984*nLow:=by linarith only[hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
     exact .inl (.flat16m0 (by exact_mod_cast hzeta) (by exact_mod_cast cut) (by exact_mod_cast am))
    ·rw[max_eq_right cut] at hs41
     have am:30821943552+28696*zDen+22657*degY+118064*nThree+129428*nOne≤26358*degK+46216*degU+10784*degR+258984*nLow:=by linarith only[hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
     exact .inl (.flat16m1 (by exact_mod_cast hzeta) (by exact_mod_cast cut) (by exact_mod_cast am))
   ·have paid:=allD rfl 3 16 ⟨244,284,164,148,144,36,16,0,0,0,656,874,190,0,1⟩ 0 (by decide) (by clear * - hh hα;split at hα<;>omega) (by simpa [Range43] using hh) (fun h=> by omega) rfl validHigh16Price63.fee50 (by decide)
    simp only[Weight.score] at paid
    simp only[FifthJet.Trial.price42] at hs41
    rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
    ·rw[max_eq_left cut] at hs41
     have am:327156320+440*zDen+200*degY+1312*nThree+380*nOne≤244*degK+568*degU+328*degR+1748*nLow:=by linarith only[hs2,hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
     exact .inl (.high16m0 (by exact_mod_cast hzeta) (by exact_mod_cast cut) (by exact_mod_cast am))
    ·rw[max_eq_right cut] at hs41
     have am:327156320+216*zDen+200*degY+1312*nThree+380*nOne≤300*degK+456*degU+216*degR+1748*nLow:=by linarith only[hs2,hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
     exact .inl (.high16m1 (by exact_mod_cast hzeta) (by exact_mod_cast cut) (by exact_mod_cast am))
  ·have paid:=all 16 ⟨12380,12380,2893,11800,8852,6489,1012,0,0,3120,29516,64774,32357,0,520⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE49Aux16BigR0.fee50 (by decide)
   simp only[Weight.score] at paid
   simp only[FifthJet.Trial.price42] at hs41
   have am:30813519104+3696*zDen+23719*degY+118064*nThree+129428*nOne≤24760*degK+49520*degU+11572*degR+259096*nLow:=by linarith only[hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
   exact .inl (.aux16m0 (by exact_mod_cast hzeta) (by exact_mod_cast am))
  ·exact (ks rfl).elim
 have h32:32≤ H:=by
  clear * - range hh
  cases t<;>simp only[Window.bound] at range<;>omega
 exact (rowE45_of_scores book t d k H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S db dt back dbn dtn hk hc hl hx hv hi hzz hs41 h range hrange minY caps a0 S2 pair cdv hs256 allD ks hh all).imp_right (fun r=>⟨r,h32,ks⟩)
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
