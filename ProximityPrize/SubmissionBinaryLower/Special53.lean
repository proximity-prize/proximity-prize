import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.G49Book
import ProximityPrize.SubmissionBinaryLower.GroupOfPBook45
set_option linter.all false


set_option Elab.async false
section
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option maxHeartbeats 11500000
set_option maxRecDepth 5000
open Point39
theorem Point39.validG4816Score62:Valid45 16 gSpec45 ⟨1043499360,1483606285,727803222,764886300,859292725,135533047,101667410,0,0,0,3080560000,6448000000,3194642842,0,39801855⟩:=by
 constructor
 ·intro K r w e v i a H c L xT yT b z q range b0 bi so src hz hsp mod16 hw gap hn hv3 cost
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  unfold Point39.Zero45 at cost
  clear hsp
  have zlo:16≤H:=by clear * - range;omega
  obtain ⟨vre,vrw,vk,vw⟩:=numZero50 qn50 hw gap hn hv3
  clear qn50
  have pos:1043499360*(K-r+w)≤1043499360*K+1483606285*r-727803222*w-859292725*e-3080560000*v+6448000000*i-3194642842*b:=by
   linarith
  have neg: -1483606285*(K-r+w)-859292725≤1043499360*K+1483606285*r-727803222*w-859292725*e-3080560000*v+6448000000*i-3194642842*b:=by
   by_cases vv:v=1
   ·have:=hv3 vv
    linarith
   by_cases ii:i=1
   ·have:=src ii
    linarith
   have ii0:=show i=0 by omega
   have vv0:=show v=0 by omega
   linarith
  rcases cost with h|h|h|h|h
  all_goals linarith
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz evenH hG hstep hw hcase parity hY
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  clear hstep
  unfold Point39.Far45 at hY
  obtain ⟨va,residual,rG,re⟩:=numFar50 qn50 b0 bi so evenH hG hw hcase
  clear qn50
  have lo:16≤H:=by clear * - range;omega
  have hiH:H≤16:=by clear * - range;omega
  rcases hY with hY|hY|hY|hY|hY<;>rcases hcase with h|h
  ·first | linarith | omega
  ·first | linarith | omega
  ·first | linarith | omega
  ·have hR:11*H+6*v-6*i+2*b+8*v≤10*r:=by linarith
   have hW:6*w≤4*r+H+6*i-2*b-8*v:=by linarith
   have hvv:v+i≤ e:=by
    clear * - src sv hi he hv
    by_cases vv:v=1
    ·have:=sv vv;omega
    by_cases ii:i=1
    ·have:=src ii;omega
    omega
   first | linarith | (by_cases ee:e=1<;>by_cases ii:i=1<;>by_cases vv:v=1<;>omega)
  ·first | linarith | omega
  ·rcases parity with pa|pa|pa<;>first | linarith | omega
  all_goals first | linarith | omega
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src hz hG hkw hs3 hv3 hL0 hX0 hN
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Near,gSpec45] at hN
  obtain ⟨M,hM,hML,hMX,hhi,hY0,hY1⟩:=hN
  obtain ⟨hre,hir,hrv,hw1⟩:=numNear50 qn50 src hs3 hv3
  clear qn50
  have lo:16≤H:=by clear * - range;omega
  have hiH:H≤16:=by clear * - range;omega
  have hf:0≤1043499360*K+1483606285*r-727803222*w-859292725*e-3080560000*v+6448000000*i-3194642842*b:=by
   clear * - hkw he hi hv hr hs3 b0 bi hp hre hrv hw1 src hv3
   by_cases sm:r≤1
   ·by_cases rr:r=1
    ·have:=hw1 rr
     omega
    omega
   by_cases odd:e=1
   ·have ge:3≤ r:=by omega
    by_cases vv:v=1
    ·have nop:i=0∧b=0:=by omega
     by_cases sm3:r=3
     ·have wd:w≤0:=by omega
      linarith
     have ge5:5≤ r:=by omega
     linarith
    have vv0:v=0:=by omega
    linarith
   have even:e=0:=by omega
   first | linarith | omega
  rcases hG with h|h|h
  ·have hd:=hY1 h
   clear hY0 hY1 hhi
   rcases hd with u|u|u|u
   ·rcases hM with hm|hm<;>first | linarith | omega
   ·rcases hM with hm|hm<;>first | linarith | omega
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
    first | linarith | omega
   ·first | linarith | omega
   ·have hh:=hhi big
    first | linarith | omega
   ·first | linarith | omega
  ·have hY:=hY0 (by clear * - h hH;omega)
   clear hY0 hY1
   rcases hM with hm|hm<;>by_cases big:4*G-H<M
   ·have hh:=hhi big
    first | linarith | omega
   ·first | linarith | omega
   ·have hh:=hhi big
    first | linarith | omega
   ·first | linarith | omega
 ·intro K r w G e v i a H c L xT yT b z q range b0 bi so src sv hz hmc hw hwr h2r h5 hmt hmt2 hmt3 ht h7
  have qn50:=q
  rcases q with ⟨hH,hc,hL,hX,he,hi,hv,hr,ha,hK,hs,hv1,he1,hp⟩
  simp only[Weight.localPrice]
  norm_num[Range43] at range
  simp only[Main,gSpec45] at hmt ht
  have rlo:16≤ H:=by clear * - range;omega
  have rhi:H≤16:=by clear * - range;omega
  let s:=2*K-w+3*i-4*v-b
  let y:=3*r-2*G
  obtain ⟨hs0,hy,hy',py,hy3,ext,va,sy,yi,ie⟩:=numMain50 qn50 b0 bi so src sv hwr h2r h5 s y rfl rfl
  clear qn50
  have cutU:0≤504636*s+474588*a+3702*H-499800*e+247584*v+2354892*i-1436784*b:=by
   clear * - he hi hv b0 bi ie ha va hs0 sy rlo rhi
   clear_value s
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold s at cutU
  have cutW:0≤-623592*a+504636*y+15432*H-299880*e-1062576*v+2321280*i-1164852*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
   ·omega
   all_goals
    rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
  unfold y at cutW
  have cutY:0≤-12060*a+33066*y+5094*H-49980*e-54600*v+295008*i-163518*b:=by
   clear * - he hi hv b0 bi ie ha va hy hy3 hy' py rlo rhi
   clear_value y
   by_cases vv:v=1
   ·have:=va vv
    omega
   by_cases ii:i=1
   ·by_cases bb:b=1<;>omega
   by_cases ee:e=1<;>omega
  unfold y at cutY
  rcases hmc with h|h|h|h
  ·obtain u|u|u|u|u|u|u|u:=ht h
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·linarith
   ·have modL:(s+3*a-3*i+4*v+b+6-5*e)%10=0:=by
     unfold s
     clear * - hp hwr h range u
     omega
    have cutUM5:0≤504636*s+474588*a-55374*H-499800*e+247584*v+2354892*i-1436784*b:=by
     clear * - he hi hv b0 bi ie ha va hs0 modL rlo rhi
     clear_value s
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA4 ha with av|av|av|av|av<;>omega
    unfold s at cutUM5
    clear * - he hi hv b0 bi ie va ha hL hc so hw hwr h2r h5 hp range h u
    rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    all_goals first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
   ·have modH:(y+32)%3=0:=by clear * - yi h range;omega
    have cutWM1:0≤-623592*a+504636*y-11436*H-299880*e-1062576*v+2321280*i-1164852*b:=by
     clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
     clear_value y
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     ·omega
     all_goals
      rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
    unfold y at cutWM1
    clear * - he hi hv b0 bi ie va ha hL hc so hw hwr h2r h5 hp range h u
    rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    all_goals first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
   ·rcases h7 h u.1 with h7|h7
    ·have modH:(y+32)%3=0:=by clear * - yi h range;omega
     have cutWM1:0≤-623592*a+504636*y-11436*H-299880*e-1062576*v+2321280*i-1164852*b:=by
      clear * - he hi hv b0 bi ie ha va hy hy3 hy' py modH rlo rhi
      clear_value y
      rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
      ·omega
      all_goals
       rcases numA7 ha with av|av|av|av|av|av|av|av<;>omega
     unfold y at cutWM1
     clear * - he hi hv b0 bi ie va ha hL hc so hw hwr h2r h5 hp range h u h7
     rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
     all_goals first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
    ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt2 h.1 with u|u|u
   ·linarith
   ·linarith
   ·linarith
  ·have vm:=hmt (by linarith)
   rcases hmt3 h.1 with u|u|u
   ·linarith
   ·clear * - he hi hv b0 bi ie va ha hL hc so hw hwr h2r h5 hp range h u vm
    rcases numOpt50 he hi hv b0 bi ie va with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    all_goals first | omega | (rcases numA7 ha with av|av|av|av|av|av|av|av <;> omega)
   ·linarith
  ·have vm:=hmt (by linarith)
   by_cases lg:G≤5*H
   all_goals linarith
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option maxHeartbeats 3600000
set_option maxRecDepth 5400
theorem beginG53 (t:Window) (d:FifthJet.Branch) (k:FifthJet.Trial)
  (db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S Sold:ℤ)
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hx:4*xT≤8*zDen+degY)
  (hv:V≤FifthJet.Price d zDen degY)
  (hi:low≤nLow)
  (hzz:0≤zDen)
  (hs41:4*S≤21*(8*zDen+(degY-4*zDen))+12*max 0 (8*zDen+2*degK-4*degU-4*degR))
  (h:Retained43 t d k→0≤(table t d (selected43 t)).score K degU (524288+zDen-degR) (524288+zDen) degY c Λ xT V zDen
   nThree low nOne joint Sold)
  (skip41:t≠.h16→d≠.z→k=.skip→572*524288-32*zDen+300*degY+1164*nThree+0*nOne≤194*degK+600*degU+444*degR+1312*nLow+0*256)
  (range:t.bound H) (hrange:t=.h512→H=512∨1024≤ H)
  (minY:4*zDen+2*H≤ degY)
  (caps:B6444Jet.Caps52 H zDen degY joint)
  (zscore:d=.z→0≤411*K+578*degU-145*(524288+zDen-degR)-422*(524288+zDen)-299*degY+169*c+60*Λ+21*xT-1171*nThree+2597*low-1298*nOne)
  (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
   Valid49 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back)
  (guard: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B →
   Valid51 t' gSpec45 P Q→0≤ P.score (K-2*db-dt) (degU-db-dt-δ) (524288+zDen-degR+db-δ) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*(back+4*δ+8*dt)):
  GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree ∧
  ((H=16 ∧ Early53 db dt back δ degR zDen degK degU degY nLow nOne nThree) ∨
   (32≤H∧Guard53 (min H 2048) db dt back δ degR zDen degK degU degY nLow nOne nThree)):=by
 refine ⟨rowMove49_of_scores t d k db dt back δ H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S Sold
  hk hc hl hx hv hi hzz hs41 h skip41 range hrange minY caps zscore all guard,?_⟩
 by_cases hh:H=16
 ·left
  refine ⟨hh,?_⟩
  have paid0:=all 16 ⟨1043499360,1483606285,727803222,764886300,859292725,135533047,101667410,0,0,0,3080560000,6448000000,3194642842,0,39801855⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validG4816Score62.fee49
  simp only[Weight.score] at paid0
  have level:16≤ H:=by clear * - hh;omega
  have b0:4*zDen+32≤ degY:=by linarith only[minY,level]
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  ·rw[max_eq_left cut] at hs41
   have q0:3130403323155584+2085270080*zDen+2465798898*degY+12322240000*nThree+12778571368*nOne≤2086998720*(degK-4*db-2*dt)+5934425140*(degU-db-dt)+2911212888*(degR-db)+25792000000*nLow:=by
    linarith only[hk,hc,hl,hi,paid0,hs41,level]
   exact ⟨by exact_mod_cast b0,.inl ⟨by exact_mod_cast cut,by exact_mod_cast q0⟩⟩
  ·rw[max_eq_right cut] at hs41
   have q0:3130403323155584-1735708000*zDen+2465798898*degY+12322240000*nThree+12778571368*nOne≤3042243240*(degK-4*db-2*dt)+4023936100*(degU-db-dt)+1000723848*(degR-db)+25792000000*nLow:=by
    linarith only[hk,hc,hl,hi,paid0,hs41,level]
   exact ⟨by exact_mod_cast b0,.inr ⟨by exact_mod_cast cut,by exact_mod_cast q0⟩⟩
 have h32:32≤ H:=by
  clear * - range hh
  cases t<;>simp only[Window.bound] at range<;>omega
 right
 refine ⟨h32,?_,?_,?_⟩
 ·intro hp
  have hh:H=32:=by clear * - hp;omega
  have paidS:=guard 32 ⟨342977477,488534454,202262233,258914472,831511727,5259253,25844542,1253704,0,0,999999998,1000000512,38514443,0,16863924⟩ 4472571 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row2
  simp only[Weight.score] at paidS
  have level:32≤ H:=by clear * - hh;omega
  constructor
  ·intro cutQ
   have cut:8*zDen+2*degK-4*degU-4*degR≤0:=by exact_mod_cast cutQ
   rw[max_eq_left cut] at hs41
   have fee:967160957345536+397070560*zDen+2965391547*degY+5507006564*db+3182925452*dt+1073527748*δ+3999999992*nThree+154057772*nOne≤685954954*degK+1954137816*degU+809048932*degR+4000002048*nLow+17890284*back:=by
    linarith only[hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
  ·intro cutQ
   have cut:0≤8*zDen+2*degK-4*degU-4*degR:=by exact_mod_cast cutQ
   rw[max_eq_right cut] at hs41
   have fee:967160957345536-1221866144*zDen+2965391547*degY+5507006564*db+3182925452*dt+1073527748*δ+3999999992*nThree+154057772*nOne≤1090689130*degK+1144669464*degU-419420*degR+4000002048*nLow+17890284*back:=by
    linarith only[hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
 ·intro hp
  have hh:H=64:=by clear * - hp;omega
  have paidS:=guard 64 ⟨282280080,404855930,169839572,217559213,687135806,10298078,21354053,1497627,0,0,826391150,1000000512,277251146,0,14183361⟩ 3758745 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row4
  simp only[Weight.score] at paidS
  have level:64≤ H:=by clear * - hh;omega
  constructor
  ·intro cutQ
   have cut:8*zDen+2*degK-4*degU-4*degR≤0:=by exact_mod_cast cutQ
   rw[max_eq_left cut] at hs41
   have fee:406219801698944+152509744*zDen+1219448469*degY+2278511324*db+1314132100*dt+439962756*δ+1652782300*nThree+554502292*nOne≤282280080*degK+809711860*degU+339679144*degR+2000001024*nLow+7517490*back:=by
    linarith only[hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
  ·intro cutQ
   have cut:0≤8*zDen+2*degK-4*degU-4*degR:=by exact_mod_cast cutQ
   rw[max_eq_right cut] at hs41
   have fee:406219801698944-528291584*zDen+1219448469*degY+2278511324*db+1314132100*dt+439962756*δ+1652782300*nThree+554502292*nOne≤452480412*degK+469311196*degU-721520*degR+2000001024*nLow+7517490*back:=by
    linarith only[hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
 ·intro hp
  have hh:H=128:=by clear * - hp;omega
  have paidS:=guard 128 ⟨284149130,403619219,167467967,223408676,687768145,11064048,23211629,2001171,0,0,827153274,1000000512,280932892,0,13839864⟩ 3766907 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl (by decide) validSphere51row6
  simp only[Weight.score] at paidS
  have level:128≤ H:=by clear * - hh;omega
  constructor
  ·intro cutQ
   have cut:8*zDen+2*degK-4*degU-4*degR≤0:=by exact_mod_cast cutQ
   rw[max_eq_left cut] at hs41
   have fee:819739617974784+340692436*zDen+2447370217*degY+4557541784*db+2630532372*dt+884334496*δ+3308613096*nThree+1123731568*nOne≤568298260*degK+1614476876*degU+669871868*degR+4000002048*nLow+15067628*back:=by
    linarith only[hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
  ·intro cutQ
   have cut:0≤8*zDen+2*degK-4*degU-4*degR:=by exact_mod_cast cutQ
   rw[max_eq_right cut] at hs41
   have fee:819739617974784-987934508*zDen+2447370217*degY+4557541784*db+2630532372*dt+884334496*δ+3308613096*nThree+1123731568*nOne≤900454996*degK+950163404*degU+5558396*degR+4000002048*nLow+15067628*back:=by
    linarith only[hk,hc,hl,hi,hx,paidS,hs41,level]
   exact_mod_cast fee
theorem beginP53 (t:Window) (d:FifthJet.Branch) (k:FifthJet.Trial)
  (H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S Sold:ℤ)
  (db dt back:ℤ) (dbn:0≤ db) (dtn:0≤ dt)
  (hk:2*K=degK)
  (hc:4*c≤4*zDen+degY)
  (hl:Λ ≤ -H)
  (hx:4*xT≤8*zDen+degY)
  (hv:V≤FifthJet.Price d zDen degY)
  (hi:low≤nLow)
  (hzz:0≤zDen)
  (hs41:4*S≤24*(8*zDen+(degY-4*zDen))+8*max 0 (8*zDen+2*degK-4*degU-4*degR))
  (h:Retained43 t d k→0≤(table t d (selected43 t)).score K degU (524288+zDen-degR) (524288+zDen) degY c Λ xT V zDen
   nThree low nOne joint Sold)
  (skip41:t≠.h16→d≠.z→k=.skip→572*524288-32*zDen+300*degY+1164*nThree+0*nOne≤194*degK+600*degU+444*degR+1312*nLow+0*256)
  (range:t.bound H) (hrange:t=.h512→H=512∨1024≤ H)
  (minY:4*zDen+2*H≤ degY)
  (caps:B6444Jet.Caps46 H zDen degY joint)
  (zscore:d=.z→0≤411*K+578*degU-145*(524288+zDen-degR)-422*(524288+zDen)-299*degY+169*c+60*Λ+21*xT-1184*nThree+2591*low-1296*nOne)
  (all: ∀ (t':ℤ) (P:Weight) (Q:ℤ),0≤ Q→Range43 t' H→(t'= -512→zDen=0)→P.V=0 →
   ValidP50 t' pSpec45 P Q→0≤ P.A∧0≤ P.B∧P.C+4*Q≤ P.B→0≤ P.score (K-2*db-dt) (degU-db-dt) (524288+zDen-degR+db) (524288+zDen) degY c Λ xT V zDen nThree low nOne joint S+Q*back)
  (credit65:H=16→ledgerF65 degR zDen degK degU degY nLow nOne nThree):
  Prows45 degR zDen degK degU degY nLow nOne nThree ∨
  (PERows49 db dt back degR zDen degK degU degY nLow nOne nThree∧32≤H):=by
 have hH:16≤ H:=by
  clear * - range
  cases t<;>simp only[Window.bound] at range<;>omega
 have hzeta:4*zDen+32≤degY:=by linarith only[hH,minY]
 by_cases hh:H=16
 ·have paid:=all 16 ⟨10603,14130,5188,9480,7667,3272,1012,0,0,0,29516,64746,32357,0,182⟩ 0 (by decide) (by simpa [Range43] using hh) (fun h=> by omega) rfl validPE49P16BigR0.fee50 (by decide)
  simp only[Weight.score] at paid
  rcases le_total (8*zDen+2*degK-4*degU-4*degR) 0 with cut|cut
  ·rw[max_eq_left cut] at hs41
   have am:30761090304+28112*zDen+23028*degY+118064*nThree+129428*nOne≤21206*degK+56520*degU+20752*degR+258984*nLow:=by linarith only[hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
   exact .inl (.p16m0 (by exact_mod_cast hzeta) (by exact_mod_cast cut) (by exact_mod_cast am) (credit65 hh))
  ·rw[max_eq_right cut] at hs41
   have am:30761090304+16464*zDen+23028*degY+118064*nThree+129428*nOne≤24118*degK+50696*degU+14928*degR+258984*nLow:=by linarith only[hk,hc,hl,hx,hi,paid,dbn,dtn,hs41,hh]
   exact .inl (.p16m1 (by exact_mod_cast hzeta) (by exact_mod_cast cut) (by exact_mod_cast am) (credit65 hh))
 have h32:32≤ H:=by
  clear * - range hh
  cases t<;>simp only[Window.bound] at range<;>omega
 exact (rowP45_of_scores t d k H degR zDen degK degU degY nLow nOne nThree K c Λ xT V low joint S Sold db dt back dbn dtn hk hc hl hx hv hi hzz hs41 h skip41 range hrange minY caps zscore all credit65).imp_right (fun r=>⟨r,h32⟩)
