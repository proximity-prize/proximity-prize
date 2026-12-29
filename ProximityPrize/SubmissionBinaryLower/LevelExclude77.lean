import ProximityPrize.SubmissionBinaryLower.LevelExclude77PartBoost
import ProximityPrize.SubmissionBinaryLower.LevelExclude77PartSplit
import ProximityPrize.SubmissionBinaryLower.LevelExclude77PartShield
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6300
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucD.uc3.udI.Pole77
open Polynomial ubi ucn ubY ubl N47
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open ube ubQ ubQ.ub2 ubQ.ub2.ubr
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation (priority:=high) "X" => Polynomial.X
variable {D : ubN} {U : Finset K} {P S : K → K[X]} {r t u g : K[X]}
variable {ix loss : ℕ} {C : Finset I} {M : Finset L} {d : Option L → uc7}
open Ledger77 Count77
variable {l k : K → ℕ} {l₀ k₀ : ℚ}
 (graph:udI D U P S r t u g ix loss) (ground:Ground M U D P S r t u g)
 (ct:ChartNative47 D) (tp:uh7 D t)
 (cap : ∀ i,D.k i ≤ 3) (lo : ∀ i ∈ C,D.k i=0) (eq:C.card=D.n0)
 (big:limit+1 < U.card)
 (fits : ∀ i ∈ U,1476740 ≤ Ledger.good D P S t i C+l i+ucL D t/\l i ≤ D.n0)
 (sd : ∀ i ∈ U,k i+(S i).natDegree ≤ r.natDegree)
 (floor : ∀ i ∈ U,l₀ ≤ l i/\40*k₀+27*l i ≤ 40*(k i:ℚ)+27*l₀)
include graph ground ct tp cap lo eq big fits sd floor in
theorem regularGuard (b:Ledger U D P S r t u g ix C) (ln:0<=l₀) :
 let ds:=(r.natDegree:ℚ)-k₀
 let yy:=1476740-l₀-ucL D t
 let E:=face ((D.W_F:ℚ)-5242874) D.n3 r.natDegree t.natDegree u.natDegree ix
  (ucL D t) l₀ k₀ g.natDegree b.l
 Cost ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree ix
  (back49 D r t u+(u.natDegree+9*t.natDegree):ℕ) (ucL D t) l₀ k₀ (ukG t)
  (Ledger.zbu D t) g.natDegree b.l ds yy (b.funds M) E 0/\
 Guard D r t ix 40500 l₀ ds yy (b.funds M) E:=
 guard graph ground cap (regularBook graph ground cap lo b) big fits floor
  (fun i hi => b.cost77 ground graph ct tp eq hi (l i) (k i) (sd i hi)) ln
include graph ground ct tp cap lo eq big fits sd floor in
theorem taperGuard (b:Taper44 U D P S r t u g ix C) (ln:0<=l₀) :
 let ds:=(r.natDegree:ℚ)-k₀
 let yy:=1476740-l₀-ucL D t
 let E:=face ((D.W_F:ℚ)-5242874) D.n3 r.natDegree t.natDegree u.natDegree ix
  (ucL D t) l₀ k₀ g.natDegree b.l
 Cost ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree ix
  (back49 D r t u+(u.natDegree+9*t.natDegree):ℕ) (ucL D t) l₀ k₀ (ukG t)
  (Ledger.zbu D t) g.natDegree b.l ds yy (b.funds M) E 18000000/\
 Guard D r t ix 44000 l₀ ds yy (b.funds M) E:=
 guard graph ground cap (taperBook graph ground cap lo b) big fits floor
  (fun i hi => Ledger.taperCost77 ground b graph ct tp eq hi (l i) (k i) (sd i hi)) ln
theorem priceFloor {cost:ℚ} (charge : ∀ i ∈ U,cost+8100000*l i ≤ 12000000*(k i:ℚ)) :
 ∀ i ∈ U,(0:ℚ) ≤ l i/\40*(cost/12000000)+27*l i ≤ 40*(k i:ℚ)+27*0:=
 fun i hi => ⟨Nat.cast_nonneg _,by linear_combination charge i hi/300000⟩
variable {l₁ ds yy F E : ℚ}
theorem Guard.g2 (safe:Guard D r t ix 40500 l₁ ds yy F E) (small:((D.n0:ℚ)+D.n1+D.n3<=24100)) :
 ¬ (100*(((D.W_F:ℚ)-5242874)+4194300+4*((D.n0:ℚ)+D.n1)+
  3*((r.natDegree:ℚ)+t.natDegree+ix)+2*(2241+(D.n0:ℚ)+ucL D t))<=
  452000000+268*((D.n0:ℚ)+D.n1+D.n3)/\
  Under D.n0 D.n1 D.n3 r.natDegree t.natDegree ix
   (ucL D t) l₁ ds yy F E 40500 51800 65 0):=by
 rintro ⟨wide,bad⟩
 apply safe.reject 0 tier2_0 Windows77.g2alt (by decide) (by decide) (by decide) _ _ bad
 ·unfold Wide
  push_cast
  linear_combination wide
 unfold Ledger.bad
 exact_mod_cast small
theorem Guard.g3a (safe:Guard D r t ix 40500 l₁ ds yy F E) :
 ¬ (100*(((D.W_F:ℚ)-5242874)+4194300+4*((D.n0:ℚ)+D.n1)+
  3*((r.natDegree:ℚ)+t.natDegree+ix)+2*(2241+(D.n0:ℚ)+ucL D t))<=
  451200000+268*((D.n0:ℚ)+D.n1+D.n3)/\
  ((D.n0:ℚ)+D.n1+D.n3<=24100)/\Under D.n0 D.n1 D.n3 r.natDegree t.natDegree ix
   (ucL D t) l₁ ds yy F E 40500 51835 62 1):=by
 rintro ⟨wide,small,bad⟩
 apply safe.reject 1 Windows77.g3alt tier3_0 (by decide) (by decide) (by decide) _ _ bad
 ·unfold Wide
  push_cast
  linear_combination wide
 unfold Ledger.bad
 exact_mod_cast small
theorem Guard.g3b (safe:Guard D r t ix 40500 l₁ ds yy F E) :
 ¬ (100*(((D.W_F:ℚ)-5242874)+4194300+4*((D.n0:ℚ)+D.n1)+
  3*((r.natDegree:ℚ)+t.natDegree+ix)+2*(2241+(D.n0:ℚ)+ucL D t))<=
  450500000+268*((D.n0:ℚ)+D.n1+D.n3)/\
  ((D.n0:ℚ)+D.n1+D.n3<=24100)/\Under D.n0 D.n1 D.n3 r.natDegree t.natDegree ix
   (ucL D t) l₁ ds yy F E 40500 51862 62 1):=by
 rintro ⟨wide,small,bad⟩
 apply safe.reject 1 tier3_6 tier3_1 (by decide) (by decide) (by decide) _ _ bad
 ·unfold Wide
  push_cast
  linear_combination wide
 unfold Ledger.bad
 exact_mod_cast small
theorem Guard.g4a (safe:Guard D r t ix 44000 l₁ ds yy F E) :
 ¬ (100*(((D.W_F:ℚ)-5242874)+4194300+4*((D.n0:ℚ)+D.n1)+
  3*((r.natDegree:ℚ)+t.natDegree+ix)+2*(2241+(D.n0:ℚ)+ucL D t))<=
  452000000+268*((D.n0:ℚ)+D.n1+D.n3)/\
  ((D.n0:ℚ)+D.n1+D.n3<=24100)/\Under D.n0 D.n1 D.n3 r.natDegree t.natDegree ix
   (ucL D t) l₁ ds yy F E 44000 51820 62 2):=by
 rintro ⟨wide,small,bad⟩
 apply safe.reject 2 Windows77.g4a tier4_0 (by decide) (by decide) (by decide) _ _ bad
 ·unfold Wide
  push_cast
  linear_combination wide
 unfold Ledger.bad
 exact_mod_cast small
theorem Guard.g4b (safe:Guard D r t ix 44000 l₁ ds yy F E) :
 ¬ (100*(((D.W_F:ℚ)-5242874)+4194300+4*((D.n0:ℚ)+D.n1)+
  3*((r.natDegree:ℚ)+t.natDegree+ix)+2*(2241+(D.n0:ℚ)+ucL D t))<=
  451100000+268*((D.n0:ℚ)+D.n1+D.n3)/\
  ((D.n0:ℚ)+D.n1+D.n3<=24100)/\Under D.n0 D.n1 D.n3 r.natDegree t.natDegree ix
   (ucL D t) l₁ ds yy F E 44000 51858 62 2):=by
 rintro ⟨wide,small,bad⟩
 apply safe.reject 2 Windows77.g4b tier4_2 (by decide) (by decide) (by decide) _ _ bad
 ·unfold Wide
  push_cast
  linear_combination wide
 unfold Ledger.bad
 exact_mod_cast small
theorem Guard.g4c (safe:Guard D r t ix 44000 l₁ ds yy F E) :
 ¬ (100*(((D.W_F:ℚ)-5242874)+4194300+4*((D.n0:ℚ)+D.n1)+
  3*((r.natDegree:ℚ)+t.natDegree+ix)+2*(2241+(D.n0:ℚ)+ucL D t))<=
  450500000+268*((D.n0:ℚ)+D.n1+D.n3)/\
  ((D.n0:ℚ)+D.n1+D.n3<=24100)/\Under D.n0 D.n1 D.n3 r.natDegree t.natDegree ix
   (ucL D t) l₁ ds yy F E 44000 51878 62 2):=by
 rintro ⟨wide,small,bad⟩
 apply safe.reject 2 Windows77.g4c tier4_3 (by decide) (by decide) (by decide) _ _ bad
 ·unfold Wide
  push_cast
  linear_combination wide
 unfold Ledger.bad
 exact_mod_cast small
def Readout (D:ubN) (r t u:K[X]) (ix mark:ℕ) (extra:ℚ):Prop:=
 let k₀:=-threshold D r t u ix/12000000
 ∃ q h ds yy F E:ℚ,
  Cost ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree ix
   (back49 D r t u+(u.natDegree+9*t.natDegree):ℕ) (ucL D t) 0 k₀ (ukG t)
   (Ledger.zbu D t) q h ds yy F E extra/\Guard D r t ix mark 0 ds yy F E
include ct tp cap lo eq in
theorem fromBills (ready:zGc D ix) (records:ugW D U P S r t u ix loss)
 (res : ∀ n:ugW.Normal D t,u3g D t n.G)
 (pair : ∀ i ∈ U,∀ j ∈ U,i≠j->IsCoprime t (P i*S j+P j*S i))
 (many:limit+1+4*t.natDegree < U.card)
 (bills : ∀ i ∈ U,Ledger.uij D r t u ix (2241+l i+ucL D t)
  (EuclideanDomain.gcd (S i) (P i)).natDegree 515)
 (hits : ∀ i ∈ U,1476740 ≤ ((uff D (P i) (S i*t) t) \ C).card+l i+ucL D t/\l i ≤ D.n0) :
 Readout D r t u ix 40500 0/\Readout D r t u ix 44000 18000000:=by
 obtain ⟨V,sub,sz,A,B,g₁,a,_,clean⟩:=uBAG ct tp res records pair
 obtain ⟨b⟩:=a.ledger ct cap ready C lo
 obtain ⟨b'⟩:=a.taper44 ct cap ready C lo
 obtain ⟨M,w⟩:=udI.ground (U:=V) (D:=D) (P:=A) (S:=B) (r:=r) (t:=t) (u:=u) (g:=g₁)
 have size:limit+1 < V.card:=by omega
 have fit (i:K) (hi:i ∈ V) :
  1476740<=Ledger.good D A B t i C+l i+ucL D t/\l i<=D.n0:=by
  obtain ⟨ok,le⟩:=hits i (sub hi)
  exact ⟨ok.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (clean i hi).2 (Finset.Subset.refl _))) _) _),le⟩
 let k:=fun i => (EuclideanDomain.gcd (S i) (P i)).natDegree
 have paid:=haveFloor (U:=V) (k:=k) (l:=l) (fun i hi => bills i (sub hi))
 have sd (i:K) (hi:i ∈ V):k i+(B i).natDegree<=r.natDegree:=(clean i hi).1
 obtain ⟨c,s⟩:=regularGuard a w ct tp cap lo eq size fit sd paid b le_rfl
 obtain ⟨c',s'⟩:=taperGuard a w ct tp cap lo eq size fit sd paid b' le_rfl
 exact ⟨⟨_,_,_,_,_,_,c,s⟩,⟨_,_,_,_,_,_,c',s'⟩⟩
theorem Guard.centerAt (safe:Guard D r t ix 40500 l₁ ds yy F E)
 (ar:Area D) (diag:uz2 (N47.H D) D.n0 D.n1 D.n3 (span D r t ix))
 (small:Ledger.bad D<=42000) {p a:ℚ} (hp:2<=p) (pc:p<=22) (ea:70500*p=a) :
 ¬ Below D.n0 D.n1 D.n3 r.natDegree t.natDegree ix (ucL D t) l₁ ds yy F E p a 40500 0 51500 70:=by
 subst a
 have pr:=safe.center ar diag small hp pc
 rw [show ((40500:ℕ):ℚ)=40500 by norm_num] at pr
 exact pr
section
variable {q h l k ds yy F E boost cut back : ℚ}
 (c:Cost ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree ix
  back (ucL D t) l k boost cut q h ds yy F E 0)
 (stamp:Guard D r t ix 40500 l ds yy F E)
 (tcost:Cost ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree ix
  back (ucL D t) l k boost cut q h ds yy F E 18000000)
 (stamp44:Guard D r t ix 44000 l ds yy F E)
structure CenterRows (t n m v db dt du ix back j l g boost : ℚ) : Prop where
 gG2center10 : -138880572800+9680*back+11792*boost-3032000*db-3757120*dt-454080*du+4480000*g-3225600*ix-1982540*j-3024000*l+444400*t+1452900*n+498360*m-546981*v<=0
 gG2center11 : -13891402921600+985680*back+1184592*boost-301432000*db-374461120*dt-45430080*du+444800000*g-321145600*ix-195919440*j-300240000*l+44444400*t+144317600*n+49043960*m-54780001*v<=0
 gG2center12 : -868316926400+62720*back+74368*boost-18728000*db-23324480*dt-2840320*du+27600000*g-19982400*ix-12098135*j-18630000*l+2777600*t+8958525*n+3014340*m-3428404*v<=0
 gG2center13 : -13893060982400+1021520*back+1195088*boost-297848000*db-371903680*dt-45453120*du+438400000*g-318278400*ix-191206160*j-295920000*l+44431600*t+142346400*n+47392440*m-54921489*v<=0
 gG2center14 : -3472843350400+259920*back+300048*boost-74008000*db-92649280*dt-11363520*du+108800000*g-79206400*ix-47206860*j-73440000*l+11103600*t+35336900*n+11633240*m-13745269*v<=0
 gG2center15 : -555520323200+42320*back+48208*boost-11768000*db-14770880*dt-1817920*du+17280000*g-12614400*ix-7457360*j-11664000*l+1775600*t+5613600*n+1826040*m-2201329*v<=0
 gG2center16 : -867685313600+67280*back+75632*boost-18272000*db-22995520*dt-2839680*du+26800000*g-19617600*ix-11501615*j-18090000*l+2772400*t+8707725*n+2796660*m-3442371*v<=0
 gG2center17 : -13876244214400+1095120*back+1214928*boost-290488000*db-366566080*dt-45414720*du+425600000*g-312390400*ix-181602960*j-287280000*l+44319600*t+138298400*n+43819640*m-55115209*v<=0
 gG2center18 : -3466961417600+278480*back+304912*boost-72152000*db-91296320*dt-11346880*du+105600000*g-77721600*ix-44791340*j-71280000*l+11068400*t+34316100*n+10717560*m-13786261*v<=0
 gG2center19 : -13857769385600+1132880*back+1224272*boost-286712000*db-363785920*dt-45353280*du+419200000*g-309369600*ix-176713040*j-282960000*l+44220400*t+136221600*n+41898360*m-55167441*v<=0
 gG2center20 : -34615038400+2880*back+3072*boost-712000*db-905920*dt-113280*du+1040000*g-769600*ix-435615*j-702000*l+110400*t+337925*n+102260*m-137956*v<=0
 gG2center21 : -13832583593600+1171280*back+1233232*boost-282872000*db-360931520*dt-45263680*du+412800000*g-306297600*ix-171764240*j-278640000*l+44092400*t+134109600*n+39887160*m-55189921*v<=0
 gG2center22 : -3454368521600+297680*back+309392*boost-70232000*db-89869120*dt-11302080*du+102400000*g-76185600*ix-42316940*j-69120000*l+11004400*t+33260100*n+9711960*m-13797501*v<=0
 gG2center5 : -553846518400+35280*back+46032*boost-12472000*db-15267520*dt-1807680*du+18560000*g-13177600*ix-8388240*j-12528000*l+1772400*t+6000800*n+2138360*m-2167081*v<=0
 gG2center6 : -3464474326400+224720*back+289168*boost-77528000*db-95132480*dt-11312320*du+115200000*g-82022400*ix-51861260*j-77760000*l+11087600*t+37272900*n+13194840*m-13574029*v<=0
 gG2center8 : -867270798400+58320*back+73008*boost-19168000*db-23634880*dt-2833920*du+28400000*g-20334400*ix-12679935*j-19170000*l+2775600*t+9200525*n+3209540*m-3406999*v<=0
 gG2center9 : -13883033897600+950480*back+1173712*boost-304952000*db-376944320*dt-45378880*du+451200000*g-323961600*ix-200573840*j-304560000*l+44428400*t+146253600*n+50605560*m-54608761*v<=0
 gG2phi1110 : -13891402921600+985680*back+800000*boost-301432000*db-374461120*dt-45430080*du+444800000*g-321145600*ix-222319440*j-324000000*l+44444400*t+144317600*n+49043960*m-54780001*v<=0
 gG2phi1410 : -3472843350400+259920*back+200000*boost-74008000*db-92649280*dt-11363520*du+108800000*g-79206400*ix-55606860*j-81000000*l+11103600*t+35336900*n+11633240*m-13745269*v<=0
 gG2phi1710 : -13876244214400+1095120*back+800000*boost-290488000*db-366566080*dt-45414720*du+425600000*g-312390400*ix-222402960*j-324000000*l+44319600*t+138298400*n+43819640*m-55115209*v<=0
 gG2phi2010 : -34615038400+2880*back+2000*boost-712000*db-905920*dt-113280*du+1040000*g-769600*ix-555615*j-810000*l+110400*t+337925*n+102260*m-137956*v<=0
 gG2phi2210 : -3454368521600+297680*back+200000*boost-70232000*db-89869120*dt-11302080*du+102400000*g-76185600*ix-55516940*j-81000000*l+11004400*t+33260100*n+9711960*m-13797501*v<=0
 uCeN12 : -868316926400+62720*back-18728000*db-23324480*dt-2840320*du+27600000*g-19982400*ix-12098135*j-18630000*l+2777600*t+8958525*n+3014340*m-3428404*v<=0
 uCeS34 : -138880572800+9680*back-3032000*db-3757120*dt-454080*du+4480000*g-3225600*ix-1982540*j-3024000*l+444400*t+1452900*n+498360*m-546981*v<=0
 uCeS36 : -13883033897600+950480*back-304952000*db-376944320*dt-45378880*du+451200000*g-323961600*ix-200573840*j-304560000*l+44428400*t+146253600*n+50605560*m-54608761*v<=0
include c stamp in
theorem closeCenterRows (ar:Area D) (diag:uz2 (N47.H D) D.n0 D.n1 D.n3 (span D r t ix))
 (small:Ledger.bad D<=42000) :
 CenterRows ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree ix
  back (ucL D t) l k boost:=
 ⟨(gG2center10 c).resolve_right (stamp.centerAt ar diag small (p:=10) (a:=705000) (by norm_num) (by norm_num) (by norm_num)),
  (gG2center11 c).resolve_right (stamp.centerAt ar diag small (p:=11) (a:=775500) (by norm_num) (by norm_num) (by norm_num)),
  (gG2center12 c).resolve_right (stamp.centerAt ar diag small (p:=12) (a:=846000) (by norm_num) (by norm_num) (by norm_num)),
  (gG2center13 c).resolve_right (stamp.centerAt ar diag small (p:=13) (a:=916500) (by norm_num) (by norm_num) (by norm_num)),
  (gG2center14 c).resolve_right (stamp.centerAt ar diag small (p:=14) (a:=987000) (by norm_num) (by norm_num) (by norm_num)),
  (gG2center15 c).resolve_right (stamp.centerAt ar diag small (p:=15) (a:=1057500) (by norm_num) (by norm_num) (by norm_num)),
  (gG2center16 c).resolve_right (stamp.centerAt ar diag small (p:=16) (a:=1128000) (by norm_num) (by norm_num) (by norm_num)),
  (gG2center17 c).resolve_right (stamp.centerAt ar diag small (p:=17) (a:=1198500) (by norm_num) (by norm_num) (by norm_num)),
  (gG2center18 c).resolve_right (stamp.centerAt ar diag small (p:=18) (a:=1269000) (by norm_num) (by norm_num) (by norm_num)),
  (gG2center19 c).resolve_right (stamp.centerAt ar diag small (p:=19) (a:=1339500) (by norm_num) (by norm_num) (by norm_num)),
  (gG2center20 c).resolve_right (stamp.centerAt ar diag small (p:=20) (a:=1410000) (by norm_num) (by norm_num) (by norm_num)),
  (gG2center21 c).resolve_right (stamp.centerAt ar diag small (p:=21) (a:=1480500) (by norm_num) (by norm_num) (by norm_num)),
  (gG2center22 c).resolve_right (stamp.centerAt ar diag small (p:=22) (a:=1551000) (by norm_num) (by norm_num) (by norm_num)),
  (gG2center5 c).resolve_right (stamp.centerAt ar diag small (p:=5) (a:=352500) (by norm_num) (by norm_num) (by norm_num)),
  (gG2center6 c).resolve_right (stamp.centerAt ar diag small (p:=6) (a:=423000) (by norm_num) (by norm_num) (by norm_num)),
  (gG2center8 c).resolve_right (stamp.centerAt ar diag small (p:=8) (a:=564000) (by norm_num) (by norm_num) (by norm_num)),
  (gG2center9 c).resolve_right (stamp.centerAt ar diag small (p:=9) (a:=634500) (by norm_num) (by norm_num) (by norm_num)),
  (gG2phi1110 c).resolve_right (stamp.centerAt ar diag small (p:=11) (a:=775500) (by norm_num) (by norm_num) (by norm_num)),
  (gG2phi1410 c).resolve_right (stamp.centerAt ar diag small (p:=14) (a:=987000) (by norm_num) (by norm_num) (by norm_num)),
  (gG2phi1710 c).resolve_right (stamp.centerAt ar diag small (p:=17) (a:=1198500) (by norm_num) (by norm_num) (by norm_num)),
  (gG2phi2010 c).resolve_right (stamp.centerAt ar diag small (p:=20) (a:=1410000) (by norm_num) (by norm_num) (by norm_num)),
  (gG2phi2210 c).resolve_right (stamp.centerAt ar diag small (p:=22) (a:=1551000) (by norm_num) (by norm_num) (by norm_num)),
  (uCeN12 c.noBoost).resolve_right (stamp.centerAt ar diag small (p:=12) (a:=846000) (by norm_num) (by norm_num) (by norm_num)),
  (uCeS34 c.noBoost).resolve_right (stamp.centerAt ar diag small (p:=10) (a:=705000) (by norm_num) (by norm_num) (by norm_num)),
  (uCeS36 c.noBoost).resolve_right (stamp.centerAt ar diag small (p:=9) (a:=634500) (by norm_num) (by norm_num) (by norm_num))⟩
structure Tier2Rows (t n m v db dt du ix back j l g boost : ℚ) : Prop where
 g5D107:(((((-13890202921600+985680*back+1184592*boost-301432000*db-374461120*dt-45430080*du+444800000*g-321145600*ix-195919440*j-300240000*l+44444400*t+144337600*n+49063960*m-54760001*v<=0/\
  -553798518400+35280*back+46032*boost-12472000*db-15267520*dt-1807680*du+18560000*g-13177600*ix-8388240*j-12528000*l+1772400*t+6001600*n+2139160*m-2166281*v<=0)/\
  (-867195798400+58320*back+73008*boost-19168000*db-23634880*dt-2833920*du+28400000*g-20334400*ix-12679935*j-19170000*l+2775600*t+9201775*n+3210790*m-3405749*v<=0/\
  -3472543350400+259920*back+300048*boost-74008000*db-92649280*dt-11363520*du+108800000*g-79206400*ix-47206860*j-73440000*l+11103600*t+35341900*n+11638240*m-13740269*v<=0))/\
  ((-13875044214400+1095120*back+1214928*boost-290488000*db-366566080*dt-45414720*du+425600000*g-312390400*ix-181602960*j-287280000*l+44319600*t+138318400*n+43839640*m-55095209*v<=0/\
  -34612038400+2880*back+3072*boost-712000*db-905920*dt-113280*du+1040000*g-769600*ix-435615*j-702000*l+110400*t+337975*n+102310*m-137906*v<=0)/\
  (-3454068521600+297680*back+309392*boost-70232000*db-89869120*dt-11302080*du+102400000*g-76185600*ix-42316940*j-69120000*l+11004400*t+33265100*n+9716960*m-13792501*v<=0/\
  (-3449923369600+208080*back+283152*boost-79192000*db-96262720*dt-11244480*du+118400000*g-83353600*ix-54100140*j-79920000*l+11036400*t+38193100*n+13845760*m-13438781*v<=0/\
  -864471929600+54080*back+71552*boost-19592000*db-23926720*dt-2820480*du+29200000*g-20673600*ix-13247015*j-19710000*l+2766400*t+9434975*n+3383510*m-3376906*v<=0))))/\
  (((-3464174326400+224720*back+289168*boost-77528000*db-95132480*dt-11312320*du+115200000*g-82022400*ix-51861260*j-77760000*l+11087600*t+37277900*n+13199840*m-13569029*v<=0/\
  -13881833897600+950480*back+1173712*boost-304952000*db-376944320*dt-45378880*du+451200000*g-323961600*ix-200573840*j-304560000*l+44428400*t+146273600*n+50625560*m-54588761*v<=0)/\
  (-138868572800+9680*back+11792*boost-3032000*db-3757120*dt-454080*du+4480000*g-3225600*ix-1982540*j-3024000*l+444400*t+1453100*n+498560*m-546781*v<=0/\
  (-868241926400+62720*back+74368*boost-18728000*db-23324480*dt-2840320*du+27600000*g-19982400*ix-12098135*j-18630000*l+2777600*t+8959775*n+3015590*m-3427154*v<=0/\
  -13891860982400+1021520*back+1195088*boost-297848000*db-371903680*dt-45453120*du+438400000*g-318278400*ix-191206160*j-295920000*l+44431600*t+142366400*n+47412440*m-54901489*v<=0)))/\
  ((-555472323200+42320*back+48208*boost-11768000*db-14770880*dt-1817920*du+17280000*g-12614400*ix-7457360*j-11664000*l+1775600*t+5614400*n+1826840*m-2200529*v<=0/\
  -867610313600+67280*back+75632*boost-18272000*db-22995520*dt-2839680*du+26800000*g-19617600*ix-11501615*j-18090000*l+2772400*t+8708975*n+2797910*m-3441121*v<=0)/\
  (-3466661417600+278480*back+304912*boost-72152000*db-91296320*dt-11346880*du+105600000*g-77721600*ix-44791340*j-71280000*l+11068400*t+34321100*n+10722560*m-13781261*v<=0/\
  (-13856569385600+1132880*back+1224272*boost-286712000*db-363785920*dt-45353280*du+419200000*g-309369600*ix-176713040*j-282960000*l+44220400*t+136241600*n+41918360*m-55147441*v<=0/\
  -13831383593600+1171280*back+1233232*boost-282872000*db-360931520*dt-45263680*du+412800000*g-306297600*ix-171764240*j-278640000*l+44092400*t+134129600*n+39907160*m-55169921*v<=0)))))\/(8030450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0))
include c stamp in
theorem closeTier2Rows (tight:(D.n0:ℚ)+D.n1+D.n3<=24100) :
 Tier2Rows ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree ix
  back (ucL D t) l k boost:=
 ⟨(g5D107 c).resolve_right (stamp.g2 tight)⟩
structure Tier3Rows (t n m v db dt du ix back j l g boost : ℚ) : Prop where
 g5D53:((-1736378558864+127690*back+149386*boost-37231000*db-46487960*dt-5681640*du+54800000*g-39784800*ix-23850018*j-36990000*l+5553950*t+17740932*n+5900935*m-6764018*v<=0/\
  (-868083805632+64980*back+75012*boost-18502000*db-23162320*dt-2840880*du+27200000*g-19801600*ix-11776219*j-18360000*l+2775900*t+8808041*n+2896630*m-3379859*v<=0/\
  -1735746946064+132250*back+150650*boost-36775000*db-46159000*dt-5681000*du+54000000*g-39420000*ix-23253018*j-36450000*l+5548750*t+17490132*n+5682775*m-6753618*v<=0))\/(7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))
 g5D54:(-868090555632+64980*back+75012*boost-18502000*db-23162320*dt-2840880*du+27200000*g-19801600*ix-11776219*j-18360000*l+2775900*t+8808041*n+2896630*m-3379859*v<=0\/(7830450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))
 g5D55:(-1734289962864+136890*back+151866*boost-36311000*db-45820760*dt-5676840*du+53200000*g-39048800*ix-22648658*j-35910000*l+5539950*t+17234932*n+5453375*m-6736018*v<=0\/(7830450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))
 g5D56:((-1731967109264+141610*back+153034*boost-35839000*db-45473240*dt-5669160*du+52400000*g-38671200*ix-22036938*j-35370000*l+5527550*t+16975332*n+5212735*m-6711218*v<=0/\
  -865248928032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-10864159*j-17550000*l+2760000*t+8421941*n+2544100*m-3348059*v<=0)\/(7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))
 g5D57:((-1731967109264+141610*back+153034*boost-35839000*db-45473240*dt-5669160*du+52400000*g-38671200*ix-22036938*j-35370000*l+5527550*t+16975332*n+5212735*m-6711218*v<=0/\
  (-865248928032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-10864159*j-17550000*l+2760000*t+8421941*n+2544100*m-3348059*v<=0/\
  -1728818885264+146410*back+154154*boost-35359000*db-45116440*dt-5657960*du+51600000*g-38287200*ix-21417858*j-34830000*l+5511550*t+16711332*n+4960855*m-6679218*v<=0))\/(7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))
 g5D58:((-1731980609264+141610*back+153034*boost-35839000*db-45473240*dt-5669160*du+52400000*g-38671200*ix-22036938*j-35370000*l+5527550*t+16975332*n+5212735*m-6711218*v<=0/\
  -865255678032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-10864159*j-17550000*l+2760000*t+8421941*n+2544100*m-3348059*v<=0)\/(7830450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))
 g5D59:((-1731980609264+141610*back+153034*boost-35839000*db-45473240*dt-5669160*du+52400000*g-38671200*ix-22036938*j-35370000*l+5527550*t+16975332*n+5212735*m-6711218*v<=0/\
  (-865255678032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-10864159*j-17550000*l+2760000*t+8421941*n+2544100*m-3348059*v<=0/\
  -1728832385264+146410*back+154154*boost-35359000*db-45116440*dt-5657960*du+51600000*g-38287200*ix-21417858*j-34830000*l+5511550*t+16711332*n+4960855*m-6679218*v<=0))\/(7830450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))
 g5D60:(-865248928032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-10864159*j-17550000*l+2760000*t+8421941*n+2544100*m-3348059*v<=0\/(7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))
 g5D61:(-865255678032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-10864159*j-17550000*l+2760000*t+8421941*n+2544100*m-3348059*v<=0\/(7830450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))
 g5D62:(-863465098432+74420*back+77348*boost-17558000*db-22467280*dt-2825520*du+25600000*g-19046400*ix-10552779*j-17280000*l+2751100*t+8288841*n+2415350*m-3330259*v<=0\/(7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))
 g5D63:(-863471848432+74420*back+77348*boost-17558000*db-22467280*dt-2825520*du+25600000*g-19046400*ix-10552779*j-17280000*l+2751100*t+8288841*n+2415350*m-3330259*v<=0\/(7830450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))
 g5D64:((((((-1733313238800+114490*back+145306*boost-38551000*db-47419160*dt-5662440*du+57200000*g-40840800*ix-25646170*j-38610000*l+5547950*t+18523300*n+6513655*m-6775650*v<=0/\
  -1733240174864+114490*back+145306*boost-38551000*db-47419160*dt-5662440*du+57200000*g-40840800*ix-25596858*j-38610000*l+5547950*t+18466932*n+6487975*m-6752018*v<=0)/\
  (-867180298400+58320*back+73008*boost-19168000*db-23634880*dt-2833920*du+28400000*g-20334400*ix-12679935*j-19170000*l+2775600*t+9202525*n+3211540*m-3391075*v<=0/\
  -867143766432+58320*back+73008*boost-19168000*db-23634880*dt-2833920*du+28400000*g-20334400*ix-12655159*j-19170000*l+2775600*t+9174341*n+3198580*m-3379259*v<=0))/\
  ((-1735198237200+118810*back+146714*boost-38119000*db-47118040*dt-5672360*du+56400000*g-40495200*ix-25071730*j-38070000*l+5553550*t+18285700*n+6329695*m-6786850*v<=0/\
  -1735125173264+118810*back+146714*boost-38119000*db-47118040*dt-5672360*du+56400000*g-40495200*ix-25021938*j-38070000*l+5553550*t+18229332*n+6303535*m-6763218*v<=0)/\
  (-34716523200+2420*back+2948*boost-758000*db-939280*dt-113520*du+1120000*g-806400*ix-495635*j-756000*l+111100*t+363305*n+124670*m-135795*v<=0/\
  -867876548032+60500*back+73700*boost-18950000*db-23482000*dt-2838000*du+28000000*g-20160000*ix-12365859*j-18900000*l+2777500*t+9054441*n+3103550*m-3383059*v<=0)))/\
  (((-1736244365200+123210*back+148074*boost-37679000*db-46807640*dt-5678760*du+55600000*g-40143200*ix-24489930*j-37530000*l+5555550*t+18043700*n+6134495*m-6790850*v<=0/\
  -1736171301264+123210*back+148074*boost-37679000*db-46807640*dt-5678760*du+55600000*g-40143200*ix-24439658*j-37530000*l+5555550*t+17987332*n+6107855*m-6767218*v<=0)/\
  (-868226426400+62720*back+74368*boost-18728000*db-23324480*dt-2840320*du+27600000*g-19982400*ix-12098135*j-18630000*l+2777600*t+8960525*n+3016340*m-3395075*v<=0/\
  -868189894432+62720*back+74368*boost-18728000*db-23324480*dt-2840320*du+27600000*g-19982400*ix-12072879*j-18630000*l+2777600*t+8932341*n+3002900*m-3383259*v<=0))/\
  ((-1736451622800+127690*back+149386*boost-37231000*db-46487960*dt-5681640*du+54800000*g-39784800*ix-23900770*j-36990000*l+5553950*t+17797300*n+5928055*m-6787650*v<=0/\
  -1736378558864+127690*back+149386*boost-37231000*db-46487960*dt-5681640*du+54800000*g-39784800*ix-23850018*j-36990000*l+5553950*t+17740932*n+5900935*m-6764018*v<=0)/\
  (-868120337600+64980*back+75012*boost-18502000*db-23162320*dt-2840880*du+27200000*g-19801600*ix-11801715*j-18360000*l+2775900*t+8836225*n+2910310*m-3391675*v<=0/\
  -868083805632+64980*back+75012*boost-18502000*db-23162320*dt-2840880*du+27200000*g-19801600*ix-11776219*j-18360000*l+2775900*t+8808041*n+2896630*m-3379859*v<=0))))/\
  ((((-69432800400+5290*back+6026*boost-1471000*db-1846360*dt-227240*du+2160000*g-1576800*ix-932170*j-1458000*l+221950*t+701860*n+228415*m-271090*v<=0/\
  -1735746946064+132250*back+150650*boost-36775000*db-46159000*dt-5681000*du+54000000*g-39420000*ix-23253018*j-36450000*l+5548750*t+17490132*n+5682775*m-6753618*v<=0)/\
  (-867594813600+67280*back+75632*boost-18272000*db-22995520*dt-2839680*du+26800000*g-19617600*ix-11501615*j-18090000*l+2772400*t+8709725*n+2798660*m-3384675*v<=0/\
  -867558281632+67280*back+75632*boost-18272000*db-22995520*dt-2839680*du+26800000*g-19617600*ix-11475879*j-18090000*l+2772400*t+8681541*n+2784740*m-3372859*v<=0))/\
  ((-1734349526800+136890*back+151866*boost-36311000*db-45820760*dt-5676840*du+53200000*g-39048800*ix-22700370*j-35910000*l+5539950*t+17291300*n+5481455*m-6759650*v<=0/\
  -1734276462864+136890*back+151866*boost-36311000*db-45820760*dt-5676840*du+53200000*g-39048800*ix-22648658*j-35910000*l+5539950*t+17234932*n+5453375*m-6736018*v<=0)/\
  (-866649854400+69620*back+76228*boost-18038000*db-22824080*dt-2836720*du+26400000*g-19430400*ix-11197835*j-17820000*l+2767100*t+8581025*n+2681390*m-3374075*v<=0/\
  -866613322432+69620*back+76228*boost-18038000*db-22824080*dt-2836720*du+26400000*g-19430400*ix-11171859*j-17820000*l+2767100*t+8552841*n+2667230*m-3362259*v<=0)))/\
  (((-1732040173200+141610*back+153034*boost-35839000*db-45473240*dt-5669160*du+52400000*g-38671200*ix-22089130*j-35370000*l+5527550*t+17031700*n+5241295*m-6734850*v<=0/\
  -1731967109264+141610*back+153034*boost-35839000*db-45473240*dt-5669160*du+52400000*g-38671200*ix-22036938*j-35370000*l+5527550*t+16975332*n+5212735*m-6711218*v<=0)/\
  (-34611418400+2880*back+3072*boost-712000*db-905920*dt-113280*du+1040000*g-769600*ix-435615*j-702000*l+110400*t+338005*n+102340*m-134395*v<=0/\
  -865248928032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-10864159*j-17550000*l+2760000*t+8421941*n+2544100*m-3348059*v<=0))/\
  ((-1728891949200+146410*back+154154*boost-35359000*db-45116440*dt-5657960*du+51600000*g-38287200*ix-21470530*j-34830000*l+5511550*t+16767700*n+4989895*m-6702850*v<=0/\
  -1728818885264+146410*back+154154*boost-35359000*db-45116440*dt-5657960*du+51600000*g-38287200*ix-21417858*j-34830000*l+5511550*t+16711332*n+4960855*m-6679218*v<=0)/\
  (-863501630400+74420*back+77348*boost-17558000*db-22467280*dt-2825520*du+25600000*g-19046400*ix-10579235*j-17280000*l+2751100*t+8317025*n+2429990*m-3342075*v<=0/\
  -863465098432+74420*back+77348*boost-17558000*db-22467280*dt-2825520*du+25600000*g-19046400*ix-10552779*j-17280000*l+2751100*t+8288841*n+2415350*m-3330259*v<=0)))))\/(7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))
include c stamp in
theorem closeTier3Rows :
 Tier3Rows ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree ix
  back (ucL D t) l k boost:=
 ⟨(g5D53 c).resolve_right (stamp.g3b),
  (g5D54 c).resolve_right (stamp.g3a),
  (g5D55 c).resolve_right (stamp.g3a),
  (g5D56 c).resolve_right (stamp.g3b),
  (g5D57 c).resolve_right (stamp.g3b),
  (g5D58 c).resolve_right (stamp.g3a),
  (g5D59 c).resolve_right (stamp.g3a),
  (g5D60 c).resolve_right (stamp.g3b),
  (g5D61 c).resolve_right (stamp.g3a),
  (g5D62 c).resolve_right (stamp.g3b),
  (g5D63 c).resolve_right (stamp.g3a),
  (g5D64 c).resolve_right (stamp.g3b)⟩
structure TaperRows (t n m v db dt du ix back j l g boost : ℚ) : Prop where
 g5D69:(-6943071784256+529000*back+602600*boost-147100000*db-184636000*dt-22724000*du+216000000*g-157680000*ix-94251427*j-143680000*l+22195000*t+69960528*n+23970455*m-27014472*v<=0\/(8030450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))
 g5D70:(-865249928032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-11097139*j-17210000*l+2760000*t+8421941*n+2777080*m-3348059*v<=0\/(7805450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))
 g5D71:(-6915283541056+585640*back+616616*boost-141436000*db-180465760*dt-22631840*du+206400000*g-153148800*ix-87665875*j-136480000*l+22046200*t+66845328*n+21837863*m-26716872*v<=0\/(7805450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))
 g5D72:((-6937073851456+547560*back+607464*boost-145244000*db-183283040*dt-22707360*du+212800000*g-156195200*ix-92078075*j-141280000*l+22159800*t+68939728*n+23296943*m-26944072*v<=0/\
  -865244928032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-11097139*j-17210000*l+2760000*t+8421941*n+2777080*m-3348059*v<=0)\/(7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))
 g5D73:((-6927836437056+566440*back+612136*boost-143356000*db-181892960*dt-22676640*du+209600000*g-154684800*ix-89882891*j-138880000*l+22110200*t+67901328*n+22586079*m-26844872*v<=0/\
  -865244928032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-11097139*j-17210000*l+2760000*t+8421941*n+2777080*m-3348059*v<=0)\/(7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))
 g5D74:(-865244928032+72000*back+76800*boost-17800000*db-22648000*dt-2832000*du+26000000*g-19240000*ix-11097139*j-17210000*l+2760000*t+8421941*n+2777080*m-3348059*v<=0\/(7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))
 g5D75:(-6915243541056+585640*back+616616*boost-141436000*db-180465760*dt-22631840*du+206400000*g-153148800*ix-87665875*j-136480000*l+22046200*t+66845328*n+21837863*m-26716872*v<=0\/(7655450-75*db-75*dt-75*ix-50*j-25*t-83*n-33*m+67*v < 0\/24100-n-m-v < 0))
include tcost stamp44 in
theorem closeTaperRows :
 TaperRows ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree ix
  back (ucL D t) l k boost:=
 ⟨(g5D69 tcost).resolve_right (stamp44.g4a),
  (g5D70 tcost).resolve_right (stamp44.g4b),
  (g5D71 tcost).resolve_right (stamp44.g4b),
  (g5D72 tcost).resolve_right (stamp44.g4c),
  (g5D73 tcost).resolve_right (stamp44.g4c),
  (g5D74 tcost).resolve_right (stamp44.g4c),
  (g5D75 tcost).resolve_right (stamp44.g4c)⟩
end
/-- All 45 conclusions use the same price floor. The two pole books may
    have different coefficients, funds and multiplicities. -/
def LevelRows (D:ubN) (r t u:K[X]) (ix:ℕ):Prop:=
 let k₀:=-threshold D r t u ix/12000000
 let row:=fun R:ℚ->ℚ->ℚ->ℚ->ℚ->ℚ->ℚ->ℚ->ℚ->ℚ->ℚ->ℚ->ℚ->Prop =>
  R ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree ix
   (back49 D r t u+(u.natDegree+9*t.natDegree):ℕ) (ucL D t) 0 k₀ (ukG t)
 row CenterRows/\row Tier2Rows/\row Tier3Rows/\row TaperRows
theorem readoutRows (ordinary:Readout D r t u ix 40500 0)
 (taper:Readout D r t u ix 44000 18000000)
 (ar:Area D) (diag:uz2 (N47.H D) D.n0 D.n1 D.n3 (span D r t ix))
 (tight:(D.n0:ℚ)+D.n1+D.n3<=24100) :
 LevelRows D r t u ix:=by
 obtain ⟨_,_,_,_,_,_,c,s⟩:=ordinary
 obtain ⟨_,_,_,_,_,_,tc,ts⟩:=taper
 have sm:Ledger.bad D<=42000:=by
  apply Nat.le_trans (m:=24100) _ (by decide)
  unfold Ledger.bad
  exact_mod_cast tight
 exact ⟨closeCenterRows c s ar diag sm,closeTier2Rows c s tight,closeTier3Rows c s,
  closeTaperRows tc ts⟩
def ReadoutAt (D:ubN) (r t u:K[X]) (ix mark:ℕ) (extra thr:ℚ):Prop:=
 let k₀:=-thr/12000000
 ∃ q h ds yy F E:ℚ,
  Cost ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree ix
   (back49 D r t u+(u.natDegree+9*t.natDegree):ℕ) (ucL D t) 0 k₀ (ukG t)
   (Ledger.zbu D t) q h ds yy F E extra/\Guard D r t ix mark 0 ds yy F E
include ct tp cap lo eq in
theorem fromBillsAt (thr:ℚ) (ready:zGc D ix) (records:ugW D U P S r t u ix loss)
 (res : ∀ n:ugW.Normal D t,u3g D t n.G)
 (pair : ∀ i ∈ U,∀ j ∈ U,i≠j->IsCoprime t (P i*S j+P j*S i))
 (many:limit+1+4*t.natDegree < U.card)
 (bills : ∀ i ∈ U,8100000*(l i:ℚ) ≤ thr+
  12000000*((EuclideanDomain.gcd (S i) (P i)).natDegree:ℚ))
 (hits : ∀ i ∈ U,1476740 ≤ ((uff D (P i) (S i*t) t) \ C).card+l i+ucL D t/\l i ≤ D.n0) :
 ReadoutAt D r t u ix 40500 0 thr/\ReadoutAt D r t u ix 44000 18000000 thr:=by
 obtain ⟨V,sub,sz,A,B,g₁,a,_,clean⟩:=uBAG ct tp res records pair
 obtain ⟨b⟩:=a.ledger ct cap ready C lo
 obtain ⟨b'⟩:=a.taper44 ct cap ready C lo
 obtain ⟨M,w⟩:=udI.ground (U:=V) (D:=D) (P:=A) (S:=B) (r:=r) (t:=t) (u:=u) (g:=g₁)
 have size:limit+1 < V.card:=by omega
 have fit (i:K) (hi:i ∈ V) :
  1476740<=Ledger.good D A B t i C+l i+ucL D t/\l i<=D.n0:=by
  obtain ⟨ok,le⟩:=hits i (sub hi)
  exact ⟨ok.trans (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_le_card
   (Finset.sdiff_subset_sdiff (clean i hi).2 (Finset.Subset.refl _))) _) _),le⟩
 let k:=fun i => (EuclideanDomain.gcd (S i) (P i)).natDegree
 have paid:=haveFloorAt thr (U:=V) (k:=k) (l:=l) (fun i hi => bills i (sub hi))
 have sd (i:K) (hi:i ∈ V):k i+(B i).natDegree<=r.natDegree:=(clean i hi).1
 obtain ⟨c,s⟩:=regularGuard a w ct tp cap lo eq size fit sd paid b le_rfl
 obtain ⟨c',s'⟩:=taperGuard a w ct tp cap lo eq size fit sd paid b' le_rfl
 exact ⟨⟨_,_,_,_,_,_,c,s⟩,⟨_,_,_,_,_,_,c',s'⟩⟩
def LevelRowsAt (D:ubN) (r t u:K[X]) (ix:ℕ) (thr:ℚ):Prop:=
 let k₀:=-thr/12000000
 let row:=fun R:ℚ->ℚ->ℚ->ℚ->ℚ->ℚ->ℚ->ℚ->ℚ->ℚ->ℚ->ℚ->ℚ->Prop =>
  R ((D.W_F:ℚ)-5242874) D.n0 D.n1 D.n3 r.natDegree t.natDegree u.natDegree ix
   (back49 D r t u+(u.natDegree+9*t.natDegree):ℕ) (ucL D t) 0 k₀ (ukG t)
 row CenterRows/\row Tier2Rows/\row Tier3Rows/\row TaperRows
theorem readoutRowsAt (thr:ℚ) (ordinary:ReadoutAt D r t u ix 40500 0 thr)
 (taper:ReadoutAt D r t u ix 44000 18000000 thr)
 (ar:Area D) (diag:uz2 (N47.H D) D.n0 D.n1 D.n3 (span D r t ix))
 (tight:(D.n0:ℚ)+D.n1+D.n3<=24100) :
 LevelRowsAt D r t u ix thr:=by
 obtain ⟨_,_,_,_,_,_,c,s⟩:=ordinary
 obtain ⟨_,_,_,_,_,_,tc,ts⟩:=taper
 have sm:Ledger.bad D<=42000:=by
  apply Nat.le_trans (m:=24100) _ (by decide)
  unfold Ledger.bad
  exact_mod_cast tight
 exact ⟨closeCenterRows c s ar diag sm,closeTier2Rows c s tight,closeTier3Rows c s,
  closeTaperRows tc ts⟩
end ProximityPrize.SubmissionBinaryLower.ucD.uc3.udI.Pole77
end
