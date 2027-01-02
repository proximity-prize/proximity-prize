import ProximityPrize.SubmissionBinaryLower.HasseEliminantRoot6407
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
namespace u1T
abbrev A:ℕ:=ubx.A
abbrev uhQ:=ubx.uhQ
abbrev un4:= @ubx.un4
end u1T
namespace leP
end leP
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.fmf
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open ubl
open ubi ubw ucq
open lK uf8 uck ucK ucU
open ucZ blQ BCHKSSubstitutionVanish Fe.Gl
open u1T (A)
open ubx (ufs linePow)
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 3000
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
private abbrev m:ℕ:=507
private abbrev s:ℕ:=360
private abbrev W:ℕ:=2*m*A-1
private abbrev eLt:ℕ:=5*wY-1
private abbrev eLs:ℕ:=5872020
private abbrev aw3 (q:ℕ):ℕ:=q*max (W/(wY-1)) (s+2*m)
private abbrev B:ℕ:=(W+s*(eLs-(wY-1)))/wY
private abbrev eyX (q:ℕ):ℕ:=(s+1)*(1902+q)+aw3 q
lemma eh1 {w xWt yWt d q T:ℕ} (n:1< w) (k:xWt<=yWt)
  (cap:q*(yWt/(w-1))<=T+1):
  agu w xWt d q T<=agu w yWt d q T:=by
 have g:=(Nat.mul_le_mul_left q (Nat.div_le_div_right k)).trans cap
 rw[<-u25 w xWt d q T n g,<-u25 w yWt d q T n cap]
 apply Int.ofNat_le.mpr
 let m (e:KerDIdx w xWt d):KerDIdx w yWt d:=by
  refine⟨e.1,?_⟩
  rcases e with ⟨⟨a,b,c,f⟩,o⟩
  have h:=(uew w xWt d (by omega) a b c f).mp o
  exact(uew w yWt d (by omega) a b c f).mpr ⟨h.1,h.2.1,h.2.2.trans k⟩
 let l (e:aCU w xWt d q T):aCU w yWt d q T:=⟨m e.1,e.2⟩
 apply Fintype.card_le_of_injective l
 rintro⟨e,i⟩ ⟨f,j⟩ h
 have p:e=f:=Subtype.ext (congrArg (fun z:aCU w yWt d q T=>z.1.val) h)
 subst f
 exact congrArg (Sigma.mk e) (Fin.ext (congrArg (fun z:aCU w yWt d q T=>z.2.val) h))
open Sf
set_option maxRecDepth 8000
private lemma aAK:udw wY W s=148327334586483/\aoK wY W s=86612302617671124:=by
 rw[aue,aAL];decide +kernel
private lemma hXJ:udw wY (W-5242874) (s-1)=146853213888340/\aoK wY (W-5242874) (s-1)=85461114190870500:=by
 rw[aue,aAL];decide +kernel
private lemma m2Z:udw wY (W-5243552) (s-1)=146853062311948/\aoK wY (W-5243552) (s-1)=85460993491361928:=by
 rw[aue,aAL];decide +kernel
private lemma m3a:udw wY (W-5244340) (s-1)=146852886143516/\aoK wY (W-5244340) (s-1)=85460853209337216:=by
 rw[aue,aAL];decide +kernel
private lemma m3b:udw wY (W-5245254) (s-1)=146852681806020/\aoK wY (W-5245254) (s-1)=85460690496430380:=by
 rw[aue,aAL];decide +kernel
private lemma m3c:udw wY (W-5246316) (s-1)=146852444381052/\aoK wY (W-5246316) (s-1)=85460501436138192:=by
 rw[aue,aAL];decide +kernel
private lemma m3d:udw wY (W-5247550) (s-1)=146852168503076/\aoK wY (W-5247550) (s-1)=85460281755911676:=by
 rw[aue,aAL];decide +kernel
private lemma m3e:udw wY (W-5248982) (s-1)=146851848359428/\aoK wY (W-5248982) (s-1)=85460026827156108:=by
 rw[aue,aAL];decide +kernel
private lemma m3f:udw wY (W-5250646) (s-1)=146851476348932/\aoK wY (W-5250646) (s-1)=85459730597093772:=by
 rw[aue,aAL];decide +kernel
private lemma m3g:udw wY (W-5252578) (s-1)=146851044423284/\aoK wY (W-5252578) (s-1)=85459386656901204:=by
 rw[aue,aAL];decide +kernel
private lemma m2x:udw wY (W-5254822) (s-1)=146850542745668/\aoK wY (W-5254822) (s-1)=85458987173571948:=by
 rw[aue,aAL];decide +kernel
private lemma m2y:udw wY (W-5257428) (s-1)=146849960137884/\aoK wY (W-5257428) (s-1)=85458523245962304:=by
 rw[aue,aAL];decide +kernel
private lemma m2z:udw wY (W-5260454) (s-1)=146849283633220/\aoK wY (W-5260454) (s-1)=85457984548745580:=by
 rw[aue,aAL];decide +kernel
private lemma m2A:udw wY (W-5263970) (s-1)=146848497582196/\aoK wY (W-5263970) (s-1)=85457358620320596:=by
 rw[aue,aAL];decide +kernel
private lemma m2B:udw wY (W-5268052) (s-1)=146847584993948/\aoK wY (W-5268052) (s-1)=85456631930948928:=by
 rw[aue,aAL];decide +kernel
private lemma m2C:udw wY (W-5272794) (s-1)=146846524853460/\aoK wY (W-5272794) (s-1)=85455787746480420:=by
 rw[aue,aAL];decide +kernel
private lemma m2D:udw wY (W-5278300) (s-1)=146845293910076/\aoK wY (W-5278300) (s-1)=85454807552536176:=by
 rw[aue,aAL];decide +kernel
private lemma m2E:udw wY (W-5284696) (s-1)=146843863994732/\aoK wY (W-5284696) (s-1)=85453668918234072:=by
 rw[aue,aAL];decide +kernel
private lemma m2F:udw wY (W-5292124) (s-1)=146842203361340/\aoK wY (W-5292124) (s-1)=85452346564326000:=by
 rw[aue,aAL];decide +kernel
private lemma m2G:udw wY (W-5300750) (s-1)=146840274898276/\aoK wY (W-5300750) (s-1)=85450810939014876:=by
 rw[aue,aAL];decide +kernel
private lemma m2H:udw wY (W-5310768) (s-1)=146838035234124/\aoK wY (W-5310768) (s-1)=85449027505863144:=by
 rw[aue,aAL];decide +kernel
private lemma m2I:udw wY (W-5322404) (s-1)=146835433843420/\aoK wY (W-5322404) (s-1)=85446956031701280:=by
 rw[aue,aAL];decide +kernel
private lemma m2J:udw wY (W-5335918) (s-1)=146832412599524/\aoK wY (W-5335918) (s-1)=85444550230582044:=by
 rw[aue,aAL];decide +kernel
private lemma m2K:udw wY (W-5351612) (s-1)=146828903986108/\aoK wY (W-5351612) (s-1)=85441756339597488:=by
 rw[aue,aAL];decide +kernel
private lemma m2L:udw wY (W-5369840) (s-1)=146824828861516/\aoK wY (W-5369840) (s-1)=85438511338650216:=by
 rw[aue,aAL];decide +kernel
private lemma m2M:udw wY (W-5391010) (s-1)=146820096011636/\aoK wY (W-5391010) (s-1)=85434742594407636:=by
 rw[aue,aAL];decide +kernel
private lemma m2N:udw wY (W-5415596) (s-1)=146814599467132/\aoK wY (W-5415596) (s-1)=85430365724027472:=by
 rw[aue,aAL];decide +kernel
private lemma m2O:udw wY (W-5444150) (s-1)=146808215820676/\aoK wY (W-5444150) (s-1)=85425282458883276:=by
 rw[aue,aAL];decide +kernel
private lemma m2P:udw wY (W-5477314) (s-1)=146800801544180/\aoK wY (W-5477314) (s-1)=85419378508289940:=by
 rw[aue,aAL];decide +kernel
private lemma m2Q:udw wY (W-5515830) (s-1)=146792190753156/\aoK wY (W-5515830) (s-1)=85412521779274956:=by
 rw[aue,aAL];decide +kernel
private lemma m2R:udw wY (W-5560562) (s-1)=146782190288308/\aoK wY (W-5560562) (s-1)=85404558460075188:=by
 rw[aue,aAL];decide +kernel
private lemma m2S:udw wY (W-5612514) (s-1)=146770575691380/\aoK wY (W-5612514) (s-1)=85395309815725140:=by
 rw[aue,aAL];decide +kernel
private lemma m2T:udw wY (W-5672850) (s-1)=146757086733876/\aoK wY (W-5672850) (s-1)=85384568627599476:=by
 rw[aue,aAL];decide +kernel
private lemma m2U:udw wY (W-5742924) (s-1)=146741420710140/\aoK wY (W-5742924) (s-1)=85372093852726800:=by
 rw[aue,aAL];decide +kernel
private lemma m2V:udw wY (W-5824308) (s-1)=146723226177564/\aoK wY (W-5824308) (s-1)=85357605639149184:=by
 rw[aue,aAL];decide +kernel
private lemma unE:rankKerD m s=67680018/\tH m s=32049933242:=
 oO _ _ _ _ (by decide +kernel) (by decide +kernel)
private lemma u7i:rankKerD (m-0) (s-1)=67540362/\tH (m-0) (s-1)=31955157178:=
 oO _ _ _ _ (by decide +kernel) (by decide +kernel)
private lemma u7j:rankKerD (m-1) (s-1)=67240449/\tH (m-1) (s-1)=31770638860:=
 oO _ _ _ _ (by decide +kernel) (by decide +kernel)
private lemma ump:rankKerD (m-2) (s-1)=66941255/\tH (m-2) (s-1)=31586848170:=
 oO _ _ _ _ (by decide +kernel) (by decide +kernel)
private lemma umL:rankKerD (m-3) (s-1)=66642780/\tH (m-3) (s-1)=31403783670:=
 oO _ _ _ _ (by decide +kernel) (by decide +kernel)
private lemma nT6 {q k:ℕ} (a:q=1\/q=2) (b:k<=3):
  acu (m-3) (s-1) q (aw3 q)<=acu (m-k) (s-1) q (aw3 q):=by
 rcases a with rfl | rfl<;>interval_cases k<;>
  simp only[acu,u7i.1,u7i.2,u7j.1,u7j.2,ump.1,ump.2,umL.1,umL.2]<;>decide +kernel
private def fy8 (q H:ℕ):ℤ:=
 agu wY W s q (H+aw3 q)-agu wY (W-eLt) (s-1) q (aw3 q)
  - (N:ℤ)*(acu m s q (H+aw3 q)-acu (m-3) (s-1) q (aw3 q))
private lemma scalar {q H:ℕ} (f:q=1\/q=2) (e:126*q+1<=H):0< fy8 q H:=by
 have c:0< fy8 q (126*q+1):=by
  unfold fy8 eLt
  change 0<agu wY W s q (126*q+1+aw3 q)-agu wY (W-5242874) (s-1) q (aw3 q)-(N:ℤ)*(acu m s q (126*q+1+aw3 q)-acu (m-3) (s-1) q (aw3 q))
  simp only[agu,acu,aAK.1,aAK.2,hXJ.1,hXJ.2,unE.1,unE.2,umL.1,umL.2]
  rcases f with rfl | rfl<;>decide +kernel
 let b:ℤ:=(udw wY W s:ℤ)-(N:ℤ)*rankKerD m s
 have a:0<=b:=by dsimp only[b];rw[aAK.1,unE.1];decide +kernel
 have d:fy8 q H=fy8 q (126*q+1)+b*((H:ℤ)-(126*q+1:ℕ)):=by
  unfold fy8 b agu acu
  push_cast
  ring
 rw[d]
 have h:(0:ℤ)<=(H:ℤ)-(126*q+1:ℕ):=sub_nonneg.mpr (by exact_mod_cast e)
 exact add_pos_of_pos_of_nonneg c (mul_nonneg a h)
private lemma nTV {q H WF:ℕ} (f:q=1\/q=2) (e:126*q+1<=H)
  (wf:eLt<=WF) (k:I->ℕ) (h: ∀ i,k i<=3):
  (∑ i,(acu (mult m 0 (k i)) s q (H+aw3 q) -
   acu (mult m 0 (k i)-k i) (s-1) q (H+aw3 q-H))) <
  agu wY W s q (H+aw3 q)-agu wY (W-WF) (s-1) q (H+aw3 q-H):=by
 have l:H+aw3 q-H=aw3 q:=by omega
 have j (i:I):mult m 0 (k i)=m:=by simp[mult]
 simp only[l,j]
 have c:q*((W-eLt)/(wY-1))<=aw3 q+1:=by
  exact(((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W eLt))).trans
   (Nat.mul_le_mul_left q (le_max_left _ _)))).trans (Nat.le_succ _)
 have g:=eh1 (w:=wY) (xWt:=W-WF) (yWt:=W-eLt) (d:=s-1) (q:=q) (T:=aw3 q)
  (by decide) (Nat.sub_le_sub_left wf W) c
 have b:=Finset.sum_le_sum (s:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset I))=>
  sub_le_sub_left (nT6 f (h i)) (acu m s q (H+aw3 q)))
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 simp only[Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul] at b
 have a:=scalar f e
 change 0<_-_-_ at a
 linarith only[g,b,a]
lemma fnI (k:I->ℕ) (S:Finset I):
  (-5*(N:ℤ)<=0-∑ i∈S,charge (k i))/\(0-∑ i∈S,charge (k i)<=(N:ℤ)):=by
 have e (i:I) (_:i∈S):(-1:ℤ)<=charge (k i):=by unfold charge;omega
 have c (i:I) (_:i∈S):charge (k i)<=(5:ℤ):=by unfold charge;omega
 have a:=Finset.sum_le_sum e
 have b:=Finset.sum_le_sum c
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 have d:S.card<=N:=card ▸ Finset.card_le_univ S
 simp only[Finset.sum_const,nsmul_eq_mul] at a b
 omega
private lemma iad {q:ℕ} (a:q=1\/q=2):
  max (eyX q:ℚ) (u1T.uhQ q B (eyX q)) <=
   if q=1 then 3000000000000000000 else 3000000000000000000:=by
 rcases a with rfl | rfl<;>decide +kernel
attribute [local irreducible] Polynomial.resultant in
private lemma k3Z {L:Type} [Field L] [CharP L 2]
  (F G:ContactPoly (Polynomial L)) (d q H U D:ℕ)
  (e:mixed q F<=H) (f:mixed q G<=H+D) (g:H<=U) (j a:ℕ):
  (((resultant F G 1 d).coeff j).coeff a).natDegree<=(d+1)*U+D:=by
 let p:=((resultant F G 1 d).coeff j).coeff a
 change p.natDegree<=_
 by_cases zero:p=0
 ·rw[zero,Polynomial.natDegree_zero]
  exact Nat.zero_le _
 have h:p.coeff p.natDegree≠0:=by
  rw[coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr zero
 have b:=DG.uv9 F G q H (H+D) d e f a j p.natDegree h
 simp only[zero_mul,zero_add,one_mul] at b
 have c:p.natDegree<=(d+1)*H+D:=by
  rw[Nat.add_mul,one_mul]
  clear*-b
  omega
 exact c.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ g) _)
private lemma niT {q:ℕ} (a:q=1\/q=2):
  (if q=1 then (3000000000000000000:ℚ) else 3000000000000000000)<3001000000000000000:=by
 rcases a with rfl | rfl<;>decide +kernel
attribute [local irreducible] ubx.uhQ Polynomial.resultant in
private lemma niU {b c:I->K} {q:ℕ} (C:1<=q)
  (f:Model b c q) (M:wYZ q f.F<=1902)
  (μ σ weight delayCap wfCap:ℕ) (E:f.WF<=wfCap) (Q:1<=σ)
  (wc:q*(weight/(wY-1))<=delayCap+1) (mc:q*(σ+2*μ)<=delayCap+1)
  (B:(weight:ℤ)<2*(μ:ℤ)*A)
  (l:let H:=mixed q f.F
   (∑ i,(acu (mult μ 0 (f.k i)) σ q (H+delayCap) -
    acu (mult μ 0 (f.k i)-f.k i) (σ-1) q (H+delayCap-H))) <
   agu wY weight σ q (H+delayCap)-agu wY (weight-f.WF) (σ-1) q (H+delayCap-H))
  (S:Finset K) (P:K->K[X]) (t:K->Finset I)
  (y: ∀ z∈S,(P z).natDegree<=wY) (p: ∀ z∈S,A<=(t z).card)
  (h: ∀ z∈S,∀ i∈t z,(P z).eval (BinaryIRSProfile.domain i)=b i+z^q*c i)
  (J: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (D: ∀ z∈S,ufs b c (t z)):
  let β:=(weight+σ*(wfCap-(wY-1)))/wY
  let u:=(σ+1)*(1902+q)+delayCap
  (S.card:ℚ)<=max (u:ℚ) (u1T.uhQ q β u):=by
 classical
 let H:=mixed q f.F
 let T:=H+delayCap
 have O:H<=1902+q:=(dhx q f.F).trans (by rw[f.slope,mul_one];omega)
 have U:H<=T:=Nat.le_add_right _ _
 have r:T-H=delayCap:=by omega
 have x:q*(weight/(wY-1))<=T-H+1:=by rwa [r]
 have v i:q*(σ+2*mult μ 0 (f.k i))<=T-H+1:=by
  simpa only[r,mult,Nat.sub_zero,Nat.mul_zero,Nat.add_zero] using mc
 have g:(weight:ℤ)<(2*(μ:ℤ)+3*0)*A-0*(0-(-5*(N:ℤ))):=by simpa only[mul_zero,zero_mul,add_zero,sub_zero] using B
 obtain⟨G,proper,gW,gT,_,each⟩:=hRi (W:=weight) (s:=σ) (m:=μ) (d:=0) (A:=A)
  (by decide:1< wY) Q U (Nat.zero_le μ)
  BinaryIRSProfile.domain (linePow b c q) (ubx.ugF b c q)
  f.k f.fc f.F f.eq f.fw rfl f.slope f.invariant f.irreducible f.lifted f.ord f.exactOrd
  x v l 0 (-5*(N:ℤ)) (N:ℤ) g
 let R:=resultant f.F G 1 σ
 have e:=uu4 f.F G wY f.WF weight 1 σ f.fw.le gW (by simpa using f.lower)
 have o:tG R wY<=weight+σ*(f.WF-(wY-1)):=by
  simpa only[R,Nat.one_mul] using e
 have room:=o.trans
  (Nat.add_le_add_left (Nat.mul_le_mul_left σ (Nat.sub_le_sub_right E (wY-1))) weight)
 have V:R.natDegree<=(weight+σ*(wfCap-(wY-1)))/wY:=by
  have n:R.coeff R.natDegree≠0:=by
   rw[coeff_natDegree]
   exact leadingCoeff_ne_zero.mpr proper
  have wr:=ukg R wY R.natDegree n
  apply(Nat.le_div_iff_mul_le (by decide:0< wY)).mpr
  rw[Nat.mul_comm]
  exact(Nat.le_add_left _ _).trans (wr.trans room)
 have w j a:((R.coeff j).coeff a).natDegree<=(σ+1)*(1902+q)+delayCap:=
  k3Z f.F G σ q H (1902+q) delayCap le_rfl gT O j a
 have L z (hz:z∈S):triEval R z (P z)=0:=by
  obtain⟨low,upper⟩:=fnI f.k (t z)
  exact(each z (P z) (t z) (y z hz) (p z hz)
   (fun i E=>by simpa only[ubx.udz] using h z hz i E)
   (J z hz) low upper).1
 exact u1T.un4 b c q C R _ _ proper V w
  S P t y L p h D
lemma lXl {a b:I->K} {q:ℕ} (l:q=1\/q=2)
  (f:Model a b q) (j:wYZ q f.F<=1902)
  (t:5242874<=f.WF) (p:f.WF<=5872020) (e:126*q+1<=mixed q f.F)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY) (g: ∀ z∈S,A<=(Az z).card)
  (d: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=a i+z^q*b i)
  (o: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (n: ∀ z∈S,ufs a b (Az z)):
  S.card<3001000000000000000:=by
 have h:1<=q:=by clear*-l;omega
 have r i:=bg7.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have c:=nTV l e t f.k r
 have v:q*(W/(wY-1))<=aw3 q+1:=
  (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
 have u:q*(s+2*m)<=aw3 q+1:=
  (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
 apply(Nat.cast_lt (α:=ℚ)).mp
 refine lt_of_le_of_lt ?_ (niT l)
 refine le_trans ?_ (iad l)
 exact niU h f j m s W (aw3 q) eLs p (by decide) v u
  (by decide +kernel) c S P Az deg g d o n
def ajN (a b q H:ℕ):ℤ:=
 agu wY W s q (H+aw3 q)-agu wY (W-b) (s-1) q (aw3 q)-
  ((N:ℤ)-(a:ℤ))*(acu m s q (H+aw3 q)-acu (m-2) (s-1) q (aw3 q))-
  (a:ℤ)*(acu m s q (H+aw3 q)-acu (m-3) (s-1) q (aw3 q))
private def umX (q:ℕ):ℤ:=if q=1 then 243157800 else 486017125
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200
private lemma k35 {q H:ℕ} (e f c:ℕ) (d:ℤ) (h:0<ajN e f q ((c*q+1))+(d:ℤ)*umX q)
  (k:q=1\/q=2) (j:(c*q+1)<=H):
  0< ajN e f q H+(d:ℤ)*umX q:=by
 let b:ℤ:=(udw wY W s:ℤ)-(N:ℤ)*rankKerD m s
 have a:0<=b:=by dsimp only[b];rw[aAK.1,unE.1];decide +kernel
 have g:ajN e f q H+(d:ℤ)*umX q=ajN e f q ((c*q+1))+(d:ℤ)*umX q+b*((H:ℤ)-((c*q+1):ℕ)):=by
  unfold ajN b agu acu
  push_cast
  ring
 rw[g]
 exact add_pos_of_pos_of_nonneg h
  (mul_nonneg a (sub_nonneg.mpr (by exact_mod_cast j)))
private lemma k3P {q j:ℕ} (a:q=1\/q=2) (b:j<=3):
  acu (m-2) (s-1) q (aw3 q)-acu (m-j) (s-1) q (aw3 q) <=
   (if j=3 then umX q else 0)
   - (if j=0 then 2*umX q else 0)-(if j=1 then umX q else 0):=by
 rcases a with rfl|rfl<;>interval_cases j<;>
  simp only[acu,u7i.1,u7i.2,u7j.1,u7j.2,ump.1,ump.2,umL.1,umL.2]<;>decide +kernel
private lemma uw2 {q H WF:ℕ} (g:ℤ) (e:ℕ)
  (n:0<ajN 0 e q (40*q+1)+(g:ℤ)*umX q)
  (u:q=1\/q=2) (p:40*q+1<=H) (wf:e<=WF) (k:I->ℕ) (y:∀ i,k i<=3)
  (l:g+((Finset.univ.filter fun i=>k i=3).card:ℤ)<=
   2*((Finset.univ.filter fun i=>k i=0).card:ℤ)+(Finset.univ.filter fun i=>k i=1).card):
  (∑ i,(acu (mult m 0 (k i)) s q (H+aw3 q)-
   acu (mult m 0 (k i)-k i) (s-1) q (H+aw3 q-H)))<
   agu wY W s q (H+aw3 q)-agu wY (W-WF) (s-1) q (H+aw3 q-H):=by
 have z:H+aw3 q-H=aw3 q:=by omega
 have A (i:I):mult m 0 (k i)=m:=by simp[mult]
 simp only[z,A]
 let a:=acu m s q (H+aw3 q)-acu (m-2) (s-1) q (aw3 q)
 let c:=umX q
 have v:0<=c:=by rcases u with rfl|rfl<;>decide +kernel
 have t (i:I):
   acu m s q (H+aw3 q)-acu (m-k i) (s-1) q (aw3 q)<=
    a+(if k i=3 then c else 0)-(if k i=0 then 2*c else 0)-(if k i=1 then c else 0):=by
  have x:=k3P u (y i)
  dsimp only[a,c]
  linarith only[x]
 have f:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i (_:i∈(Finset.univ:Finset I))=>t i)
 conv_rhs at f =>
  rw[Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,
   <-Finset.sum_filter,<-Finset.sum_filter,<-Finset.sum_filter]
 have card:Fintype.card I=N:=by rw[BinaryIRSProfile.card_index];rfl
 simp only[Finset.sum_const,nsmul_eq_mul,Finset.card_univ,card] at f
 have r:=mul_le_mul_of_nonneg_right l v
 have j:(∑ i:I,(acu m s q (H+aw3 q)-acu (m-k i) (s-1) q (aw3 q))) <=
   (N:ℤ)*a-(g:ℤ)*c:=by
  linarith only[f,r]
 have o:q*((W-e)/(wY-1))<=aw3 q+1:=
  ((Nat.mul_le_mul_left q (Nat.div_le_div_right (Nat.sub_le W e))).trans
   (Nat.mul_le_mul_left q (le_max_left _ _))).trans (Nat.le_succ _)
 have h:=eh1 (w:=wY) (xWt:=W-WF) (yWt:=W-e) (d:=s-1) (q:=q) (T:=aw3 q)
  (by decide) (Nat.sub_le_sub_left wf W) o
 have b:=k35 0 e 40 g n u p
 unfold ajN at b
 dsimp only[a,c] at j
 push_cast at b
 linarith only[j,h,b]
private lemma nvG {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5242874 q (40*q+1)+(117143:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,hXJ.1,hXJ.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nvH {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5243552 q (40*q+1)+(116749:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2Z.1,m2Z.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nvI {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5244340 q (40*q+1)+(116292:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m3a.1,m3a.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nvJ {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5245254 q (40*q+1)+(115761:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m3b.1,m3b.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nvK {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5246316 q (40*q+1)+(115144:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m3c.1,m3c.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nvL {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5247550 q (40*q+1)+(114428:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m3d.1,m3d.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nvM {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5248982 q (40*q+1)+(113596:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m3e.1,m3e.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nvN {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5250646 q (40*q+1)+(112630:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m3f.1,m3f.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nvO {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5252578 q (40*q+1)+(111508:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m3g.1,m3g.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nvP {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5254822 q (40*q+1)+(110205:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2x.1,m2x.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nuK {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5257428 q (40*q+1)+(108692:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2y.1,m2y.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nuL {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5260454 q (40*q+1)+(106934:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2z.1,m2z.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nuM {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5263970 q (40*q+1)+(104893:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2A.1,m2A.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nuN {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5268052 q (40*q+1)+(102522:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2B.1,m2B.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nuO {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5272794 q (40*q+1)+(99769:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2C.1,m2C.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nuP {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5278300 q (40*q+1)+(96571:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2D.1,m2D.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nuQ {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5284696 q (40*q+1)+(92857:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2E.1,m2E.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nuR {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5292124 q (40*q+1)+(88544:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2F.1,m2F.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nuS {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5300750 q (40*q+1)+(83535:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2G.1,m2G.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nuT {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5310768 q (40*q+1)+(77717:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2H.1,m2H.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nuU {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5322404 q (40*q+1)+(70960:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2I.1,m2I.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nuV {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5335918 q (40*q+1)+(63113:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2J.1,m2J.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nuW {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5351612 q (40*q+1)+(53999:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2K.1,m2K.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nuX {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5369840 q (40*q+1)+(43414:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2L.1,m2L.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nuY {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5391010 q (40*q+1)+(31121:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2M.1,m2M.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nuZ {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5415596 q (40*q+1)+(16844:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2N.1,m2N.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nu4 {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5444150 q (40*q+1)+(262:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2O.1,m2O.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nu5 {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5477314 q (40*q+1)+(-18996:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2P.1,m2P.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nu6 {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5515830 q (40*q+1)+(-41362:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2Q.1,m2Q.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nu7 {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5560562 q (40*q+1)+(-67338:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2R.1,m2R.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nu8 {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5612514 q (40*q+1)+(-97506:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2S.1,m2S.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nu9 {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5672850 q (40*q+1)+(-132543:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2T.1,m2T.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nva {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5742924 q (40*q+1)+(-173235:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2U.1,m2U.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
private lemma nvb {q:ℕ} (a:q=1\/q=2):
  0<ajN 0 5824308 q (40*q+1)+(-220495:ℤ)*umX q:=by
 simp only[ajN,agu,acu,aAK.1,aAK.2,m2V.1,m2V.2,unE.1,unE.2,ump.1,ump.2,umL.1,umL.2]
 rcases a with rfl | rfl<;>decide +kernel
lemma lXm {d e:I->K} {q:ℕ}
  (b:q=1\/q=2)
  (f:Model d e q) (n:wYZ q f.F<=1902)
  (lo:5242874<=f.WF) (hi:f.WF<=5872020) (a:(40*q+1)<=mixed q f.F)
  (r:234963+2*(Finset.univ.filter fun i=>f.k i=3).card<=f.WF-5242874+4*(Finset.univ.filter fun i=>f.k i=0).card+
   2*(Finset.univ.filter fun i=>f.k i=1).card)
  (S:Finset K) (P:K->K[X]) (Az:K->Finset I)
  (deg: ∀ z∈S,(P z).natDegree<=wY) (j: ∀ z∈S,A<=(Az z).card)
  (h: ∀ z∈S,∀ i∈Az z,(P z).eval (BinaryIRSProfile.domain i)=d i+z^q*e i)
  (p: ∀ z∈S,evalContact (ubu f.F z) (P z)=0)
  (o: ∀ z∈S,ufs d e (Az z)):
  S.card<3001000000000000000:=by
 have l:1<=q:=by omega
 have c i:=bg7.uv1 (by decide) _ _ f.fc f.F f.eq f.irreducible f.slope f.degree (f.ord i)
 have g:
  (∑ i,(acu (mult m 0 (f.k i)) s q (mixed q f.F+aw3 q)-
   acu (mult m 0 (f.k i)-f.k i) (s-1) q (mixed q f.F+aw3 q-mixed q f.F)))<
   agu wY W s q (mixed q f.F+aw3 q)-agu wY (W-f.WF) (s-1) q (mixed q f.F+aw3 q-mixed q f.F):=by
  by_cases h0:f.WF<5243552
  ·exact uw2 (117143) 5242874 (nvG b) b a (by omega) f.k c (by omega)
  by_cases h1:f.WF<5244340
  ·exact uw2 (116749) 5243552 (nvH b) b a (by omega) f.k c (by omega)
  by_cases h2:f.WF<5245254
  ·exact uw2 (116292) 5244340 (nvI b) b a (by omega) f.k c (by omega)
  by_cases h3:f.WF<5246316
  ·exact uw2 (115761) 5245254 (nvJ b) b a (by omega) f.k c (by omega)
  by_cases h4:f.WF<5247550
  ·exact uw2 (115144) 5246316 (nvK b) b a (by omega) f.k c (by omega)
  by_cases h5:f.WF<5248982
  ·exact uw2 (114428) 5247550 (nvL b) b a (by omega) f.k c (by omega)
  by_cases h6:f.WF<5250646
  ·exact uw2 (113596) 5248982 (nvM b) b a (by omega) f.k c (by omega)
  by_cases h7:f.WF<5252578
  ·exact uw2 (112630) 5250646 (nvN b) b a (by omega) f.k c (by omega)
  by_cases h8:f.WF<5254822
  ·exact uw2 (111508) 5252578 (nvO b) b a (by omega) f.k c (by omega)
  by_cases h9:f.WF<5257428
  ·exact uw2 (110205) 5254822 (nvP b) b a (by omega) f.k c (by omega)
  by_cases t:f.WF<5260454
  ·exact uw2 (108692) 5257428 (nuK b) b a (by omega) f.k c (by omega)
  by_cases u:f.WF<5263970
  ·exact uw2 (106934) 5260454 (nuL b) b a (by omega) f.k c (by omega)
  by_cases v:f.WF<5268052
  ·exact uw2 (104893) 5263970 (nuM b) b a (by omega) f.k c (by omega)
  by_cases w:f.WF<5272794
  ·exact uw2 (102522) 5268052 (nuN b) b a (by omega) f.k c (by omega)
  by_cases x:f.WF<5278300
  ·exact uw2 (99769) 5272794 (nuO b) b a (by omega) f.k c (by omega)
  by_cases y:f.WF<5284696
  ·exact uw2 (96571) 5278300 (nuP b) b a (by omega) f.k c (by omega)
  by_cases B:f.WF<5292124
  ·exact uw2 (92857) 5284696 (nuQ b) b a (by omega) f.k c (by omega)
  by_cases C:f.WF<5300750
  ·exact uw2 (88544) 5292124 (nuR b) b a (by omega) f.k c (by omega)
  by_cases D:f.WF<5310768
  ·exact uw2 (83535) 5300750 (nuS b) b a (by omega) f.k c (by omega)
  by_cases E:f.WF<5322404
  ·exact uw2 (77717) 5310768 (nuT b) b a (by omega) f.k c (by omega)
  by_cases G:f.WF<5335918
  ·exact uw2 (70960) 5322404 (nuU b) b a (by omega) f.k c (by omega)
  by_cases H:f.WF<5351612
  ·exact uw2 (63113) 5335918 (nuV b) b a (by omega) f.k c (by omega)
  by_cases J:f.WF<5369840
  ·exact uw2 (53999) 5351612 (nuW b) b a (by omega) f.k c (by omega)
  by_cases L:f.WF<5391010
  ·exact uw2 (43414) 5369840 (nuX b) b a (by omega) f.k c (by omega)
  by_cases M:f.WF<5415596
  ·exact uw2 (31121) 5391010 (nuY b) b a (by omega) f.k c (by omega)
  by_cases N:f.WF<5444150
  ·exact uw2 (16844) 5415596 (nuZ b) b a (by omega) f.k c (by omega)
  by_cases O:f.WF<5477314
  ·exact uw2 (262) 5444150 (nu4 b) b a (by omega) f.k c (by omega)
  by_cases Q:f.WF<5515830
  ·exact uw2 (-18996) 5477314 (nu5 b) b a (by omega) f.k c (by omega)
  by_cases R:f.WF<5560562
  ·exact uw2 (-41362) 5515830 (nu6 b) b a (by omega) f.k c (by omega)
  by_cases T:f.WF<5612514
  ·exact uw2 (-67338) 5560562 (nu7 b) b a (by omega) f.k c (by omega)
  by_cases U:f.WF<5672850
  ·exact uw2 (-97506) 5612514 (nu8 b) b a (by omega) f.k c (by omega)
  by_cases V:f.WF<5742924
  ·exact uw2 (-132543) 5672850 (nu9 b) b a (by omega) f.k c (by omega)
  by_cases wa:f.WF<5824308
  ·exact uw2 (-173235) 5742924 (nva b) b a (by omega) f.k c (by omega)
  exact uw2 (-220495) 5824308 (nvb b) b a (by omega) f.k c (by omega)
 have wc:q*(W/(wY-1))<=aw3 q+1:=
  (Nat.mul_le_mul_left q (le_max_left _ _)).trans (Nat.le_succ _)
 have mc:q*(s+2*m)<=aw3 q+1:=
  (Nat.mul_le_mul_left q (le_max_right _ _)).trans (Nat.le_succ _)
 apply(Nat.cast_lt (α:=ℚ)).mp
 refine lt_of_le_of_lt ?_ (niT b)
 refine le_trans ?_ (iad b)
 exact niU l f n m s W (aw3 q) eLs hi (by decide) wc mc
  (by decide +kernel) g S P Az deg j h p o
