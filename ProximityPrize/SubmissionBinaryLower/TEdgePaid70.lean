import ProximityPrize.SubmissionBinaryLower.TEdgePart0x70
import ProximityPrize.SubmissionBinaryLower.WallMass12869
import ProximityPrize.SubmissionBinaryLower.TLongCaps68
import ProximityPrize.SubmissionBinaryLower.WallLaw67
import ProximityPrize.SubmissionBinaryLower.WallMass12868
import ProximityPrize.SubmissionBinaryLower.TEdgePoint70
set_option Elab.async false
set_option linter.all false
section ProofsTEdgePaid70
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
theorem Kc6 {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {fund:ℚ}
 (ac:EdgeLedger70 x h H y m db dp fund) (rg:KcH H y m):up6 x db dp fund:=by
 rcases rg with row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row
 ·exact kWA ac row
 ·exact kWB ac row
 ·exact kWC ac row
 ·exact kWD ac row
 ·exact kWI ac row
 ·exact kWJ ac row
 ·exact kWK ac row
 ·exact kWL ac row
 ·exact kWM ac row
 ·exact kWN ac row
 ·exact kWO ac row
 ·exact kWP ac row
 ·exact kWE ac row
 ·exact kWF ac row
 ·exact kWG ac row
 ·exact kWH ac row
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgePaid70
section ProofsTEdgeBonus70
namespace ProximityPrize.SubmissionBinaryLower.T60
open ube
open Polynomial ubl ubY ucB ubQ
open ufC
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped BigOperators Classical
section
set_option maxHeartbeats 3500000
private theorem a7 {F:Type*} [Field F] (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (cop:IsCoprime P Q) (Rz:YRr J E P Q=0)
  (hJ:J.rootMultiplicity x=0)
  (hg:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=1)
  (nz:(J*E).derivative≠0):1<=(J*E).derivative.rootMultiplicity x:=by
 have hn:YRe J E P Q=0:=by
  by_contra hne
  exact (uw1 J E P Q Jn Pn).mpr hne Rz
 have hQ:Q.rootMultiplicity x=0:=by
  by_contra hnq
  have hP:Polynomial.X-C x∣P:=by
   rw[← pow_one (Polynomial.X-C x),← le_rootMultiplicity_iff Pn];omega
  have hQ:Polynomial.X-C x∣Q:=by
   rw[← pow_one (Polynomial.X-C x),← le_rootMultiplicity_iff Qn];omega
  exact (irreducible_X_sub_C x).not_isUnit (cop.isUnit_of_dvd' hP hQ)
 have hP:P.rootMultiplicity x=1:=by omega
 have je:J.eval x≠0:=fun h=>by
  have:1<=J.rootMultiplicity x:=(le_rootMultiplicity_iff Jn).mpr
   (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
  omega
 have qe:Q.eval x≠0:=fun h=>by
  have:1<=Q.rootMultiplicity x:=(le_rootMultiplicity_iff Qn).mpr
   (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
  omega
 obtain ⟨P₀,hp,hd⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd P Pn x
 rw[hP,pow_one] at hp
 have p0:P₀.eval x≠0:=fun h=>hd (dvd_iff_isRoot.mpr h)
 have pe:P.eval x=0:=by rw[hp];simp
 have pd:P.derivative.eval x≠0:=by
  rw[hp,derivative_mul,derivative_X_sub_C]
  simpa using p0
 have d:hasseD 1 J E=(J*E).derivative:=by
  unfold hasseD;rw[hasseDeriv_one,derivative_mul];ring
 have h:=congrArg (Polynomial.eval x) hn
 simp only[YRe,YRq,derivative_mul,eval_add,eval_mul,eval_zero,pe,mul_zero,zero_mul,
   add_zero,zero_add,d] at h
 apply (le_rootMultiplicity_iff nz).mpr
 rw[pow_one]
 apply dvd_iff_isRoot.mpr
 change (J*E).derivative.eval x=0
 rw[derivative_mul,eval_add,eval_mul,eval_mul]
 exact (mul_eq_zero.mp h).resolve_right
  (mul_ne_zero (mul_ne_zero pd qe) (mul_ne_zero je pd))
section GlobalBridge
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "I" => BinaryIRSProfile.Index
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend jK
private lemma nzK (f:K[X]) (h:f≠0):planeMap f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
attribute [local irreducible] Ndom
private theorem a8 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gd:A.secondG B=J ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j))
  (sites:Finset L) :
  4*(∑ x∈sites,((2^j:ℕ):ℤ)*((J.map jK*e.map jK).derivative.rootMultiplicity x:ℤ))<=
   4*(B.den.natDegree:ℤ)+((k3t (C A.eta) B.num B.den).natDegree:ℤ):=by
 let H:=(2:ℕ) ^ j
 let Y₁:=k3t (C A.eta) B.num B.den
 let source:=(C A.gamma) ^ 4*Y₁
 have Y_ne:Y₁≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=Y₁.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.gamma_ne)) Y_ne,natDegree_pow,natDegree_C]
  omega
 have powEq:(2:ℕ) ^ (j+2)=H*4:=by unfold H;rw[pow_add];rfl
 have eq:source=Ndom*e ^ (2 ^ (j+2))+J ^ (2 ^ (j+2)):=by
  have loc:Ndom*B.den ^ 4=source+(A.secondG B) ^ 4:=B.locator
  rw[gd,ed,← pow_mul,← pow_mul,← powEq] at loc
  linear_combination -loc-(J ^ (2 ^ (j+2)))*CharTwo.two_eq_zero (R:=K[X])
 obtain ⟨low,high,lo,hi,lin,split⟩:=usP (j+2) (by omega)
 have cap:=YJM (j+2) Ndom low high J e source ⟨lo,hi⟩ en lin split eq
 have ai:B.den.natDegree=H*e.natDegree:=by rw[ed,natDegree_pow]
 have ab:4*(H*(J*e).derivative.natDegree)<=4*B.den.natDegree+Y₁.natDegree:=by
  have hmul:4*H*(source.natDegree/(2 ^ (j+2)))<=source.natDegree:=by
   have hsc:4*H=2 ^ (j+2):=by rw[powEq,mul_comm]
   rw[hsc]
   exact Nat.mul_div_le _ _
  have a9:=Nat.mul_le_mul_left (4*H) cap
  rw[Nat.mul_add] at a9
  have h1:4*H*(J*e).derivative.natDegree=4*(H*(J*e).derivative.natDegree):=by ring
  have h2:4*H*e.natDegree=4*B.den.natDegree:=by rw[ai];ring
  rw[h1,h2] at a9
  omega
 have aj:Function.Injective jK:=(algebraMap K L).injective
 have diff:(J.map jK*e.map jK).derivative=((J*e).derivative).map jK:=by
  rw[← Polynomial.map_mul,derivative_map]
 have mass:=uj9 (J.map jK*e.map jK).derivative sites
 have deg:=mass.trans (show (J.map jK*e.map jK).derivative.natDegree=(J*e).derivative.natDegree by
  rw[diff,natDegree_map_eq_of_injective aj]).le
 have all:=(Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left H deg)).trans ab
 rw[← Finset.mul_sum]
 exact_mod_cast all
theorem Kc7 (data:A.TerminalData B r) (input:ucl.NativeInputs A r)
  (j l:ℕ) (level:4<=j) (lj:l+2=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j)) (root:EL)
  (aP:xmE root≠0)
  (aH:YRr (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom=0)
  (sites:Finset L) (aG:YKJ (ext (planeMap B.den)) ⊆ sites) :
  ∃ bonus:L->ℤ,
  (8*(∑ x∈sites,bonus x)<=12*(B.den.natDegree:ℤ)+((k3t (C A.eta) B.num B.den).natDegree:ℤ))/\
  ∀ x:L,EdgeBonus70 ((2:ℤ)^l) (ord x (ext (planeMap (A.secondG B)))) (ord x (ext (planeMap B.den)))
    (ord x root) (ord x (root+1)) (ord x (xmE root/root))
    (uf0 j J x) (bonus x):=by
 obtain ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,cap,primitive⟩:=input
 let H:ℤ:=((2^j:ℕ):ℤ)
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 let log:=xmE root/root
 have aK:Function.Injective jK:=(algebraMap K L).injective
 have av:JL≠0:=(Polynomial.map_ne_zero_iff aK).mpr Jn
 have aF:eL≠0:=(Polynomial.map_ne_zero_iff aK).mpr en
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have rn:root≠0:=fun hz=> aP (by
  rw[hz,← map_zero (algebraMap L[X] EL),ufU,derivative_zero,map_zero])
 have aR:root+1≠0:=fun hz=> aP (by
  have h1:root=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,← map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero])
 obtain ⟨aJ,aI,ai,ab,aD,_,hplus⟩:=utr root rn
 obtain ⟨aQ,aA⟩:=aD aP
 let gV:=ext (planeMap (A.secondG B))
 let rV:=ext R
 let kV:=ext A.terminalK
 let dV:=ext (A.terminalD B)
 let yV:=ext (A.terminalY B)
 let zV:=ext (planeMap B.den)
 let bonus (x:L):ℤ:=H*(((JL*eL).derivative.rootMultiplicity x / 2:ℕ):ℤ)+ord x zV
 have a9:(0:ℤ)<H:=by dsimp only[H];positivity
 have aU:(JL*eL).derivative≠0:=by
  dsimp only[JL,eL]
  rw[← Polynomial.map_mul,derivative_map];exact (Polynomial.map_ne_zero_iff aK).mpr df
 have aL:8*(∑ x∈sites,bonus x)<=12*(B.den.natDegree:ℤ)+((k3t (C A.eta) B.num B.den).natDegree:ℤ):=by
  unfold bonus
  rw[Finset.sum_add_distrib,ucW zV sites aG]
  have aT:xdc zV=(B.den.natDegree:ℤ):=by
   unfold zV
   rw[uec _ _ (nzK _ B.den_ne),spatialDegree_algebraMap]
  rw[aT]
  have ao:2*(∑ x∈sites,H*(((JL*eL).derivative.rootMultiplicity x / 2:ℕ):ℤ)) =
    ∑ x∈sites,H*((JL*eL).derivative.rootMultiplicity x:ℤ):=by
   rw[Finset.mul_sum]
   refine Finset.sum_congr rfl fun x _ => ?_
   have aM:(JL*eL).derivative=YRq JL eL:=by unfold YRq;rw[derivative_mul]
   have hev:=YRC x JL eL (aM ▸ aU)
   rw[aM]
   have hmul:2*((YRq JL eL).rootMultiplicity x / 2)=(YRq JL eL).rootMultiplicity x:=by omega
   have aO:(2:ℤ)*(((YRq JL eL).rootMultiplicity x / 2:ℕ):ℤ)=((YRq JL eL).rootMultiplicity x:ℤ):=by
    exact_mod_cast hmul
   linarith only[congrArg (H*·) aO]
  dsimp only[H,JL,eL] at ao ⊢
  linarith only[ao,a8 A B j J e Jn en df gPow dPow sites]
 refine ⟨bonus,aL,?_⟩
 intro x
 have hh:H=4*(2:ℤ)^l:=by dsimp only[H];rw[←lj,Nat.cast_pow,Nat.cast_ofNat,pow_add];ring
 obtain ⟨kind,atSite⟩:=ujT D cap x
 obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width cap primitive x atSite
 have al:=uk9 j J Jn x
 have aq:=uk9 j e en x
 dsimp only at al aq
 rw[← gPow] at al
 rw[← dPow] at aq
 have am:H∣(data.pointNumbers x m).secondNumerator:=
  Int.dvd_iff_emod_eq_zero.mpr al.2.1
 have hzdiv:H∣(data.pointNumbers x m).secondDenominator:=
  Int.dvd_iff_emod_eq_zero.mpr aq.2.1
 have ap:uf0 j J x =
   (data.pointNumbers x m).secondNumerator-H*((data.pointNumbers x m).secondNumerator/H % 2):=by
  change uf0 j J x =
   ord x (ext (planeMap (A.secondG B)))-H*(ord x (ext (planeMap (A.secondG B)))/H % 2)
  have am':((2^j:ℕ):ℤ)∣ord x (ext (planeMap (A.secondG B))):=am
  dsimp only[H]
  rw[al.2.2.1,mul_sub,Int.mul_ediv_cancel' am']
 have aj:(data.pointNumbers x m).secondNumerator=H*(JL.rootMultiplicity x:ℤ):=by
  change ord x (ext (planeMap (A.secondG B)))=_
  rw[gPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ Jn)),ucj]
 have aw:(data.pointNumbers x m).secondDenominator=H*(eL.rootMultiplicity x:ℤ):=by
  change ord x (ext (planeMap B.den))=_
  rw[dPow,map_pow,map_pow,ord_pow x (lift _ (nzK _ en)),ucj]
 have ak:(data.pointNumbers x m).secondNumerator=H →
   JL.rootMultiplicity x=1/\eL.rootMultiplicity x=0:=by
  intro hGH
  have aB:JL.rootMultiplicity x=1:=by
   rw[hGH] at aj;have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[aj,a9]
   omega
  have aV:(data.pointNumbers x m).secondDenominator=0:=by
   rcases pr.coprime_second with h' | h'<;>omega
  have aC:eL.rootMultiplicity x=0:=by
   rw[aV] at aw;have:(eL.rootMultiplicity x:ℤ)=0:=by nlinarith only[aw,a9]
   omega
  exact ⟨aB,aC⟩
 have aN:(data.pointNumbers x m).secondNumerator=H->0<ord x root →
   ord x root % 4≠2/\ord x root % 4≠3:=by
  intro hGH hbpos
  obtain ⟨aB,aC⟩:=ak hGH
  rw[ab x] at hbpos ⊢
  constructor
  ·intro h2;exact YRO x av aF aJ aI ai aB aC hbpos (Or.inl h2) aH
  ·intro h3;exact YRO x av aF aJ aI ai aB aC hbpos (Or.inr h3) aH
 have cov:(data.pointNumbers x m).secondDenominator<=bonus x:=by
  unfold bonus
  exact le_add_of_nonneg_left (mul_nonneg a9.le (Int.natCast_nonneg _))
 have ep:0<=(data.pointNumbers x m).secondDenominator:=pr.second_denominator_nonneg
 have simple:(data.pointNumbers x m).secondNumerator=0->ord x root=1->H<=bonus x:=by
  intro hg hb
  have hj:JL.rootMultiplicity x=0:=by
   rw[hg] at aj
   have:=(mul_eq_zero.mp aj.symm).resolve_left a9.ne'
   omega
  rw[ab x] at hb
  have nz:(JL*eL).derivative≠0:=by
   dsimp only[JL,eL]
   rw[← Polynomial.map_mul,derivative_map];exact (Polynomial.map_ne_zero_iff aK).mpr df
  have m1:1<=(JL*eL).derivative.rootMultiplicity x:=
   a7 x av aJ aI ai aH hj hb nz
  have mev:(JL*eL).derivative.rootMultiplicity x % 2=0:=
   YRC x JL eL nz
  have m2:(1:ℤ)<=(((JL*eL).derivative.rootMultiplicity x / 2:ℕ):ℤ):=by omega
  have ez:0<=ord x zV:=ep
  unfold bonus
  nlinarith only[m2,a9,ez]
 have nc:=pr.second_numerator_nonneg
 have hc:0<=uf0 j J x:=(unj H _ _ (by
   have:=Nat.pow_le_pow_right (by decide:0<2) level
   dsimp only[H]
   omega) nc am ap).1
 change EdgeBonus70 ((2:ℤ)^l) (data.pointNumbers x m).secondNumerator (data.pointNumbers x m).secondDenominator
   (ord x root) (ord x (root+1)) (ord x log) (uf0 j J x) (bonus x)
 refine ⟨hc,?_,?_,cov,?_,?_,?_⟩
 ·rw[←hh,ap]
  have cap:=mul_le_mul_of_nonneg_left (show (data.pointNumbers x m).secondNumerator/H%2<=1 by omega) a9.le
  omega
 ·intro dbl
  have eq:(data.pointNumbers x m).secondNumerator=2*H:=by rw[hh];omega
  rw[ap,eq,Int.mul_ediv_cancel _ a9.ne']
  norm_num
 ·rw[←hh];exact simple
 ·rw[←hh];exact aN
 ·rw[←hh]
  intro hg hu hp
  obtain ⟨aB,aC⟩:=ak hg
  have hb:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by rw[←ab x];exact hu
  have near:=YRP x av aF aJ aI ai aQ aH aB aC hb
  have plus:=hplus aR x hu
  rw[plus] at hp ⊢
  unfold log
  rw[aA x,hu,abs_zero,sub_zero]
  constructor
  ·exact near.1 (by exact_mod_cast hp)
  ·intro big;exact near.2 (by exact_mod_cast big)
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeBonus70
