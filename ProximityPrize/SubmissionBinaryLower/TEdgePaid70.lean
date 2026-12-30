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
theorem Re7 {x:ℕ->ℚ} {h H y m:ℤ} {db dp:ℕ} {NB:ℚ}
 (ac:BK0 x h H y m db dp NB) {τ:ℕ} (po:CLk x h H y m db dp NB τ) (rg:Msk H y m):up6 x db dp NB τ:=by
 rcases rg with row|row|row|row|row|row|row|row|row|row|row|row|row|row|row|row
 .exact Rec ac po row
 .exact Ren ac po row
 .exact Reo ac po row
 .exact Rep ac po row
 .exact Req ac po row
 .exact Rer ac po row
 .exact Ret ac po row
 .exact Reu ac po row
 .exact Rev ac po row
 .exact Rew ac po row
 .exact Ree ac po row
 .exact Reh ac po row
 .exact Rei ac po row
 .exact Rej ac po row
 .exact Rek ac po row
 .exact Rem ac po row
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
private theorem K8 {F:Type*} [Field F] (x:F) {J E P Q:F[X]}
  (Jn:J≠0) (Pn:P≠0) (Qn:Q≠0) (WU:IsCoprime P Q) (Rz:Axb J E P Q=0)
  (hJ:J.rootMultiplicity x=0)
  (hg:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=1)
  (nz:(J*E).derivative≠0):1<=(J*E).derivative.rootMultiplicity x:=by
 have hn:A4D J E P Q=0:=by
  by_contra UA
  exact (uw1 J E P Q Jn Pn).mpr UA Rz
 have hQ:Q.rootMultiplicity x=0:=by
  by_contra hnq
  have hP:Polynomial.X-C x∣P:=by
   rw[<-pow_one (Polynomial.X-C x),<-le_rootMultiplicity_iff Pn];omega
  have hQ:Polynomial.X-C x∣Q:=by
   rw[<-pow_one (Polynomial.X-C x),<-le_rootMultiplicity_iff Qn];omega
  exact (irreducible_X_sub_C x).not_isUnit (WU.isUnit_of_dvd' hP hQ)
 have hP:P.rootMultiplicity x=1:=by omega
 have je:J.eval x≠0:=fun h=>by
  have:1<=J.rootMultiplicity x:=(le_rootMultiplicity_iff Jn).mpr
   (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
  omega
 have qe:Q.eval x≠0:=fun h=>by
  have:1<=Q.rootMultiplicity x:=(le_rootMultiplicity_iff Qn).mpr
   (by simpa only [pow_one] using dvd_iff_isRoot.mpr h)
  omega
 obtain ⟨lN,hp,hd⟩:=exists_eq_pow_rootMultiplicity_mul_and_not_dvd P Pn x
 rw[hP,pow_one] at hp
 have p0:lN.eval x≠0:=fun h=>hd (dvd_iff_isRoot.mpr h)
 have pe:P.eval x=0:=by rw[hp];simp
 have pd:P.derivative.eval x≠0:=by
  rw[hp,derivative_mul,derivative_X_sub_C]
  simpa using p0
 have d:AFK 1 J E=(J*E).derivative:=by
  unfold AFK;rw[hasseDeriv_one,derivative_mul];ring
 have h:=congrArg (Polynomial.eval x) hn
 simp only[A4D,AlQ,derivative_mul,eval_add,eval_mul,eval_zero,pe,mul_zero,zero_mul,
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
private lemma nzK (f:K[X]) (h:f≠0):KT f≠0:=
 (_root_.map_ne_zero_iff _ (IsFractionRing.injective K[X] E)).mpr h
variable {D:Mt} {s:Ra D} {p q r:K[X]} {R T:E}
variable {A:Ym s p q R T}
variable {B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q}
attribute [local irreducible] LY
private theorem K7 (A:Ym s p q R T)
  (B:AHk (C A.eta) (C A.gamma) A.nu LY A.Ow.next A.Q)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (gd:A.WT B=J ^ (2 ^ j)) (ed:B.den=e ^ (2 ^ j))
  (ON:Finset L):
  4*(∑ x∈ON,((2^j:ℕ):ℤ)*((J.map jK*e.map jK).derivative.rootMultiplicity x:ℤ))<=
   4*(B.den.natDegree:ℤ)+((ACN (C A.eta) B.num B.den).natDegree:ℤ):=by
 let H:=(2:ℕ) ^ j
 let ARw:=ACN (C A.eta) B.num B.den
 let source:=(C A.gamma) ^ 4*ARw
 have Dc4:ARw≠0:=(uic (c:=C A.eta) B.coprime).ne_zero
 have sd:source.natDegree=ARw.natDegree:=by
  unfold source
  rw[natDegree_mul (pow_ne_zero 4 (C_ne_zero.mpr A.AoP)) Dc4,natDegree_pow,natDegree_C]
  omega
 have Eug:(2:ℕ) ^ (j+2)=H*4:=by unfold H;rw[pow_add];rfl
 have eq:source=LY*e ^ (2 ^ (j+2))+J ^ (2 ^ (j+2)):=by
  have loc:LY*B.den ^ 4=source+(A.WT B) ^ 4:=B.A1h
  rw[gd,ed,<-pow_mul,<-pow_mul,<-Eug] at loc
  linear_combination -loc-(J ^ (2 ^ (j+2)))*CharTwo.two_eq_zero (R:=K[X])
 obtain ⟨low,high,lo,hi,lin,split⟩:=usP (j+2) (by omega)
 have Kw:=IAe (j+2) LY low high J e source ⟨lo,hi⟩ en lin split eq
 have BSg:B.den.natDegree=H*e.natDegree:=by rw[ed,natDegree_pow]
 have Gb2:4*(H*(J*e).derivative.natDegree)<=4*B.den.natDegree+ARw.natDegree:=by
  have hmul:4*H*(source.natDegree/(2 ^ (j+2)))<=source.natDegree:=by
   have hsc:4*H=2 ^ (j+2):=by rw[Eug,mul_comm]
   rw[hsc]
   exact Nat.mul_div_le _ _
  have Fr7:=Nat.mul_le_mul_left (4*H) Kw
  rw[Nat.mul_add] at Fr7
  have h1:4*H*(J*e).derivative.natDegree=4*(H*(J*e).derivative.natDegree):=by ring
  have h2:4*H*e.natDegree=4*B.den.natDegree:=by rw[BSg];ring
  rw[h1,h2] at Fr7
  omega
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have diff:(J.map jK*e.map jK).derivative=((J*e).derivative).map jK:=by
  rw[<-Polynomial.map_mul,derivative_map]
 have mass:=uj9 (J.map jK*e.map jK).derivative ON
 have deg:=mass.trans (show (J.map jK*e.map jK).derivative.natDegree=(J*e).derivative.natDegree by
  rw[diff,natDegree_map_eq_of_injective hjK]).le
 have all:=(Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left H deg)).trans Gb2
 rw[<-Finset.mul_sum]
 exact_mod_cast all
theorem SBR (data:A.AFC B r) (input:ucl.AaX A r)
  (j l:ℕ) (level:4<=j) (lj:l+2=j) (J e:K[X]) (Jn:J≠0) (en:e≠0) (df:(J*e).derivative≠0)
  (lB:A.WT B=J^(2^j)) (Zm:B.den=e^(2^j)) (root:EL)
  (hdr:Ou root≠0)
  (hRz:Axb (J.map jK) (e.map jK) (ratModel root).num (ratModel root).denom=0)
  (ON:Finset L) (Brm:AAa (ext (KT B.den)) ⊆ ON):
  ∃ AB3:L->ℤ,
  (8*(∑ x∈ON,AB3 x)<=12*(B.den.natDegree:ℤ)+((ACN (C A.eta) B.num B.den).natDegree:ℤ))/\
  ∀ x:L,DmS ((2:ℤ)^l) (ord x (ext (KT (A.WT B)))) (ord x (ext (KT B.den)))
    (ord x root) (ord x (root+1)) (ord x (Ou root/root))
    (uf0 j J x) (AB3 x):=by
 obtain ⟨p0,bn,qn,p2,q2,r2,Tn,norm,width,Kw,ADn⟩:=input
 let H:ℤ:=((2^j:ℕ):ℤ)
 let JL:=J.map jK
 let eL:=e.map jK
 let P:=(ratModel root).num
 let Q:=(ratModel root).denom
 let log:=Ou root/root
 have hjK:Function.Injective jK:=(algebraMap K L).injective
 have BUG:JL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr Jn
 have K2:eL≠0:=(Polynomial.map_ne_zero_iff hjK).mpr en
 have lift (w:E) (wn:w≠0):ext w≠0:=(_root_.map_ne_zero ext).mpr wn
 have rn:root≠0:=fun hz=>hdr (by
  rw[hz,<-map_zero (algebraMap L[X] EL),ufU,derivative_zero,map_zero])
 have hr1:root+1≠0:=fun hz=>hdr (by
  have h1:root=1:=(eq_neg_of_add_eq_zero_left hz).trans (CharTwo.neg_eq _)
  rw[h1,<-map_one (algebraMap L[X] EL),ufU,derivative_one,map_zero])
 obtain ⟨hPn,hQn,hcopPQ,hord_root,hlog_rel,_,Iub⟩:=utr root rn
 obtain ⟨hWn,hord_log⟩:=hlog_rel hdr
 let gV:=ext (KT (A.WT B))
 let rV:=ext R
 let kV:=ext A.AY2
 let dV:=ext (A.AZE B)
 let yV:=ext (A.AHp B)
 let zV:=ext (KT B.den)
 let AB3 (x:L):ℤ:=H*(((JL*eL).derivative.rootMultiplicity x/2:ℕ):ℤ)+ord x zV
 have AiW:(0:ℤ)<H:=by dsimp only[H];positivity
 have hnz:(JL*eL).derivative≠0:=by
  dsimp only[JL,eL]
  rw[<-Polynomial.map_mul,derivative_map];exact (Polynomial.map_ne_zero_iff hjK).mpr df
 have K5:8*(∑ x∈ON,AB3 x)<=12*(B.den.natDegree:ℤ)+((ACN (C A.eta) B.num B.den).natDegree:ℤ):=by
  unfold AB3
  rw[Finset.sum_add_distrib,yA zV ON Brm]
  have hdZ:Mb zV=(B.den.natDegree:ℤ):=by
   unfold zV
   rw[uec _ _ (nzK _ B.ASI),AAJ]
  rw[hdZ]
  have FnK:2*(∑ x∈ON,H*(((JL*eL).derivative.rootMultiplicity x/2:ℕ):ℤ))=
    ∑ x∈ON,H*((JL*eL).derivative.rootMultiplicity x:ℤ):=by
   rw[Finset.mul_sum]
   refine Finset.sum_congr rfl fun x _=>?_
   have Hrx:(JL*eL).derivative=AlQ JL eL:=by unfold AlQ;rw[derivative_mul]
   have hev:=G2i x JL eL (Hrx ▸ hnz)
   rw[Hrx]
   have hmul:2*((AlQ JL eL).rootMultiplicity x/2)=(AlQ JL eL).rootMultiplicity x:=by omega
   have EI4:(2:ℤ)*(((AlQ JL eL).rootMultiplicity x/2:ℕ):ℤ)=((AlQ JL eL).rootMultiplicity x:ℤ):=by
    exact_mod_cast hmul
   linarith only[congrArg (H*·) EI4]
  dsimp only[H,JL,eL] at FnK ⊢
  linarith only[FnK,K7 A B j J e Jn en df lB Zm ON]
 refine ⟨AB3,K5,?_⟩
 intro x
 have hh:H=4*(2:ℤ)^l:=by dsimp only[H];rw[<-lj,Nat.cast_pow,Nat.cast_ofNat,pow_add];ring
 obtain ⟨kind,AGx⟩:=ujT D Kw x
 obtain ⟨m,pr⟩:=data.point_rows p0 bn qn p2 q2 r2 Tn norm width Kw ADn x AGx
 have BbE:=uk9 j J Jn x
 have Brx:=uk9 j e en x
 dsimp only at BbE Brx
 rw[<-lB] at BbE
 rw[<-Zm] at Brx
 have AQT:H∣(data.pointNumbers x m).Np:=
  Int.dvd_iff_emod_eq_zero.mpr BbE.2.1
 have Ab2:H∣(data.pointNumbers x m).kU:=
  Int.dvd_iff_emod_eq_zero.mpr Brx.2.1
 have BLB:uf0 j J x=
   (data.pointNumbers x m).Np-H*((data.pointNumbers x m).Np/H % 2):=by
  change uf0 j J x=
   ord x (ext (KT (A.WT B)))-H*(ord x (ext (KT (A.WT B)))/H % 2)
  have Da4:((2^j:ℕ):ℤ)∣ord x (ext (KT (A.WT B))):=AQT
  dsimp only[H]
  rw[BbE.2.2.1,mul_sub,Int.mul_ediv_cancel' Da4]
 have BBr:(data.pointNumbers x m).Np=H*(JL.rootMultiplicity x:ℤ):=by
  change ord x (ext (KT (A.WT B)))=_
  rw[lB,map_pow,map_pow,Vj x (lift _ (nzK _ Jn)),ucj]
 have K4:(data.pointNumbers x m).kU=H*(eL.rootMultiplicity x:ℤ):=by
  change ord x (ext (KT B.den))=_
  rw[Zm,map_pow,map_pow,Vj x (lift _ (nzK _ en)),ucj]
 have K3:(data.pointNumbers x m).Np=H ->
   JL.rootMultiplicity x=1/\eL.rootMultiplicity x=0:=by
  intro hGH
  have hJ1:JL.rootMultiplicity x=1:=by
   rw[hGH] at BBr;have:(JL.rootMultiplicity x:ℤ)=1:=by nlinarith only[BBr,AiW]
   omega
  have hz0:(data.pointNumbers x m).kU=0:=by
   rcases pr.A3N with h' | h'<;>omega
  have hE0:eL.rootMultiplicity x=0:=by
   rw[hz0] at K4;have:(eL.rootMultiplicity x:ℤ)=0:=by nlinarith only[K4,AiW]
   omega
  exact ⟨hJ1,hE0⟩
 have K6:(data.pointNumbers x m).Np=H->0<ord x root ->
   ord x root % 4≠2/\ord x root % 4≠3:=by
  intro hGH hbpos
  obtain ⟨hJ1,hE0⟩:=K3 hGH
  rw[hord_root x] at hbpos ⊢
  constructor
  .intro h2;exact M1S x BUG K2 hPn hQn hcopPQ hJ1 hE0 hbpos (Or.inl h2) hRz
  .intro h3;exact M1S x BUG K2 hPn hQn hcopPQ hJ1 hE0 hbpos (Or.inr h3) hRz
 have cov:(data.pointNumbers x m).kU<=AB3 x:=by
  unfold AB3
  exact le_add_of_nonneg_left (mul_nonneg AiW.le (Int.natCast_nonneg _))
 have ep:0<=(data.pointNumbers x m).kU:=pr.BFv
 have simple:(data.pointNumbers x m).Np=0 ->ord x root=1->H<=AB3 x:=by
  intro hg hb
  have hj:JL.rootMultiplicity x=0:=by
   rw[hg] at BBr
   have:=(mul_eq_zero.mp BBr.symm).resolve_left AiW.ne'
   omega
  rw[hord_root x] at hb
  have nz:(JL*eL).derivative≠0:=by
   dsimp only[JL,eL]
   rw[<-Polynomial.map_mul,derivative_map];exact (Polynomial.map_ne_zero_iff hjK).mpr df
  have m1:1<=(JL*eL).derivative.rootMultiplicity x:=
   K8 x BUG hPn hQn hcopPQ hRz hj hb nz
  have mev:(JL*eL).derivative.rootMultiplicity x % 2=0:=
   G2i x JL eL nz
  have m2:(1:ℤ)<=(((JL*eL).derivative.rootMultiplicity x/2:ℕ):ℤ):=by omega
  have ez:0<=ord x zV:=ep
  unfold AB3
  nlinarith only[m2,AiW,ez]
 have nc:=pr.Awx
 have hc:0<=uf0 j J x:=(unj H _ _ (by
   have:=Nat.pow_le_pow_right (by decide:0<2) level
   dsimp only[H]
   omega) nc AQT BLB).1
 change DmS ((2:ℤ)^l) (data.pointNumbers x m).Np (data.pointNumbers x m).kU
   (ord x root) (ord x (root+1)) (ord x log) (uf0 j J x) (AB3 x)
 refine ⟨hc,?_,?_,cov,?_,?_,?_⟩
 .rw[<-hh,BLB]
  have Kw:=mul_le_mul_of_nonneg_left (show (data.pointNumbers x m).Np/H%2<=1 by omega) AiW.le
  omega
 .intro dbl
  have eq:(data.pointNumbers x m).Np=2*H:=by rw[hh];omega
  rw[BLB,eq,Int.mul_ediv_cancel _ AiW.ne']
  norm_num
 .rw[<-hh];exact simple
 .rw[<-hh];exact K6
 .rw[<-hh]
  intro hg hu hp
  obtain ⟨hJ1,hE0⟩:=K3 hg
  have hb:(P.rootMultiplicity x:ℤ)-(Q.rootMultiplicity x:ℤ)=0:=by rw[<-hord_root x];exact hu
  have Wu:=M1U x BUG K2 hPn hQn hcopPQ hWn hRz hJ1 hE0 hb
  have plus:=Iub hr1 x hu
  rw[plus] at hp ⊢
  unfold log
  rw[hord_log x,hu,abs_zero,sub_zero]
  constructor
  .exact Wu.1 (by exact_mod_cast hp)
  .intro Qm;exact Wu.2 (by exact_mod_cast Qm)
end GlobalBridge
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsTEdgeBonus70
