import ProximityPrize.SubmissionBinaryLower.P8Pay74x1
import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.TSpill73
import ProximityPrize.SubmissionBinaryLower.ThinSite69
import ProximityPrize.SubmissionBinaryLower.JointU73
import ProximityPrize.SubmissionBinaryLower.NoSmall73
import ProximityPrize.SubmissionBinaryLower.TCommon73
import ProximityPrize.SubmissionBinaryLower.TLocalThin369
import ProximityPrize.SubmissionBinaryLower.ZhPaySd73
import ProximityPrize.SubmissionBinaryLower.ZhPayFst73
import ProximityPrize.SubmissionBinaryLower.HPayNon73
import ProximityPrize.SubmissionBinaryLower.OuterH73
import ProximityPrize.SubmissionBinaryLower.HPayNo73
import ProximityPrize.SubmissionBinaryLower.TJoinBase72
import ProximityPrize.SubmissionBinaryLower.LogSum72
import ProximityPrize.SubmissionBinaryLower.FlatSum72
import ProximityPrize.SubmissionBinaryLower.FlatNilSum72
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
open ugh
section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 3400000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private theorem a7 (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3)) (S:Finset L):
  let y:=xKB (yR2 A B r)
  let j8:ℚ:=ucG.kz0 (A.secondG B) (k3t (C A.eta) B.num B.den) S
  j8<=y/\(y<=30000\/38000<=y\/4000<=(yR2 A B r 18-yR2 A B r 19)/2\/5*j8<=71536+2*y):=by
 dsimp only
 have num:2^3*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 rw[←umx (A:=A) (B:=B) (r:=r)]
 obtain ⟨dir,cover⟩:=ucG.Ke6 (ucG.A73.YRN _) A B J e Jn en gPow dPow num S
 refine ⟨by exact_mod_cast dir,?_⟩
 rcases cover with lo|hi|bg|⟨_,_,_,cut⟩
 ·left;exact_mod_cast lo
 ·right;left;exact_mod_cast hi
 ·right;right;left
  rw[←uqq (A:=A) (B:=B) (r:=r)]
  exact_mod_cast bg
 ·right;right;right;exact_mod_cast cut
theorem jJA (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3)) (S:Finset L):
  let y:=xKB (yR2 A B r)
  59920<=y\/(96:ℚ)*ucG.kz0 (A.secondG B) (k3t (C A.eta) B.num B.den) S<=2097152+33*y+8*((yR2 A B r 18-yR2 A B r 19)/2):=by
 dsimp only
 have num:2^3*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 rw[←umx (A:=A) (B:=B) (r:=r)]
 rcases ucG.Kft A B J e Jn en gPow dPow num S with high|low
 ·left;exact_mod_cast high.2
 ·right
  have qt:=Int.cast_le (R:=ℚ).mpr low.2
  push_cast at qt
  rw[uqq (A:=A) (B:=B) (r:=r)] at qt
  exact qt
theorem jJH (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3)) (wn:(J*e).derivative≠0) (S:Finset L):
  let y:=xKB (yR2 A B r)
  (30*2097152<=991*y+4*((yR2 A B r 18-yR2 A B r 19)/2)/\(64512<=y\/8000<=(yR2 A B r 18-yR2 A B r 19)/2))\/(96:ℚ)*ucG.kz0 (A.secondG B) (k3t (C A.eta) B.num B.den) S<=2097152+33*y+12*((yR2 A B r 18-yR2 A B r 19)/2):=by
 dsimp only
 have num:2^3*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 rw[←umx (A:=A) (B:=B) (r:=r)]
 rcases ucG.Kfu A B J e Jn en gPow dPow num wn S with high|low
 ·left
  simp only [←uqq (A:=A) (B:=B) (r:=r)]
  refine ⟨by exact_mod_cast high.1,high.2.imp (fun h=>by exact_mod_cast h) (fun h=>by exact_mod_cast h)⟩
 ·right
  have qt:=Int.cast_le (R:=ℚ).mpr low
  push_cast at qt
  rw[uqq (A:=A) (B:=B) (r:=r)] at qt
  exact qt
open ucn in
private theorem a8 (D:ubN) (x:K):
  (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x/\
  (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have a3:D.f0.coeff 3=(D.gj 1).derivative:=(D.uqE 1).trans (ucP.ulj D 1).symm
 have a5:D.f0.coeff 5=(D.gj 2).derivative:=(D.uqE 2).trans (ucP.ulj D 2).symm
 rw[coeff_map,coeff_map,a3,a5]
 exact ⟨rfl,rfl⟩
private theorem ak (v:K[X]) (x:K) (n:v≠0) (h:2<=v.rootMultiplicity x):
  v.eval x=0/\v.derivative.eval x=0:=by
 refine ⟨(rootMultiplicity_pos n).mp (by omega),?_⟩
 by_cases z:v.derivative=0
 ·rw[z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact (rootMultiplicity_pos z).mp (by omega)
noncomputable def jJd (D:ubN):Finset L:=
 (urW D).map
  ⟨fun i => (algebraMap K L) (BinaryIRSProfile.domain i),fun _ _ h =>
   BinaryIRSProfile.domain.injective ((algebraMap K L).injective h)⟩
noncomputable def u4H (D:ubN) (x:L):ℤ:=
 if x∈jJd D then 1 else 0
theorem jJa (S:Finset L):
  ((∑ x∈S,u4H D x:ℤ):ℚ)<=yR2 A B r 20:=by
 unfold u4H
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈jJd D)⊆jJd D:=
  fun _ h => (Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 have eq:(jJd D).card=(urW D).card:=by
  rw[jJd,Finset.card_map]
 rw[eq] at le
 change _<=((urW D).card:ℚ)
 exact_mod_cast le
theorem jJ9 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hg:0<ord x (ext (planeMap (A.secondG B)))) (he:ord x (ext (A.terminalY B))=1)
  (ha:0<ord x (ext (planeMap (D.gj 2)))) (hi:ucY D x=0) (hv:udQ D x=0):
  1<=u4H D x:=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨me,ai,av⟩:=atSite.site_values
 rw[ai] at hi
 rw[av] at hv
 cases atSite with
 | exterior away =>
  have no:ord x (ext (A.terminalY B))=0:=pr.exteriorY1 rfl hg
  exact False.elim (zero_ne_one (no.symm.trans he))
 | high i atNode two reg =>
  have no:ord x (ext (planeMap (D.gj 2)))=0:=pr.high_leading rfl
  exact False.elim ((ne_of_gt ha) no)
 | exception i atNode ex =>
  let pnt:=data.pointNumbers x m
  change TerminalPointRows .exception pnt at pr
  change pnt.finalSource=1 at he
  change 0<pnt.leading at ha
  have step:2<=pnt.leading\/1<=pnt.middle:=by
   have c:0<=pnt.firstCoefficient:=by simpa [TerminalSiteKind.lowAllowance] using pr.uiX
   have odd:=pr.second_factor
   have split:=pr.first_factor
   have bit:=pr.first_source_simple
   clear * - ha c odd split he bit
   omega
  have native:i∈ujU D:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,ex⟩
  rw[urY] at native
  have cond:i∈urW D:=by
   obtain ⟨two,bad⟩:=(Finset.mem_filter.mp native).2
   refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,two,bad,?_⟩
   rcases step with high|high
   ·right
    have lead:2<=(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):=by
     change 2<=ord x (ext (planeMap (D.gj 2))) at high
     rw[atNode,ucj,←eq_rootMultiplicity_map (algebraMap K L).injective] at high
     exact_mod_cast high
    exact (a8 D _).2.trans (ak _ _ D.ucc lead).2
   ·left
    have mid:2<=(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i):=by
     change 1<=ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom)) at high
     change ord x (ext (planeMap Ndom))=1 at me
     rw[me,atNode,ucj,←eq_rootMultiplicity_map (algebraMap K L).injective] at high
     omega
    exact (a8 D _).1.trans (ak _ _ input.bn mid).2
  have mem:x∈jJd D:=Finset.mem_map.mpr ⟨i,cond,atNode.symm⟩
  simp only[u4H,if_pos mem,le_refl]
 | one i atNode one => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | zero i atNode zero => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hi))
 | three i atNode three => exact False.elim (one_ne_zero (show (1:ℤ)=0 from hv))
theorem jJf {strong:Bool} {j l:ℕ} {i b v k r e w g a z u n d:ℤ}
  (ft:EFrame strong j l i b v k r e w g a z u n d)
  (src:g=0->(i=1\/v=1)->e=0) :
  g=0->e=1->i+v=0:=by
 obtain ⟨ii,_,_,vn,iv,_⟩:=ft.st
 intro g0 he
 have o:=src g0
 clear * - o ii vn iv he
 omega
theorem jJ8 (data:A.TerminalData B r) (x:L) {kind:TerminalSiteKind} {m:ℤ}
 (atx:TerminalSiteAt D x kind) (pr:TerminalPointRows kind (data.pointNumbers x m)) :
 let n:=data.pointNumbers x m
 let t:=2*n.terminalDenominator+n.finalSource
 (n.firstCoefficient<t->0<n.secondNumerator->n.finalSource=0->t<2*n.secondNumerator->n.initialSource=0)/\
 (n.firstCoefficient<t->0<n.secondNumerator->n.finalSource=1->t<2*n.secondNumerator+kind.lowAllowance-1->n.initialSource=1):=by
 intro n t
 have p (hl:n.firstCoefficient<t) (hg:0<n.secondNumerator):0<n.firstNumerator:=by
  have ss:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=pr.second_factor
  have dd:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial:=pr.D_eq
  have cd:n.secondNumerator=0\/n.secondDenominator=0:=pr.coprime_second
  have cc:min n.crossPolynomial (n.secondNumerator+n.firstDenominator)<=n.firstNumerator+n.secondDenominator:=pr.cross_upper_first
  have fd:0<=n.firstDenominator:=pr.first_denominator_nonneg
  unfold t at hl
  clear * - hl hg ss dd cd cc fd;omega
 constructor
 ·intro hl hg e0 _
  exact K6b data x m atx pr hg e0 (p hl hg)
 intro hl hg e1 _
 have node:kind.isNode=1:=by
  have am:kind.isNode=0\/kind.isNode=1:=by cases kind <;> decide
  exact am.resolve_left (fun no=>one_ne_zero (e1.symm.trans (pr.exteriorY1 no hg)))
 exact (pr.originY node).trans (if_pos (p hl hg))
set_option maxHeartbeats 7500000 in
theorem jJg (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:xmE f≠0) (hf:rho data=f^(2^2)):Bill (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
 let v₀:=l*ext data.direction
 let Λ:=xmE v₀/v₀
 let S:=kFT A B ∪ YKJ (xmE f/f) ∪ (mpol ((k3t (C A.eta) B.num B.den).map (algebraMap K L)) f⁻¹).roots.toFinset ∪ YKJ (ext (planeMap B.den)) ∪ YKJ l ∪ YKJ Λ
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S ((((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left)
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ)<=4 by decide) (log_sum f fn df S ((((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left))
 have hp:=flex_frame false data input 3 2 (by decide) (by decide) (by simp) J e Jn en gPow dPow f df hf
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));uf0 3 J x=g-g%16:=charge_at 3 (by decide) J Jn gPow x
 have nn (x:L):0<=u4H D x:=by unfold u4H;split <;> decide
 have tag (x:L):=K6a data input x (hp x)
 have mn (x:L):0<=kMk D x:=by unfold kMk;split <;> decide
 have alt:((0<=14*((yR2 A B r) 10/2)+4*x_C (yR2 A B r)-4*xKB (yR2 A B r)-10*(x_B (yR2 A B r)-(yR2 A B r) 14)-x_B (yR2 A B r)+30*((yR2 A B r) 4+(yR2 A B r) 5)-10*(yR2 A B r) 5-23*(yR2 A B r) 6+(yR2 A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+0+4*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+2*(((yR2 A B r) 18-(yR2 A B r) 19)/2)+2*xKB (yR2 A B r))\/(59920<=xKB (yR2 A B r)/\(0<=15*((yR2 A B r) 10/2)+6*x_C (yR2 A B r)-21*xKB (yR2 A B r)-7*(x_B (yR2 A B r)-(yR2 A B r) 14)-4*x_B (yR2 A B r)+26*((yR2 A B r) 4+(yR2 A B r) 5)-26*(yR2 A B r) 6+(yR2 A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+4*0+2*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+(((yR2 A B r) 18-(yR2 A B r) 19)/2)+2*xKB (yR2 A B r)+4*(yR2 A B r) 20))\/(xKB (yR2 A B r)<=59920/\((0<=4*((yR2 A B r) 10/2)+8*x_C (yR2 A B r)-6*xKB (yR2 A B r)-5*(x_B (yR2 A B r)-(yR2 A B r) 14)-x_B (yR2 A B r)+12*((yR2 A B r) 4+(yR2 A B r) 5)-11*(yR2 A B r) 6+(yR2 A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+0+2*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+6*xKB (yR2 A B r)-3*(yR2 A B r) 9)\/((0<=31262*((yR2 A B r) 10/2)+16234*x_C (yR2 A B r)-15905*xKB (yR2 A B r)-23567*(x_B (yR2 A B r)-(yR2 A B r) 14)-6077*x_B (yR2 A B r)+67175*((yR2 A B r) 4+(yR2 A B r) 5)-4356*(yR2 A B r) 5-62481*(yR2 A B r) 6+2735*(yR2 A B r) 8-2735*((uby.denominator (D.gj 2)).natDegree:ℚ)+6077*0+7118*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+2*(((yR2 A B r) 18-(yR2 A B r) 19)/2)+11640*xKB (yR2 A B r)+8791*(yR2 A B r) 20+3687*(yR2 A B r) 22+6722*(yR2 A B r) 24+1201*(yR2 A B r) 25+1636*(yR2 A B r) 9/\0<=31262*((yR2 A B r) 10/2)+16234*x_C (yR2 A B r)-15905*xKB (yR2 A B r)-23567*(x_B (yR2 A B r)-(yR2 A B r) 14)-6077*x_B (yR2 A B r)+67175*((yR2 A B r) 4+(yR2 A B r) 5)-4356*(yR2 A B r) 5-62481*(yR2 A B r) 6+2735*(yR2 A B r) 8-2735*((uby.denominator (D.gj 2)).natDegree:ℚ)+6077*0+7118*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+2*(((yR2 A B r) 18-(yR2 A B r) 19)/2)+11640*((2097152+33*xKB (yR2 A B r)+8*(((yR2 A B r) 18-(yR2 A B r) 19)/2))/96)+8791*(yR2 A B r) 20+3687*(yR2 A B r) 22+6722*(yR2 A B r) 24+1201*(yR2 A B r) 25+1636*(yR2 A B r) 9)/\(0<=14*((yR2 A B r) 10/2)+6*x_C (yR2 A B r)-11*xKB (yR2 A B r)-13*(x_B (yR2 A B r)-(yR2 A B r) 14)+30*((yR2 A B r) 4+(yR2 A B r) 5)-8*(yR2 A B r) 5-17*(yR2 A B r) 6+4*(yR2 A B r) 8-4*((uby.denominator (D.gj 2)).natDegree:ℚ)+6*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+18*xKB (yR2 A B r)+11*(yR2 A B r) 20+4*(yR2 A B r) 22+9*(yR2 A B r) 25/\0<=14*((yR2 A B r) 10/2)+6*x_C (yR2 A B r)-11*xKB (yR2 A B r)-13*(x_B (yR2 A B r)-(yR2 A B r) 14)+30*((yR2 A B r) 4+(yR2 A B r) 5)-8*(yR2 A B r) 5-17*(yR2 A B r) 6+4*(yR2 A B r) 8-4*((uby.denominator (D.gj 2)).natDegree:ℚ)+6*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+18*((2097152+33*xKB (yR2 A B r)+8*(((yR2 A B r) 18-(yR2 A B r) 19)/2))/96)+11*(yR2 A B r) 20+4*(yR2 A B r) 22+9*(yR2 A B r) 25))/\((0<=2483*((yR2 A B r) 10/2)+1275*x_C (yR2 A B r)-339*xKB (yR2 A B r)-1889*(x_B (yR2 A B r)-(yR2 A B r) 14)-465*x_B (yR2 A B r)+10000*((yR2 A B r) 4+(yR2 A B r) 5)-4995*(yR2 A B r) 5-4950*(yR2 A B r) 6+254*(yR2 A B r) 8-254*((uby.denominator (D.gj 2)).natDegree:ℚ)+465*0+578*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+769*(yR2 A B r) 20+212*(yR2 A B r) 22+444*(yR2 A B r) 24+68*(yR2 A B r) 25+140*(yR2 A B r) 9/\0<=2483*((yR2 A B r) 10/2)+1275*x_C (yR2 A B r)-339*xKB (yR2 A B r)-1889*(x_B (yR2 A B r)-(yR2 A B r) 14)-465*x_B (yR2 A B r)+10000*((yR2 A B r) 4+(yR2 A B r) 5)-4995*(yR2 A B r) 5-4950*(yR2 A B r) 6+254*(yR2 A B r) 8-254*((uby.denominator (D.gj 2)).natDegree:ℚ)+465*0+578*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+769*(yR2 A B r) 20+212*(yR2 A B r) 22+444*(yR2 A B r) 24+68*(yR2 A B r) 25+140*(yR2 A B r) 9)/\(0<=6*((yR2 A B r) 10/2)+2*x_C (yR2 A B r)-2*xKB (yR2 A B r)-5*(x_B (yR2 A B r)-(yR2 A B r) 14)+20*((yR2 A B r) 4+(yR2 A B r) 5)-10*(yR2 A B r) 5-11*(yR2 A B r) 6+2*(yR2 A B r) 8-2*((uby.denominator (D.gj 2)).natDegree:ℚ)+2*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+xKB (yR2 A B r)+7*(yR2 A B r) 20+17*(yR2 A B r) 24+(yR2 A B r) 25/\0<=6*((yR2 A B r) 10/2)+2*x_C (yR2 A B r)-2*xKB (yR2 A B r)-5*(x_B (yR2 A B r)-(yR2 A B r) 14)+20*((yR2 A B r) 4+(yR2 A B r) 5)-10*(yR2 A B r) 5-11*(yR2 A B r) 6+2*(yR2 A B r) 8-2*((uby.denominator (D.gj 2)).natDegree:ℚ)+2*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+((2097152+33*xKB (yR2 A B r)+8*(((yR2 A B r) 18-(yR2 A B r) 19)/2))/96)+7*(yR2 A B r) 20+17*(yR2 A B r) 24+(yR2 A B r) 25)/\(0<=21*((yR2 A B r) 10/2)+7*x_C (yR2 A B r)-3*xKB (yR2 A B r)-18*(x_B (yR2 A B r)-(yR2 A B r) 14)+80*((yR2 A B r) 4+(yR2 A B r) 5)-43*(yR2 A B r) 5-20*(yR2 A B r) 6+3*(yR2 A B r) 8-3*((uby.denominator (D.gj 2)).natDegree:ℚ)+7*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+23*(yR2 A B r) 20+17*(yR2 A B r) 22+(yR2 A B r) 9/\0<=21*((yR2 A B r) 10/2)+7*x_C (yR2 A B r)-3*xKB (yR2 A B r)-18*(x_B (yR2 A B r)-(yR2 A B r) 14)+80*((yR2 A B r) 4+(yR2 A B r) 5)-43*(yR2 A B r) 5-20*(yR2 A B r) 6+3*(yR2 A B r) 8-3*((uby.denominator (D.gj 2)).natDegree:ℚ)+7*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+23*(yR2 A B r) 20+17*(yR2 A B r) 22+(yR2 A B r) 9)/\(0<=3*((yR2 A B r) 10/2)+2*x_C (yR2 A B r)+xKB (yR2 A B r)-3*(x_B (yR2 A B r)-(yR2 A B r) 14)+6*((yR2 A B r) 4+(yR2 A B r) 5)-2*(yR2 A B r) 5-8*(yR2 A B r) 6+((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+2*(yR2 A B r) 22/\0<=3*((yR2 A B r) 10/2)+2*x_C (yR2 A B r)+xKB (yR2 A B r)-3*(x_B (yR2 A B r)-(yR2 A B r) 14)+6*((yR2 A B r) 4+(yR2 A B r) 5)-2*(yR2 A B r) 5-8*(yR2 A B r) 6+((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+2*(yR2 A B r) 22))))):=by
  have zd:=kFU A B r S ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
  have jy:=(a7 input J e Jn en gPow dPow S).1
  rcases kFV A B f df S (((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left) with tw4|⟨tt,tcap,hua⟩
  ·left
   apply ac.pe8c1 dn zd jy
   have pt (x:L):=kLR (hp x) (uqy data input x (hp x)) (tw4 x) (tag x).node (tag x).width
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
   exact pay
  right
  by_cases hi:59920<=xKB (yR2 A B r)
  ·left
   refine ⟨hi,?_⟩
   apply ac.pe8d dn zd jy (jJa (A:=A) (B:=B) (r:=r) S)
   have pt (x:L):=kLW (hp x) (uqy data input x (hp x)) (K7C data input x) (kZS data input x) (hua x).2.2 (nn x) (jJ9 data input x)
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
   exact pay
  right
  refine ⟨le_of_not_ge hi,?_⟩
  have jf:=(jJA input J e Jn en gPow dPow S).resolve_left hi
  have lc:YKJ l⊆S:=(Finset.subset_union_right.trans Finset.subset_union_left)
  have nddeg:=ucP.udu
  have am:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
  have nz:=plane_ne input.bn
  have nn':=plane_ne am
  have ql:((∑x∈S,ord x l:ℤ):ℚ)=yR2 A B r 9:=by
   rw[ucW l S lc]
   unfold l
   rw[uec _ _ (div_ne_zero nz nn'),ufz nz nn',
      spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
   rfl
  have ptCt (x:L) :
   let k:=ord x (ext A.terminalK)
   let e:=ord x (ext (A.terminalY B))
   let r:=2*ord x (ext (A.terminalD B))+e
   let g:=ord x (ext (planeMap (A.secondG B)))
   let w:=g-ord x (ext R)
   let a:=ord x (ext (planeMap (D.gj 2)))
   let z:=ord x (ext (planeMap B.den))
   let i:=ucY D x
   let b:=uem D x
   let v:=udQ D x
   let δ:=ord x (xmE f/f)
   let M:=ord x l
   let ch:=ord x Λ+M
   let cr:=u4H D x
   let mark:=kMk D x
   let pure:=kPf D x
   let out:=kLZ D x
   (xmE v₀=0->0<=4*k+8*r-6*e-5*w-g+12*i-11*v+a-(a%2)+(4*δ)+2*(g-g%16)+6*(if 0<g then e else 0)-3*M)/\
   (xmE v₀≠0->(0<=31262*k+16234*r-15905*e-23567*w-6077*g+67175*i-4356*b-62481*v+2735*a-2735*(a%2)+6077*(4*δ)+7118*(g-g%16)+2*z+11640*(if 0<g then e else 0)+8791*cr+3687*mark+6722*pure+1201*out+1636*ch)/\(0<=2483*k+1275*r-339*e-1889*w-465*g+10000*i-4995*b-4950*v+254*a-254*(a%2)+465*(4*δ)+578*(g-g%16)+769*cr+212*mark+444*pure+68*out+140*ch)/\(0<=6*k+2*r-2*e-5*w+20*i-10*b-11*v+2*a-2*(a%2)+2*(g-g%16)+(if 0<g then e else 0)+7*cr+17*pure+out)/\(0<=21*k+7*r-3*e-18*w+80*i-43*b-20*v+3*a-3*(a%2)+7*(g-g%16)+23*cr+17*mark+ch)/\(0<=3*k+2*r+e-3*w+6*i-2*b-8*v+(g-g%16)+2*mark)):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
   let N:=data.pointNumbers x m
   have ft:=hp x
   have mid:=uqy data input x ft
   have me:ord x l=N.middle:=u38 data input x m
   have mm:=K3s data input x
   have low:-ucY D x<=N.firstCoefficient:=by rw[atx.site_values.2.1];exact pr.uiX
   have fo:N.leading+N.middle=2*N.firstCoefficient+N.initialSource:=pr.first_factor
   have fr:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
   have sr:N.finalSource=0\/N.finalSource=1:=pr.second_source_simple
   have ds:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
   have cn:0<=N.crossPolynomial:=pr.cross_polynomial_nonneg
   have par:N.firstCoefficient%2=N.finalSource:=by clear * - fr sr;omega
   have hi:N.firstCoefficient<=2*N.terminalDenominator+N.finalSource:=by clear * - fr ds cn;omega
   have si:N.initialSource=0\/N.initialSource=1:=pr.first_source_simple
   have s0:0<=N.initialSource:=by omega
   have s1:N.initialSource<=1:=by omega
   have fe:=kRD data input x e dPow hf pr ft.gd ft.zd
   have sx:=jJ8 data x atx pr
   dsimp only at sx
   rw[←atx.site_values.2.1] at sx
   dsimp only
   rw[me]
   constructor
   ·intro dn0
    obtain ⟨a0,b0⟩:=fe.1 dn0
    exact kLS ft mid mm fo low par hi s0 s1 a0 b0
   intro dn0
   obtain ⟨a0,b0⟩:=fe.2 dn0
   change min _ _<=ord x Λ+ord x l at a0
   rw[me] at a0
   change _<=ord x Λ+ord x l at b0
   rw[me] at b0
   refine ⟨kLT ft mid (tag x).width mm (nn x) (jJ9 data input x) (mn x)
     (show 0<=kPf D x by unfold kPf;split <;> decide)
     (show 0<=kLZ D x by unfold kLZ;split <;> decide)
     (kMl data input x)
     (fun hi hv hk hr he hw hg ha=>kPm data input x hk hr he hw hg ha hi hv)
     (kMm data input x)
     fo low par hi s0 s1 sx.1 sx.2 a0 b0,
     kLx ft mid (tag x).width mm (nn x) (jJ9 data input x) (mn x) (show 0<=kPf D x by unfold kPf;split <;> decide) (show 0<=kLZ D x by unfold kLZ;split <;> decide) (kMl data input x) (fun hi hv hk hr he hw hg ha=>kPm data input x hk hr he hw hg ha hi hv) (kMm data input x) fo low par hi s0 s1 sx.1 a0 b0,
     kLB ft mid (tag x).node mm (nn x) (jJ9 data input x) (show 0<=kPf D x by unfold kPf;split <;> decide) (show 0<=kLZ D x by unfold kLZ;split <;> decide) (kMm data input x) fo par hi s1,
     kLL ft mid (tag x).node (tag x).width mm (nn x) (jJ9 data input x) (mn x) (kMl data input x) fo low par hi s0 s1 sx.1 a0 b0,
     kLM ft mid (tag x).node (tag x).width (mn x) (kMl data input x)⟩
  by_cases dlog:xmE v₀=0
  ·left
   apply ac.pe8df dn jy ql
   have pt (x:L):=(ptCt x).1 dlog
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
   exact pay
  right
  have hΛ:=log_sum v₀ (Z5.nz dlog) dlog S Finset.subset_union_right
  change (∑x∈S,ord x Λ)<=0 at hΛ
  have qln:((∑x∈S,ord x Λ+∑x∈S,ord x l:ℤ):ℚ)<=yR2 A B r 9:=by
   rw[←ql]
   exact_mod_cast (show (∑x∈S,ord x Λ)+(∑x∈S,ord x l)<=(∑x∈S,ord x l) by omega)
  refine ⟨⟨?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  ·apply ac.pe8dn dn zd jy jf (jJa (A:=A) (B:=B) (r:=r) S) (kMn (A:=A) (B:=B) (r:=r) S) (kPn (A:=A) (B:=B) (r:=r) S) (kMo (A:=A) (B:=B) (r:=r) S) qln
   have pt (x:L):=((ptCt x).2 dlog).1
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
   exact pay
  ·apply ac.pe8do jy jf (jJa (A:=A) (B:=B) (r:=r) S) (kMn (A:=A) (B:=B) (r:=r) S) (kMo (A:=A) (B:=B) (r:=r) S)
   have pt (x:L):=kLU (hp x) (uqy data input x (hp x)) (kZS data input x) (jJf (hp x) (u26 data input x)) (tag x).node (tag x).width (nn x) (jJ9 data input x) (mn x) (show 0<=kLZ D x by unfold kLZ;split <;> decide) (kMm data input x)
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
   exact pay
  ·apply ac.pe8dn75_0 dn (jJa (A:=A) (B:=B) (r:=r) S) (kMn (A:=A) (B:=B) (r:=r) S) (kPn (A:=A) (B:=B) (r:=r) S) (kMo (A:=A) (B:=B) (r:=r) S) qln
   have pt (x:L):=((ptCt x).2 dlog).2.1
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
   exact pay
  ·apply ac.pe8dn75_1 jy jf (jJa (A:=A) (B:=B) (r:=r) S) (kPn (A:=A) (B:=B) (r:=r) S) (kMo (A:=A) (B:=B) (r:=r) S)
   have pt (x:L):=((ptCt x).2 dlog).2.2.1
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
   exact pay
  ·apply ac.pe8dn75_2 (jJa (A:=A) (B:=B) (r:=r) S) (kMn (A:=A) (B:=B) (r:=r) S) qln
   have pt (x:L):=((ptCt x).2 dlog).2.2.2.1
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
   exact pay
  ·apply ac.pe8dn75_3 (kMn (A:=A) (B:=B) (r:=r) S)
   have pt (x:L):=((ptCt x).2 dlog).2.2.2.2
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
   exact pay
 apply ac.e8lo63 alt dn (jJa (A:=A) (B:=B) (r:=r) S) (kMn (A:=A) (B:=B) (r:=r) S)
  (kPn (A:=A) (B:=B) (r:=r) S) (kMo (A:=A) (B:=B) (r:=r) S)
  (by change 0<=((uo7 D).card:ℚ);positivity)
  (by change 0<=((uiU.spots D).card:ℚ);positivity)
  (by change 0<=((urW D).card:ℚ);positivity)
  (by change 0<=((u2S D).card:ℚ);positivity)
  (by
    change ((u2S D).card:ℚ)<=(D.n1:ℚ)
    apply Nat.cast_le.mpr
    unfold ubN.n1
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.1⟩)
  (by
    change ((uo7 D).card:ℚ)<=((urW D).card:ℚ)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    obtain ⟨h1,h2,h3,_⟩:=(Finset.mem_filter.mp hi).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1,h2,h3⟩)
 ·have pt (x:L):=K69 (kFW data input x) (tag x).node (tag x).width (hp x) (nn x) (jJ9 data input x) (mn x) ⟨kMl data input x⟩
    (show 0<=kPf D x by unfold kPf;split <;> decide)
    (show 0<=kLZ D x by unfold kLZ;split <;> decide)
    ⟨fun hi _ hv he hk hr hw hg ha=>kPm data input x hk hr he hw hg ha hi hv⟩
    ⟨fun _ _ _ he hk hr _ hg ha=>kMm data input x hk hr he hg ha⟩
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=K65 (kFW data input x) (tag x).node (tag x).width (hp x) (nn x) (jJ9 data input x) (mn x) ⟨kMl data input x⟩
    (show 0<=kPf D x by unfold kPf;split <;> decide)
    (show 0<=kLZ D x by unfold kLZ;split <;> decide)
    ⟨fun hi _ hv he hk hr hw hg ha=>kPm data input x hk hr he hw hg ha hi hv⟩
    ⟨fun _ _ _ he hk hr _ hg ha=>kMm data input x hk hr he hg ha⟩
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=K66 (kFW data input x) (tag x).node (tag x).width (hp x) (nn x) (jJ9 data input x) (mn x) ⟨kMl data input x⟩
    (show 0<=kPf D x by unfold kPf;split <;> decide)
    (show 0<=kLZ D x by unfold kLZ;split <;> decide)
    ⟨fun hi _ hv he hk hr hw hg ha=>kPm data input x hk hr he hw hg ha hi hv⟩
    ⟨fun _ _ _ he hk hr _ hg ha=>kMm data input x hk hr he hg ha⟩
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=K67 (kFW data input x) (tag x).node (tag x).width (hp x) (nn x) (jJ9 data input x) (mn x) ⟨kMl data input x⟩
    (show 0<=kPf D x by unfold kPf;split <;> decide)
    (show 0<=kLZ D x by unfold kLZ;split <;> decide)
    ⟨fun hi _ hv he hk hr hw hg ha=>kPm data input x hk hr he hw hg ha hi hv⟩
    ⟨fun _ _ _ he hk hr _ hg ha=>kMm data input x hk hr he hg ha⟩
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=K68 (kFW data input x) (tag x).node (tag x).width (hp x) (nn x) (jJ9 data input x) (mn x) ⟨kMl data input x⟩
    (show 0<=kPf D x by unfold kPf;split <;> decide)
    (show 0<=kLZ D x by unfold kLZ;split <;> decide)
    ⟨fun hi _ hv he hk hr hw hg ha=>kPm data input x hk hr he hw hg ha hi hv⟩
    ⟨fun _ _ _ he hk hr _ hg ha=>kMm data input x hk hr he hg ha⟩
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
theorem jJh (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
  (df₂:(J*e).derivative≠0)
  (f:EL) (hf:rho data=f^(8)):Bill (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let S:=kFT A B
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S (Finset.Subset.refl S)
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have pt (x:L) :
  let i:=ucY D x
  let b:=uem D x
  let v:=udQ D x
  let k:=ord x (ext A.terminalK)
  let t:=2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))
  let y:=ord x (ext (A.terminalY B))
  let g:=ord x (ext (planeMap (A.secondG B)))
  let w:=g-ord x (ext R)
  let a:=ord x (ext (planeMap (D.gj 2)))
  let c:=uf0 3 J x
  0<=3*k+10*t-5*y-8*w+4*c+13*i+3*b-15*v+1*(a-a%2):=by
  obtain ⟨kind,atSite⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x atSite
  obtain ⟨_,ai,av⟩:=atSite.site_values
  let n:=data.pointNumbers x m
  change TerminalPointRows kind n at pr
  have hg:=uk9 3 J Jn x
  have hz:=uk9 3 e en x
  dsimp only at hg hz
  rw[← gPow] at hg
  rw[← dPow] at hz
  have dg:n.secondNumerator%8=0:=hg.2.1
  have dz:n.secondDenominator%8=0:=hz.2.1
  have hc:uf0 3 J x=n.secondNumerator-n.secondNumerator%16:=
   charge_at 3 (by decide) J Jn gPow x
  have h:=rho_order data x m pr
  rw[hf,ord_pow x fn] at h
  change ((8:ℕ):ℤ)*ord x f=n.secondDenominator+n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection) at h
  have td:(n.determinantRoot-(2*n.terminalDenominator+n.finalSource)+
    (n.secondNumerator-n.firstDirection))%8=0:=by omega
  have st:=u6G data input atSite pr
  have es:=kU9 (c:=uf0 3 J x) (P:=8) pr st (.inl rfl)
   (Int.dvd_iff_emod_eq_zero.mpr dg) (by omega) (by omega)
  dsimp only
  rw[ai,av]
  rcases es.cases with wi|⟨wm,wv,wp,gg⟩
  ·exact kFZ st es.an es.cn td wi
  exact kGa st es.an (by clear * - gg;omega) dg hc td wm wv wp
 apply ac.d8
 have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
 exact pay
end
end
section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 3400000
set_option maxRecDepth 6500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
local notation "jK" => algebraMap K L
section
set_option maxHeartbeats 2800000 in
private theorem a9 {H g c:ℤ} (hp:0<H) (mo:g%H=0)
    (cost:c=H*(g/H-(g/H)%2)) (upper:g<=H\/2*H<=g) :
    (g<=2*H\/3*H<=g)/\(g<=3*H\/4*H<=g)/\(g<=H\/3*H<=g\/g<=c):=by
 have dv:=Int.dvd_iff_emod_eq_zero.mpr mo
 have am:g<=2*H\/3*H<=g:=by
  by_cases le:g<=2*H
  ·exact Or.inl le
  have t:=Int.le_of_dvd (show 0<g-2*H by omega) (dvd_sub dv (dvd_mul_left _ 2))
  omega
 refine ⟨am,?_,?_⟩
 ·by_cases le:g<=3*H
  ·exact Or.inl le
  have t:=Int.le_of_dvd (show 0<g-3*H by omega) (dvd_sub dv (dvd_mul_left _ 3))
  omega
 ·rcases upper with le|ge
  ·exact Or.inl le
  obtain le|gt:=am
  ·have eq:=le_antisymm le ge
   rw [eq,Int.mul_ediv_cancel _ hp.ne'] at cost
   norm_num at cost
   omega
  ·exact Or.inr (Or.inl gt)
private theorem ab {p g d:ℤ} (pd:d∣p) (gd:d∣g) :
    (p<=g\/g+d<=p)/\(p<=g+d\/g+2*d<=p):=by
 constructor
 ·by_cases pl:p<=g
  ·exact Or.inl pl
  have:=Int.le_of_dvd (show 0<p-g by omega) (dvd_sub pd gd)
  omega
 ·by_cases pl:p<=g+d
  ·exact Or.inl pl
  have:=Int.le_of_dvd (show 0<p-(g+d) by omega) (dvd_sub pd (dvd_add gd (dvd_refl _)))
  omega
set_option maxHeartbeats 4300000 in
theorem jJL (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0)
  (j7:6<=j) (f:EL) (df:xmE f≠0) (hf:rho data=f^(2^0))
  (tw:∀x:L,(ord x (ext (A.terminalY B))+ord x f)%4<=1) :
  Bill (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let y₀:=ext (A.terminalY B)
 let M:=y₀*f
 let G:=ext (planeMap (A.secondG B))
 let h:ℤ:=2^j
 have hb:64<=h:=show (2:ℤ)^6<=2^j from pow_le_pow_right₀ (by decide) j7
 have fn:f≠0:=u3X.nz df
 have yn:y₀≠0:=(_root_.map_ne_zero_iff ext (ext).injective).mpr (A.ulL B)
 have mn:M≠0:=mul_ne_zero yn fn
 have mo (x:L):ord x M=ord x y₀+ord x f:=ord_mul x yn fn
 have hp:=at_frame data input j 0 (by omega) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have charges (x:L):
    0<=uf0 j J x/\ord x G-h<=uf0 j J x/\
    (ord x G<=0\/h<=ord x G)/\(ord x G<=h\/2*h<=ord x G):=by
  have t:=uk9 j J Jn x
  dsimp only at t
  rw[←gPow,Nat.cast_pow,Nat.cast_ofNat] at t
  exact t.2.2.2
 let base:=kFT A B ∪ YKJ (xmE f/f)
 by_cases dz:xmE M=0
 ·let S:=base
  have ac:=account data input j J e Jn en gPow dPow df₂ S Finset.subset_union_left
  have dn:=log_sum f fn df S Finset.subset_union_right
  have pt (x:L):=Kaq (hp x) (by omega) (uqy data input x (hp x)) (by
   have ht:=tw x
   have ev:ord x M%2≠1:=fun ho=>(uq2 x mn ho).1 dz
   rw[mo] at ev
   change (ord x y₀+ord x f)%4<=1 at ht
   change (ord x y₀+ord x f)%4=0
   omega)
  apply ac.uACq dn
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
 have aux (x:L) :
   (ord x G<=2*h\/3*h<=ord x G)/\(ord x G<=3*h\/4*h<=ord x G)/\
   (ord x G<=h\/3*h<=ord x G\/ord x G<=uf0 j J x):=by
  have t:=uk9 j J Jn x
  dsimp only at t
  rw[←gPow,Nat.cast_pow,Nat.cast_ofNat] at t
  exact a9 (by positivity) t.2.1 t.2.2.1 (charges x).2.2.2
 have am:16∣h:=show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)
 have ao:64∣h:=show (2:ℤ)^6∣2^j from pow_dvd_pow _ j7
 let cut:ℕ:=j-1
 have lowcut:j-2<=cut:=by unfold cut;omega
 have highcut:cut<=j-1:=le_rfl
 rcases u84 (xmE M) cut with ⟨R₁,form⟩|⟨l,lj,R₁,dr,form⟩
 ·let S:=base ∪ (YKJ (xmE M) ∪ YKJ M)
  have ac:=account data input j J e Jn en gPow dPow df₂ S
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have dn:=log_sum f fn df S (Finset.subset_union_right.trans Finset.subset_union_left)
  have yn₁:=u3X.sum_first mn dz S
   (Finset.subset_union_left.trans Finset.subset_union_right)
   (Finset.subset_union_right.trans Finset.subset_union_right)
  have rn:R₁≠0:=by intro z;apply dz;rw[form,z,zero_pow (by positivity)]
  have yr (x:L): -((ord x y₀+ord x f)%2)<=ord x (xmE M)-ord x M:=by
   rw[←mo];have b:=ugV x mn dz;omega
  have hd:2*(2:ℤ)^cut=h:=by
   rw[mul_comm,←pow_succ,show j-1+1=j by omega]
  have rising (x:L) (_:ord x G=h) (large:h+2<=ord x y₀+ord x f) :
    3*h<=2*(ord x (xmE M)-ord x M+ord x y₀+ord x f):=by
   have dv:(2:ℤ)^cut∣ord x (xmE M):=by
    rw[form,ord_pow x rn,Nat.cast_pow,Nat.cast_ofNat]
    exact dvd_mul_right _ _
   have gt:(2:ℤ)^cut∣h:=by rw[←hd];exact dvd_mul_left _ _
   have lo:=ugV x mn dz
   rw[mo] at lo ⊢
   have step:=Int.le_of_dvd (show 0<ord x (xmE M)-h by omega) (dvd_sub dv gt)
   omega
  have pt (x:L):=Kao (hp x) (by omega) (uqy data input x (hp x)) (tw x)
    (height:=h) (by omega) am (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.2 (charges x).1 (charges x).2.1 (yr x) (rising x)
  apply ac.uACp dn yn₁
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
 ·let S:=(base ∪ YKJ (ext (planeMap B.den))) ∪ (YKJ (xmE R₁) ∪ YKJ M)
  have ac:=account data input j J e Jn en gPow dPow df₂ S
    (by intro x hx;dsimp only [S,base];simp[hx])
  have dn:=log_sum f fn df S (by intro x hx;dsimp only [S,base];simp[hx])
  have yn₁:=u3X.sum_power mn dz dr l form S
   (Finset.subset_union_left.trans Finset.subset_union_right)
   (Finset.subset_union_right.trans Finset.subset_union_right)
  let d:ℤ:=2^l
  let X₁:=ext (planeMap e)
  let U₁:=(X₁^(2^(j-l)))^2
  have dy:xmE y₀=(U₁^2)^(2^l):=by
   have der₂ (p:K[X]):(p^2).derivative=0:=by
    rw[pow_two,derivative_mul,mul_comm (derivative p) p]
    exact CharTwo.add_self_eq_zero _
   have der₄ (p:K[X]):(p^4).derivative=0:=by rw[show (4:ℕ)=2*2 by decide,pow_mul,der₂]
   have dy₀:(k3t (C A.eta) B.num B.den).derivative=B.den^4:=by
    simp only[k3t,derivative_add,derivative_mul,der₄,derivative_X,der₂,mul_zero,zero_mul,add_zero,zero_add,mul_one]
   change xmE (ext (algebraMap K[X] E (k3t (C A.eta) B.num B.den)))=_
   rw[uh8,ufU,dy₀,dPow,map_pow,map_pow,map_pow,map_pow]
   change (X₁^(2^j))^4=(((X₁^(2^(j-l)))^2)^2)^(2^l)
   simp only[←pow_mul]
   congr 1
   calc
    _=(2^(j-l)*2^l)*4:=by rw[←pow_add,show j-l+l=j by omega]
    _=_:=by ring
  let tax (x:L):=(2:ℤ)^l*ord x (xmE R₁)-ord x M
  have yl (x:L): -d-(ord x y₀+ord x f)%2<=tax x:=by
   have b:=u3X.K2w x mn dz dr l form
   unfold tax;rw[←mo];omega
  have ny (x:L) (u0:ord x f=0) (_:0<ord x (f+1)) :
    ord x (f+1)-d-(ord x (f+1)+ord x y₀)%2<=tax x:=by
   have b:=u3X.near_bound x yn df dr l form dy
   unfold tax;rw[mo,u0,add_comm (ord x (f+1)) (ord x y₀)];omega
  have zy (x:L) (_:ord x G=0) :
    let m:=ord x y₀+ord x f-ord x (ext (planeMap B.den))
    (0<=m-> -m<=tax x)/\(m<0->m-2<=tax x):=by
   have dv:2*(2:ℤ)^l∣(2:ℤ)^j:=by
    rw[mul_comm,←pow_succ];exact pow_dvd_pow _ (by omega)
   have t:=u3X.small_zero x mn dz dr l form _ (dvd_trans dv (hp x).zd)
   dsimp only[tax];rw[←mo];exact t
  have ep:1<=d:=show 0<(2:ℤ)^l by positivity
  have rnd (x:L):let p:=ord x y₀+ord x f+tax x;
                 (p<=ord x G\/ord x G+2*d<=p)/\(p<=ord x G+2*d\/ord x G+4*d<=p):=by
   have dv:2*d∣(2:ℤ)^j:=by
    unfold d
    rw[mul_comm,←pow_succ];exact pow_dvd_pow _ (by omega)
   have ds:2∣ord x (xmE R₁):=by
    have rn:xvp R₁≠0:=by intro h;apply dr;rw[xmE,h,zero_pow (by decide)]
    rw[xmE,ord_pow x rn,Nat.cast_ofNat];exact dvd_mul_right _ _
   have dd:2*d∣ord x y₀+ord x f+tax x:=by
    unfold tax
    rw[←mo,add_sub_cancel,mul_comm (2:ℤ) d]
    exact mul_dvd_mul_left _ ds
   have rr:=ab dd (show 2*d∣ord x G from dvd_trans dv (hp x).gd)
   dsimp only
   clear * - rr
   omega
  by_cases edge:l+2=j
  ·have hh:4*d=h:=by
    change (2:ℤ)^2*2^l=2^j
    rw[←pow_add,show 2+l=j by omega]
   have rnew (x:L):let p:=ord x y₀+ord x f+tax x;
                  (p<=ord x G-2*d\/ord x G<=p)/\(p<=ord x G+4*d\/ord x G+6*d<=p):=by
    have dv:2*d∣(2:ℤ)^j:=by
     unfold d
     rw[mul_comm,←pow_succ];exact pow_dvd_pow _ (by omega)
    have ds:2∣ord x (xmE R₁):=by
     have rn:xvp R₁≠0:=by intro h;apply dr;rw[xmE,h,zero_pow (by decide)]
     rw[xmE,ord_pow x rn,Nat.cast_ofNat];exact dvd_mul_right _ _
    have dd:2*d∣ord x y₀+ord x f+tax x:=by
     unfold tax
     rw[←mo,add_sub_cancel,mul_comm (2:ℤ) d]
     exact mul_dvd_mul_left _ ds
    have gg:2*d∣ord x G:=dvd_trans dv (hp x).gd
    have rn:=(ab dd (dvd_sub gg (dvd_refl (2*d)))).1
    have rp:=(ab dd (dvd_add gg (dvd_mul_of_dvd_right (dvd_refl (2*d)) (2:ℤ)))).1
    dsimp only
    clear * - rn rp
    omega
   have xf:=kFU A B r S (Finset.subset_union_right.trans Finset.subset_union_left)
   have alt:((0<=285*((yR2 A B r) 10/2)+441*x_C (yR2 A B r)-186*xKB (yR2 A B r)-153*(x_B (yR2 A B r)-(yR2 A B r) 14)-285*x_B (yR2 A B r)+900*((yR2 A B r) 4+(yR2 A B r) 5)+24*(yR2 A B r) 5-882*(yR2 A B r) 6+3*(yR2 A B r) 8-3*((uby.denominator (D.gj 2)).natDegree:ℚ)+255*0+10*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+30*(((yR2 A B r) 18-(yR2 A B r) 19)/2)+30*0)):=by
    have aw:16∣d:=by clear * - hh ao;omega
    have ap:16<=d:=by clear * - hh hb;omega
    have pt (x:L):=kLY (hp x) j7 (tw x) (height:=h) (charges x).2.2.1 (aux x).2.2 (charges x).1 (charges x).2.1 hh ap aw (yl x) (ny x) (rnd x).1 (rnd x).2 (rnew x).1
    unfold tax at pt
    apply ac.pzh75 dn xf yn₁
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] using pay
   have pt (x:L):=Kar (hp x) (by omega) (uqy data input x (hp x)) (tw x)
     (height:=h) (by omega) am (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.2 (charges x).1 (charges x).2.1 ep hh (yl x) (ny x) (zy x) (rnd x).1 (rnd x).2
      hb ao (dvd_trans (show (2:ℤ)^6∣2^j from pow_dvd_pow _ j7) (hp x).gd) (aux x).2.1
   unfold tax at pt
   apply ac.uAQK alt dn yn₁
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
  have es:8*d=h\/16*d<=h:=by
   by_cases hj:l+3=j
   ·left
    change (2:ℤ)^3*2^l=2^j
    rw[←pow_add,show 3+l=j by omega]
   right
   change (2:ℤ)^4*2^l<=2^j
   rw[←pow_add]
   exact pow_le_pow_right₀ (by decide) (by omega)
  have pt (x:L):=Kb9 (hp x) (by omega) (uqy data input x (hp x)) (tw x)
    (height:=h) (by omega) am (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.2 (charges x).1 (charges x).2.1 ep es (yl x) (ny x) (zy x) (rnd x).1 (rnd x).2
  unfold tax at pt
  apply ac.uAQI dn yn₁
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
set_option maxHeartbeats 5600000 in
theorem jJR (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:xmE f≠0) (hf:rho data=f^(2^0))
  (tw:∀x:L,(ord x (ext (A.terminalY B))+ord x f)%4<=1)
  (zr:∀ x:L,(ord x (ext (A.terminalY B))+ord x f)%2=0\/
     (ord x (ext (A.terminalY B))+ord x f-1)%8=0)
  (pick:Z5.kXl (ext (A.terminalY B)) f):K7m (yR2 A B r):=by
 let y₀:=ext (A.terminalY B)
 let S:=kFT A B ∪ YKJ (xmE f/f)
 have hp:=at_frame data input 5 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have sp:=kuV J e en gPow dPow
 have fn:f≠0:=Z5.nz df
 have mo (x:L):ord x (y₀*f)=ord x y₀+ord x f:=ord_mul x sp.nz fn
 have near (x:L) (hu:ord x f=0) (hn:0<ord x (f+1)) (hg:0<ord x (ext (planeMap (A.secondG B)))) :
   Z5.Near y₀ f x:=by
  have t:=hp x
  refine ⟨t.st.en,t.st.eu,?_,hu,hn⟩
  have nn:B.den≠0:=by rw[dPow];exact pow_ne_zero _ en
  dsimp only[y₀]
  rw[kuT,ord_pow x (kuR nn)]
  rcases t.cases with l|r
  ·exact False.elim ((ne_of_gt hg) l.1)
  rw[r.2.1,mul_zero]
 obtain ⟨L₀,deg,yl,ny⟩:=pick
 let S₀:=S ∪ YKJ L₀
 have ac:=account data input 5 J e Jn en gPow dPow df₂ S₀
    (Finset.subset_union_left.trans Finset.subset_union_left)
 have dn:=log_sum f fn df S₀ (Finset.subset_union_right.trans Finset.subset_union_left)
 have dy:(∑ x∈S₀,ord x L₀)<=0:=by
  rw[ucW _ S₀ Finset.subset_union_right]
  exact deg
 have hw:=flex_frame false data input 5 0 (by decide) (by decide) (by simp) J e Jn en gPow dPow f df hf
 have pt (x:L):=
  kPo (hp x) (tw x) (zr x)
    (y:=ord x L₀) (by have hx:=yl x;rw[mo] at hx;exact hx)
    (fun hu hn hg => ⟨Z5.kuS df x hu,ny x (near x hu hn hg) _ (hp x).gd⟩)
    (K6a data input x (hw x)).node (uqy data input x (hp x))
 apply K7n ac dn dy
 have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
 simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
private theorem al {x:ℕ->ℚ} {z:ℚ} {i b v k t e w g a z0 c d y sp zh:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t e w g a z0 c)
  (dn:d<=0) (dy:y<=0)
  (pa:721*(db:ℤ)+373*dp<=443*k+294*(2*t+e)-115*e-128*(g-w)-311*g+900*i-328*b-891*v+179*d+132*y)
  (pb:0<=1729*k+1271*(2*t+e)-1226*e-813*(g-w)-887*g+6000*i-2073*b-6000*v+45*d+842*y)
  (pc:0<=1828*k+1172*(2*t+e)-455*e-514*(g-w)-1272*g+6000*i-2179*b-6000*v+717*d+555*y)
  (pd:8700*(db:ℤ)+4850*dp<=3002*k+1925*(2*t+e)-751*e-847*(g-w)-2088*g+6000*i-956*b-5999*v+1174*d+914*y)
  (pe:0<=2125*k+2119*(2*t+e)-2114*e-1311*(g-w)-1064*g+3474*i-25*b-1509*v+5*d+1060*y)
  (pf:0<=4*k+(2*t+e)-e-(g-w)-2*g+12*i-4*b-8*v+2*y+2*sp)
  (am:(sp:ℚ)=x 23) (dz:zh<=0)
  (pg:106*(db:ℤ)+62*dp-49*dt<=38*k+24*(2*t+e)-10*e-6*(g-w)-32*g+75*i-75*v+13*d+5*y+15*zh\/
    908*(db:ℤ)+481*dp+41*dt<=359*k+122*(2*t+e)-43*e-68*(g-w)-219*g+662*i-160*b-578*v+79*d+140*y/\
      (K7m x\/K7z x db dp dt)):
  K7y x z db dp dt:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 have dy:=Int.cast_le (R:=ℚ).mpr dy
 have pa:=Int.cast_le (R:=ℚ).mpr pa
 have pb:=Int.cast_le (R:=ℚ).mpr pb
 have pc:=Int.cast_le (R:=ℚ).mpr pc
 have pd:=Int.cast_le (R:=ℚ).mpr pd
 have pe:=Int.cast_le (R:=ℚ).mpr pe
 have pf:=Int.cast_le (R:=ℚ).mpr pf
 push_cast at dn dy pa pb pc pd pe pf
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pa,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pb,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pc,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pd,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pe,dn,dy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pf,dy,am]
 ·have dz:=Int.cast_le (R:=ℚ).mpr dz
  push_cast at dz
  rcases pg with pg|⟨pg,fork⟩
  ·left
   have pg:=Int.cast_le (R:=ℚ).mpr pg
   push_cast at pg
   linarith only[ii,iv,ik,ir,ie,iw,ig,pg,dn,dy,dz]
  ·right
   refine ⟨?_,fork⟩
   have pg:=Int.cast_le (R:=ℚ).mpr pg
   push_cast at pg
   linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pg,dn,dy]
private theorem aj {v:K[X]} (vn:v≠0) (S:Finset L)
  (hv:YKJ (ext (planeMap v))⊆S) :
  (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[ucW _ S hv,uec _ _ nz,spatialDegree_algebraMap]
set_option maxHeartbeats 5600000 in
theorem jJS (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^5)) (dPow:B.den=e^(2^5))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:xmE f≠0) (hf:rho data=f^(2^0))
  (dlog:xmE (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)=0)
  (bc:xmE (ux6 A B)≠0)
  (tw:∀x:L,(ord x (ext (A.terminalY B))+ord x f)%4<=1) :
  Bill (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)\/uoJ A B r:=by
 let y₀:=ext (A.terminalY B)
 let S:=kFT A B ∪ YKJ (xmE f/f)
 have hp:=at_frame data input 5 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have sp:=kuV J e en gPow dPow
 have fn:f≠0:=Z5.nz df
 have mo (x:L):ord x (y₀*f)=ord x y₀+ord x f:=ord_mul x sp.nz fn
 have tw' (x:L):ord x (y₀*f)%4<=1:=by rw[mo];exact tw x
 have ce (x:L):let g:=ord x (ext (planeMap (A.secondG B)));uf0 5 J x=g-g%64:=by
  have t:=uk9 5 J Jn x
  dsimp only at t
  rw[←gPow] at t
  have ce:=t.2.2.1
  have g0:=t.2.1
  clear * - ce g0
  dsimp only
  norm_num at ce g0 ⊢
  omega
 rcases Z5.Kfp sp df tw' with ⟨R₀,form⟩|⟨T₀,deg,alt⟩
 ·let M:=y₀*f
  have mn:M≠0:=mul_ne_zero sp.nz fn
  by_cases dz:xmE M=0
  ·have ac:=account data input 5 J e Jn en gPow dPow df₂ S Finset.subset_union_left
   have dn:=log_sum f fn df S Finset.subset_union_right
   have pt (x:L):=Kaq (hp x) (by decide) (uqy data input x (hp x)) (by
    have ht:=tw x
    have ev:ord x (y₀*f)%2≠1:=fun ho=>(uq2 x mn ho).1 dz
    rw[mo] at ev
    change (ord x y₀+ord x f)%4<=1 at ht
    change (ord x y₀+ord x f)%4=0
    omega)
   left;apply ac.uACq dn
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
  let S₅:=S ∪ (YKJ (xmE M) ∪ YKJ M)
  have ac:=account data input 5 J e Jn en gPow dPow df₂ S₅
    (Finset.subset_union_left.trans Finset.subset_union_left)
  have dn:=log_sum f fn df S₅ (Finset.subset_union_right.trans Finset.subset_union_left)
  have dy:=u3X.sum_first mn dz S₅
   (Finset.subset_union_left.trans Finset.subset_union_right)
   (Finset.subset_union_right.trans Finset.subset_union_right)
  have rn:R₀≠0:=by intro z;apply dz;rw[show M=y₀*f from rfl,form,z,zero_pow (by positivity)]
  let G:=ext (planeMap (A.secondG B))
  let h:ℤ:=32
  have charges (x:L):
     0<=uf0 5 J x/\ord x G-h<=uf0 5 J x/\
     (ord x G<=0\/h<=ord x G)/\(ord x G<=h\/2*h<=ord x G):=by
   have t:=uk9 5 J Jn x
   dsimp only at t
   rw[←gPow,Nat.cast_pow,Nat.cast_ofNat] at t
   exact t.2.2.2
  have aux (x:L) :
    (ord x G<=2*h\/3*h<=ord x G)/\(ord x G<=3*h\/4*h<=ord x G)/\
    (ord x G<=h\/3*h<=ord x G\/ord x G<=uf0 5 J x):=by
   have t:=uk9 5 J Jn x
   dsimp only at t
   rw[←gPow,Nat.cast_pow,Nat.cast_ofNat] at t
   exact a9 (by positivity) t.2.1 t.2.2.1 (charges x).2.2.2
  have am:16∣h:=by decide
  have hb:16<=h:=by decide
  have pt (x:L):=Kao (hp x) (by decide) (uqy data input x (hp x)) (tw x)
    (height:=h) (by omega) am (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.2 (charges x).1 (charges x).2.1 (y:=ord x (xmE M)-ord x M)
   (by
    change -((ord x y₀+ord x f)%2)<=_
    rw[←mo];have lo:=ugV x mn dz
    change ord x M-ord x M%2<=ord x (xmE M) at lo
    change -((ord x M)%2)<=_
    omega)
   (by
    intro _ hi
    have dv:(16:ℤ)∣ord x (xmE M):=by
     rw[show M=y₀*f from rfl,form,ord_pow x rn,Nat.cast_pow,Nat.cast_ofNat]
     exact dvd_mul_right _ _
    have lo:=ugV x mn dz
    change 34<=ord x y₀+ord x f at hi
    change 96<=2*(ord x (xmE M)-ord x M+ord x y₀+ord x f)
    have mm:ord x M=ord x y₀+ord x f:=mo x
    clear * - dv lo hi mm
    omega)
  left;apply ac.uACp dn dy
  have pay:=Finset.sum_le_sum (s:=S₅) (fun x _ => pt x)
  simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
 let S':=S ∪ YKJ T₀
 have ac:=account data input 5 J e Jn en gPow dPow df₂ S'
   (Finset.subset_union_left.trans Finset.subset_union_left)
 have dn:=log_sum f fn df S' (Finset.subset_union_right.trans Finset.subset_union_left)
 have dy:(∑ x∈S',ord x T₀)<=0:=by
  rw[ucW _ S' Finset.subset_union_right]
  exact deg
 have near (x:L) (hu:ord x f=0) (hn:0<ord x (f+1)) (hg:0<ord x (ext (planeMap (A.secondG B)))) :
   Z5.Near y₀ f x:=by
  have t:=hp x
  refine ⟨t.st.en,t.st.eu,?_,hu,hn⟩
  have nn:B.den≠0:=by rw[dPow];exact pow_ne_zero _ en
  dsimp only[y₀]
  rw[kuT,ord_pow x (kuR nn)]
  rcases t.cases with l|r
  ·exact False.elim ((ne_of_gt hg) l.1)
  rw[r.2.1,mul_zero]
 rcases alt with ⟨⟨yl,ny⟩,big,aux,auxdeg,round,roundN,pick⟩|⟨yl,ny⟩
 ·right
  intro cut pole root tn cn pn moved
  right;left
  let S₂:=((S' ∪ YKJ aux) ∪ YKJ (ext (planeMap root)) ∪ YKJ (ext (planeMap cut))) ∪ YKJ (ext (planeMap pole))
  have le:S'⊆S₂:=Finset.subset_union_left.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have ac₂:=account data input 5 J e Jn en gPow dPow df₂ S₂
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans le))
  have dn₂:=log_sum f fn df S₂ (Finset.subset_union_right.trans (Finset.subset_union_left.trans le))
  have dy₂:(∑ x∈S₂,ord x T₀)<=0:=by
   rw[ucW _ S₂ (Finset.subset_union_right.trans le)]
   exact deg
  have dz₂:(∑ x∈S₂,ord x aux)<=0:=by
   rw[ucW _ S₂ (Finset.subset_union_right.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)))]
   exact auxdeg
  have ts:=aj tn S₂ (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have cs:=aj cn S₂ (Finset.subset_union_right.trans Finset.subset_union_left)
  have ps:=aj pn S₂ Finset.subset_union_right
  have hw:=flex_frame false data input 5 0 (by decide) (by decide) (by simp) J e Jn en gPow dPow f df hf
  have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let e:=ord x (ext (A.terminalY B))
    let r:=2*ord x (ext (A.terminalD B))+e
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let b:=uem D x
    let v:=udQ D x
    let d:=ord x (xmE f/f)
    let y:=ord x T₀
    let zh:=ord x aux
    721*ord x (ext (planeMap cut))+373*ord x (ext (planeMap pole))<=
      443*k+294*r-115*e-128*w-311*g+900*i-328*b-891*v+179*d+132*y/\
    0<=1729*k+1271*r-1226*e-813*w-887*g+6000*i-2073*b-6000*v+45*d+842*y/\
    0<=1828*k+1172*r-455*e-514*w-1272*g+6000*i-2179*b-6000*v+717*d+555*y/\
    8700*ord x (ext (planeMap cut))+4850*ord x (ext (planeMap pole))<=
      3002*k+1925*r-751*e-847*w-2088*g+6000*i-956*b-5999*v+1174*d+914*y/\
    0<=2125*k+2119*r-2114*e-1311*w-1064*g+3474*i-25*b-1509*v+5*d+1060*y/\
    0<=4*k+r-e-w-2*g+12*i-4*b-8*v+2*y+2*upo A B x/\
    (big=false->106*ord x (ext (planeMap cut))+62*ord x (ext (planeMap pole))-49*ord x (ext (planeMap root))<=38*k+24*r-10*e-6*w-32*g+75*i-75*v+13*d+5*y+15*zh)/\
    (big=true->908*ord x (ext (planeMap cut))+481*ord x (ext (planeMap pole))+41*ord x (ext (planeMap root))<=359*k+122*r-43*e-68*w-219*g+662*i-160*b-578*v+79*d+140*y):=by
   obtain ⟨kind,site⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x site
   obtain ⟨_,ai,av⟩:=site.site_values
   have ft:=hp x
   have node:=(K6a data input x (hw x)).node
   rw[ai,av] at ft
   rw[ai] at node
   dsimp only
   rw[ai,av]
   have bz:kind=.zero->uem D x=0:=by
    intro eq
    have st:TerminalSiteAt D x .zero:=eq ▸ site
    exact up1 st
   have nn:0<=ord x (ext (planeMap cut)):=by
    rw[ucj];exact Int.natCast_nonneg _
   have low:=yl x
   rw[mo] at low
   have hm:=moved data x m kind site pr
   have mid:=uqy data input x (hp x)
   rw[ai,av] at mid
   have aw:=Kfn pr hm ft bz nn (tw x) low
   have ao:=aw (fun hu hn hg=>⟨Z5.kuS df x hu,
      ny x (near x hu hn hg) _ (hp x).gd⟩) node
   have ap:=Kfo pr hm ft bz nn (tw x) low (fun hu hn hg=>⟨Z5.kuS df x hu,
      ny x (near x hu hn hg) _ (hp x).gd⟩) node mid (kWd data x df hf pr)
   have zr:=round x
   rw[mo] at zr
   have aq:=kXL pr hm ft bz nn (tw x) low (fun hu hn hg=>⟨Z5.kuS df x hu,
      ny x (near x hu hn hg) _ (hp x).gd⟩) node mid (kWd data x df hf pr)
      (big:=big) (zh:=ord x aux) zr (fun hu hn hg=>roundN x (near x hu hn hg))
   refine ⟨ao.1,ao.2.1,ao.2.2,ap.1,ap.2,?_,aq⟩
   unfold upo
   rw[ai,av]
   exact kXK ft (tw x) low (fun hu hn hg=>⟨Z5.kuS df x hu,
     ny x (near x hu hn hg) _ (hp x).gd⟩) node
  have pa:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).1)
  have pb:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.1)
  have pc:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.1)
  have pd:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.2.1)
  have pe:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.2.2.1)
  have pf:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.2.2.2.1)
  have sg:YKJ (ext (planeMap (A.secondG B)))⊆S₂:=by
   intro x hx
   apply le
   simp only [S',S,kFT,Finset.mem_union,hx,true_or]
  have paid:=VSE A B S₂ sg
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pa pb pc pd pe pf
  rw[paid] at pf
  refine al ac₂ dn₂ dy₂ pa pb pc pd pe pf rfl dz₂ ?_
  cases hb:big
  ·left
   have pg:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.2.2.2.2.1 hb)
   simpa only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps,ts] using pg
  ·right
   constructor
   ·have pg:=Finset.sum_le_sum (s:=S₂) (fun x _ => (pt x).2.2.2.2.2.2.2 hb)
    simpa only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps,ts] using pg
   rcases pick hb with light|h3
   ·left
    apply jJR data input J e Jn en gPow dPow df₂ f df hf tw _ light
    intro x
    have zr:=round x
    rw[mo,hb] at zr
    simpa only[Z5.usl,if_true] using zr
   right
   by_cases dlog:xmE (ext (planeMap (D.gj 1)/planeMap Ndom)*ext data.direction)≠0
   ·left
    exact Ke9 data input J e Jn en gPow dPow df₂ f df hf cut pole root tn cn pn moved dlog
   have dz:=not_ne_iff.mp dlog
   right
   by_cases db₀:xmE (uuL A B)≠0
   ·left
    exact KdR data input J e Jn en gPow dPow df₂ f df hf cut pole root tn cn pn moved h3 dz db₀
   right
   exact KdP data input J e Jn en gPow dPow df₂ f df hf cut pole root tn cn pn moved h3 dz (not_ne_iff.mp db₀)
 ·let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
  let v₀:=l*ext data.direction
  let Λ:=xmE v₀/v₀
  let χ:=xmE (ux6 A B)
  let J₃:=J^4
  let e₃:=e^4
  have gp:A.secondG B=J₃^(2^3):=by rw[gPow];unfold J₃;rw[←pow_mul];rfl
  have dp:B.den=e₃^(2^3):=by rw[dPow];unfold e₃;rw[←pow_mul];rfl
  let S₀:=kFT A B ∪ YKJ (xmE f/f) ∪ YKJ Λ ∪ YKJ l ∪ YKJ χ ∪ YKJ T₀
  have ac:=account data input 5 J e Jn en gPow dPow df₂ S₀ (by intro x hx;dsimp only[S₀];simp[hx])
  have fn:=Z5.nz df
  have dn:=log_sum f fn df S₀ (by intro x hx;dsimp only[S₀];simp[hx])
  have lc:YKJ l⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
  have nddeg:=ucP.udu
  have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
  have nz:=plane_ne input.bn
  have nn':=plane_ne nn
  have ql:((∑x∈S₀,ord x l:ℤ):ℚ)=yR2 A B r 9:=by
   rw[ucW l S₀ lc]
   unfold l
   rw[uec _ _ (div_ne_zero nz nn'),ufz nz nn',
      spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
   rfl
  left;apply Bill.z5PayYes73
  have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let y:=ord x (ext (A.terminalY B))
    let t:=2*ord x (ext (A.terminalD B))+y
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let v:=udQ D x
    let d:=ord x (xmE f/f)
    0<=1294*(i)-1452*(v)+363*(k)+888*(t)-443*(y)-4*(w)-726*(g)+363*(d)-41*(ord x l)+363*(ord x T₀):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have md:=uqy data input x (hp x)
   have ft:=hp x
   rw[ai,av] at ft md
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0\/N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=K7p data input x atx pr
   dsimp only
   rw[ai,av]
   have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
    have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
    obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
    have ny₀:y≠0:=by intro e;apply vv;rw[hy,e];simp
    have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
     unfold v₀
     rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,kRN data x m]
    rw[hy,ord_pow x ny₀,Nat.cast_ofNat] at mo
    omega
   have fee:=(kRO data x J₃ e₃ gp dp df hf pr dlog).2 bc
   have res:=Kb7 ft md pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
     (show 0<=N.initialSource by omega) (show N.initialSource<=1 by omega) pr.first_factor sp par fee (tw x)
      (show (if 8<=(ord x (ext (A.terminalY B))+ord x f)%16 then (-8:ℤ) else if 4<=(ord x (ext (A.terminalY B))+ord x f)%16 then -4 else 0)<=ord x T₀ by have tm:=yl x;rw[mo] at tm;exact tm)
      (Z5.kv5 df x) (Z5.kuS df x) (fun hu hn hg=>ny x (near x hu hn hg))
   rw[me]
   exact res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr pay
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
  have yg:(∑x∈S₀,ord x T₀)<=0:=by
   rw[ucW _ S₀ (by dsimp only[S₀];intro x hx;simp[hx])]
   exact deg
  have hh:=Int.cast_le (R:=ℚ).mpr yg
  simp only[Int.cast_zero] at hh
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pp,dd,ql,hh]
set_option maxHeartbeats 9200000 in
theorem high_all (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0)
  (j4:4<=j) (f:EL) (df:xmE f≠0) (hf:rho data=f^(2^0)) :
  Bill (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)\/uoJ A B r:=by
 let y:=(k3t (C A.eta) B.num B.den).map jK
 let a:=(jK A.eta)^2
 let P:=mpol y f
 let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
 let v₀:=l*ext data.direction
 let Λ:=xmE v₀/v₀
 let χ:=xmE (ux6 A B)
 let J₃:=J^(2^(j-3))
 let e₃:=e^(2^(j-3))
 have gp:A.secondG B=J₃^(2^3):=by
  rw[gPow];unfold J₃;rw[←pow_mul,←pow_add,show j-3+3=j by omega]
 have dp:B.den=e₃^(2^3):=by
  rw[dPow];unfold e₃;rw[←pow_mul,←pow_add,show j-3+3=j by omega]
 let S₀:=kFT A B ∪ YKJ (xmE f/f) ∪ YKJ Λ ∪ YKJ l ∪ YKJ χ ∪ P.roots.toFinset ∪ YKJ (ext (planeMap B.den))
 have ac:=account data input j J e Jn en gPow dPow df₂ S₀ (by intro x hx;dsimp only[S₀];simp[hx])
 have fn:=Z5.nz df
 have dn:=log_sum f fn df S₀ (by intro x hx;dsimp only[S₀];simp[hx])
 have lc:YKJ l⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
 have nddeg:=ucP.udu
 have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
 have nz:=plane_ne input.bn
 have nn':=plane_ne nn
 have ql:((∑x∈S₀,ord x l:ℤ):ℚ)=yR2 A B r 9:=by
  rw[ucW l S₀ lc]
  unfold l
  rw[uec _ _ (div_ne_zero nz nn'),ufz nz nn',
     spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
  rfl
 have hp:=at_frame data input j 0 (by omega) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have yn:y≠0:=
  (Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr (uic (c:=C A.eta) B.coprime).ne_zero
 have ty:twist a y=0:=by
  have hh:y=k3t (C (jK A.eta)) (B.num.map jK) (B.den.map jK):=by
   simp only[y,k3t,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C]
  rw[hh];exact K2x _ _ _
 have ey (x:L):ord x (ext (A.terminalY B))=(y.rootMultiplicity x:ℤ):=
  ucj _ _
 by_cases dlog:xmE v₀=0
 case neg =>
  have hΛ:=log_sum v₀ (Z5.nz dlog) dlog S₀ (by dsimp only[S₀];intro x hx;simp[Λ,hx])
  change (∑ x∈S₀,ord x Λ)<=0 at hΛ
  have aq:=kFU A B r S₀ Finset.subset_union_right
  have ap:((∑ x∈S₀,ord x Λ+∑ x∈S₀,ord x l:ℤ):ℚ)<=yR2 A B r 9:=by
   rw[←ql]
   exact_mod_cast (show (∑ x∈S₀,ord x Λ)+(∑ x∈S₀,ord x l)<=(∑ x∈S₀,ord x l) by omega)
  have evD (x:L) (zero:ord x f=0):ord x (xmE f / f)%2=0:=by
   have nnf:xvp f≠0:=by intro z;apply df;rw[xmE,z,zero_pow (by decide)]
   rw[ord_div x df fn,zero,sub_zero,xmE,ord_pow x nnf];norm_num
  have ao:(0<=13*((yR2 A B r) 10/2)+12*x_C (yR2 A B r)-5*xKB (yR2 A B r)-4*(x_B (yR2 A B r)-(yR2 A B r) 14)-13*x_B (yR2 A B r)+39*((yR2 A B r) 4+(yR2 A B r) 5)+7*(yR2 A B r) 5-33*(yR2 A B r) 6+3*(yR2 A B r) 8-3*((uby.denominator (D.gj 2)).natDegree:ℚ)+13*0+7*(((yR2 A B r) 18-(yR2 A B r) 19)/2)+3*(yR2 A B r) 9):=by
   have pt75 (x:L) :
     let k:=ord x (ext A.terminalK)
     let y:=ord x (ext (A.terminalY B))
     let t:=2*ord x (ext (A.terminalD B))+y
     let g:=ord x (ext (planeMap (A.secondG B)))
     let w:=g-ord x (ext R)
     let i:=ucY D x
     let v:=udQ D x
     let d:=ord x (xmE f/f)
     0<=13*k+12*t-5*y-4*w-13*g+39*i+7*(uem D x)-33*v+3*(ord x (ext (planeMap (D.gj 2))))-3*((ord x (ext (planeMap (D.gj 2))))%2)+13*(1*d)+7*(ord x (ext (planeMap B.den)))+3*(ord x Λ+ord x l):=by
    obtain ⟨kind,atx⟩:=ujT D input.cap x
    obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
      input.Tn input.norm input.width input.cap input.primitive x atx
    obtain ⟨_,ai,av⟩:=atx.site_values
    let N:=data.pointNumbers x m
    have md:=uqy data input x (hp x)
    have ft:=hp x
    rw[ai,av] at ft md
    have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
     have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
     have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
     omega
    have yu:N.initialSource=0\/N.initialSource=1:=pr.first_source_simple
    have me:ord x l=N.middle:=u38 data input x m
    have sp:=K7p data input x atx pr
    dsimp only
    rw[ai,av]
    have fee:=kRS data input x e₃ dp hf pr dlog N.middle le_rfl
    exact kLV ft j4 md pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg (show 0<=N.initialSource by omega) pr.first_factor fee.1 fee.2 (evD x)
   apply ac.phnon75 dn aq ap
   have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt75 x)
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
   exact pay
  left;apply Bill.hPayNon73 ao
  change (∑ x∈S₀,ord x Λ)<=0 at hΛ
  have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let y:=ord x (ext (A.terminalY B))
    let t:=2*ord x (ext (A.terminalD B))+y
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let v:=udQ D x
    let d:=ord x (xmE f/f)
    0<=2022304*(i)-605536*(uem D x)-1788864*(v)+692976*(k)+626336*(t)-251536*(y)-246528*(w)-643743*(g)+692976*(d)+159088*(ord x Λ+ord x l):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have md:=uqy data input x (hp x)
   have ft:=hp x
   rw[ai,av] at ft md
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0\/N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=K7p data input x atx pr
   dsimp only
   rw[ai,av]
   have fee:=kRS data input x e₃ dp hf pr dlog N.middle le_rfl
   have res:=Kb8 ft j4 md pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
     (show 0<=N.initialSource by omega) (show N.initialSource<=1 by omega) pr.first_factor sp fee.1 fee.2
   exact res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr pay
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
  have hh:=Int.cast_le (R:=ℚ).mpr hΛ
  simp only[Int.cast_zero] at hh
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ic,pp,dd,ql,hh]
 by_cases bc:χ=0
 ·left;apply Bill.hPayNo73
  have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let y:=ord x (ext (A.terminalY B))
    let t:=2*ord x (ext (A.terminalD B))+y
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let v:=udQ D x
    let d:=ord x (xmE f/f)
    0<=800*(i)-1452*(v)+400*(k)+800*(t)-400*(y)-775*(g)+400*(d):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have md:=uqy data input x (hp x)
   have ft:=hp x
   rw[ai,av] at ft md
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0\/N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=K7p data input x atx pr
   dsimp only
   rw[ai,av]
   have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
    have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
    obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
    have ny₀:y≠0:=by intro e;apply vv;rw[hy,e];simp
    have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
     unfold v₀
     rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,kRN data x m]
    rw[hy,ord_pow x ny₀,Nat.cast_ofNat] at mo
    omega
   have fee:=(kRO data x J₃ e₃ gp dp df hf pr dlog).1 bc
   have res:=Kb6 ft j4 md pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
     (show 0<=N.initialSource by omega) (show N.initialSource<=1 by omega) pr.first_factor sp par fee
   exact res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr pay
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ic,pp,dd]
 by_cases zero:twist a P=0
 ·have tw (x:L):(ord x (ext (A.terminalY B))+ord x f)%4<=1:=by
   rw[ey];exact (tw_local yn fn x a).1 zero
  obtain jh|jh|jh:j=4\/j=5\/6<=j:=by omega
  ·subst j
   let G:=ext (planeMap (A.secondG B))
   let h:ℤ:=16
   have charges (x:L):
      0<=uf0 4 J x/\ord x G-h<=uf0 4 J x/\
      (ord x G<=0\/h<=ord x G)/\(ord x G<=h\/2*h<=ord x G):=by
    have t:=uk9 4 J Jn x
    dsimp only at t
    rw[←gPow,Nat.cast_pow,Nat.cast_ofNat] at t
    exact t.2.2.2
   have aux (x:L) :
     (ord x G<=2*h\/3*h<=ord x G)/\(ord x G<=3*h\/4*h<=ord x G)/\
     (ord x G<=h\/3*h<=ord x G\/ord x G<=uf0 4 J x):=by
    have t:=uk9 4 J Jn x
    dsimp only at t
    rw[←gPow,Nat.cast_pow,Nat.cast_ofNat] at t
    exact a9 (by positivity) t.2.1 t.2.2.1 (charges x).2.2.2
   have am:16∣h:=by decide
   have hb:16<=h:=by decide
   have pt (x:L):=K7q (hp x) (by decide) (uqy data input x (hp x)) (tw x)
     (height:=h) (by omega) am (charges x).2.2.1 (charges x).2.2.2 (aux x).1 (aux x).2.2 (charges x).1 (charges x).2.1 (by rfl)
   left;apply ac.uAQJ dn
   have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
   simpa only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] using pay
  ·subst j
   exact jJS data input J e Jn en gPow dPow df₂ f df hf dlog bc tw
  left;exact jJL data input j J e Jn en gPow dPow df₂ jh f df hf tw
 ·left;apply Bill.hPayYes73
  have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let y:=ord x (ext (A.terminalY B))
    let t:=2*ord x (ext (A.terminalD B))+y
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let v:=udQ D x
    let d:=ord x (xmE f/f)
    0<=29200*(i)-36542*(v)+16200*(k)+16200*(t)-7400*(y)-2800*(w)-15425*(g)+4400*(d)-2200*(ord x l)+11800*(twcost a P x):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have md:=uqy data input x (hp x)
   have ft:=hp x
   rw[ai,av] at ft md
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0\/N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=K7p data input x atx pr
   dsimp only
   rw[ai,av]
   have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
    have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
    obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
    have ny₀:y≠0:=by intro e;apply vv;rw[hy,e];simp
    have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
     unfold v₀
     rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,kRN data x m]
    rw[hy,ord_pow x ny₀,Nat.cast_ofNat] at mo
    omega
   have fee:=(kRO data x J₃ e₃ gp dp df hf pr dlog).2 bc
   have res:=Kap ft j4 md pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
     (show 0<=N.initialSource by omega) (show N.initialSource<=1 by omega) pr.first_factor sp par fee
      (show -((ord x (ext (A.terminalY B))+ord x f)%4)<=twcost a P x by rw[ey];exact ((tw_local yn fn x a).2 zero).2)
      (by rw[ey];intro hu;exact tw_near yn fn (add_one df) x a hu ty zero)
   rw[me]
   exact res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr pay
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
  have yg:(∑x∈S₀,twcost a P x)<=0:=tw_sum a P S₀ (by dsimp only[S₀];intro x hx;simp[hx])
  have hh:=Int.cast_le (R:=ℚ).mpr yg
  simp only[Int.cast_zero] at hh
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,pp,dd,ql,hh]
end
section
set_option maxHeartbeats 4500000 in
theorem third_all (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:xmE f≠0) (hf:rho data=f^(2^1)):Bill (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let m:=YRr (J.map jK) (e.map jK) (ratModel f).num (ratModel f).denom
 let S:=((((kFT A B ∪ (mpol ((k3t (C A.eta) B.num B.den).map jK) f⁻¹).roots.toFinset) ∪ YKJ (ext (planeMap B.den))) ∪ ((k3t (C A.eta) B.num B.den).map (algebraMap K L)).roots.toFinset) ∪ YKJ (xmE f/f)) ∪
  (YKJ m ∪ YKJ f)
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S
  (by intro x hx;dsimp only[S];simp[hx])
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ)<=2 by decide)
  (log_sum f fn df S (Finset.subset_union_right.trans Finset.subset_union_left))
 have hp:=at_frame data input 3 1 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));uf0 3 J x=g-g%16:=charge_at 3 (by decide) J Jn gPow x
 have gm (x:L):ord x (ext (planeMap (A.secondG B)))=8*((J.map jK).rootMultiplicity x:ℤ):=by
  rw[gPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne Jn)),ucj];rfl
 have em (x:L):ord x (ext (planeMap B.den))=8*((e.map jK).rootMultiplicity x:ℤ):=by
  rw[dPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne en)),ucj];rfl
 have aux (x:L):=hpass x (J.map jK) (e.map jK)
   ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
   ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en) f fn df _ _ (gm x) (em x)
 have dz:=kFU A B r S (((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left)
 by_cases mz:m=0
 ·have rise (x:L) (gh:ord x (ext (planeMap (A.secondG B)))=8) (eh:ord x (ext (planeMap B.den))=0)
      (div:ord x f%4=0):2<=ord x (xmE f/f):=by
   obtain ⟨pn,qn,cop,ofr,lr,_⟩:=utr f fn
   obtain ⟨wn,wo⟩:=lr df
   have gj:(J.map jK).rootMultiplicity x=1:=by have:=gm x;clear * - this gh;omega
   have ge:(e.map jK).rootMultiplicity x=0:=by have:=em x;clear * - this eh;omega
   rw[wo,ofr]
   rw[ofr] at div
   exact ufC.kXI x
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en)
    pn qn cop wn mz gj ge (Int.dvd_iff_emod_eq_zero.mpr div)
  rcases jJH input J e Jn en gPow dPow df₂ S with high|fee
  ·have nn (x:L):0<=u4H D x:=by unfold u4H;split <;> decide
   have evD (x:L) (zero:ord x f=0):ord x (xmE f / f)%2=0:=by
    have nn:xvp f≠0:=by
     intro z
     apply df
     rw[xmE,z,zero_pow (by decide)]
    rw[ord_div x df fn,zero,sub_zero,xmE,ord_pow x nn]
    norm_num
    <;>omega
   have pt (x:L):=Kcd (kZS data input x) (jJf (hp x) (u26 data input x)) (uqy data input x (hp x)) (hp x) ((aux x).2 mz) (evD x) (rise x) (nn x) (jJ9 data input x)
   have kap:=ac.ik
   have rr:yR2 A B r 10+6<=2*yR2 A B r 1\/2*yR2 A B r 1<=yR2 A B r 10+4:=by
    rw[←kap]
    change _<=2*(((D.W_F:ℤ)-5242874:ℤ):ℚ)\/2*(((D.W_F:ℤ)-5242874:ℤ):ℚ)<=_
    exact_mod_cast (show 2*(∑x∈S,ord x (ext A.terminalK))+6<=2*((D.W_F:ℤ)-5242874)\/2*((D.W_F:ℤ)-5242874)<=2*(∑x∈S,ord x (ext A.terminalK))+4 by omega)
   apply ac.uAQF dn ⟨high.1,high.2,rr⟩ (by change 0<=((urW D).card:ℚ);positivity) (jJa (A:=A) (B:=B) (r:=r) S)
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
   exact pay
  ·have pt (x:L):=Kfw (kZS data input x) (jJf (hp x) (u26 data input x)) (uqy data input x (hp x)) (hp x) ((aux x).2 mz)
   have flat (x:L) (gh:ord x (ext (planeMap (A.secondG B)))=8) (eh:ord x (ext (planeMap B.den))=0)
     (zero:ord x f=0):2<=ord x (xmE f/f)/\(4<=ord x (f+1)->6<=ord x (xmE f/f)):=by
    refine ⟨rise x gh eh (by rw[zero];decide),?_⟩
    intro nn
    have a0:=((aux x).2 mz zero (by omega) eh gh).2 nn
    clear * - a0;omega
   have jy:=(a7 input J e Jn en gPow dPow S).1
   have alt:((0<=12*((yR2 A B r) 10/2)+4*x_C (yR2 A B r)-16*xKB (yR2 A B r)-4*(x_B (yR2 A B r)-(yR2 A B r) 14)-6*x_B (yR2 A B r)+41*((yR2 A B r) 4+(yR2 A B r) 5)-20*(yR2 A B r) 5-19*(yR2 A B r) 6+4*0+3*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+2*(((yR2 A B r) 18-(yR2 A B r) 19)/2)+19*xKB (yR2 A B r)/\0<=12*((yR2 A B r) 10/2)+4*x_C (yR2 A B r)-16*xKB (yR2 A B r)-4*(x_B (yR2 A B r)-(yR2 A B r) 14)-6*x_B (yR2 A B r)+41*((yR2 A B r) 4+(yR2 A B r) 5)-20*(yR2 A B r) 5-19*(yR2 A B r) 6+4*0+3*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+2*(((yR2 A B r) 18-(yR2 A B r) 19)/2)+19*((2097152+33*xKB (yR2 A B r)+12*(((yR2 A B r) 18-(yR2 A B r) 19)/2))/96))):=by
    apply ac.pz3 dn dz jy fee
    have pt (x:L):=kLX (hp x) (uqy data input x (hp x)) (flat x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   apply ac.uAQG alt dn fee
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
   exact pay
 have cp:=YRy A B 3 J e Jn gPow dPow f fn mz S
  (Finset.subset_union_left.trans Finset.subset_union_right)
  (Finset.subset_union_right.trans Finset.subset_union_right)
 have ym:(32:ℚ)*((∑x∈S,ord x m-∑x∈S,|ord x f|:ℤ):ℚ)<=
    4*(yR2 A B r 18-yR2 A B r 19)+xKB (yR2 A B r):=by
  have h:=Int.cast_le (R:=ℚ).mpr cp
  rw[Finset.sum_sub_distrib] at h
  push_cast at h ⊢
  rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at h
  unfold m
  linarith only[h]
 have extra (x:L) (gz:ord x (ext (planeMap (A.secondG B)))=0) (hu:ord x f%4=3) :
     -1<=ord x m-|ord x f|:=by
  obtain ⟨pn,qn,cop,ofr,_⟩:=utr f fn
  have gj:(J.map jK).rootMultiplicity x=0:=by have:=gm x;clear * - this gz;omega
  rw[ofr] at hu ⊢
  exact ufC.kXH x
   ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn) pn qn cop mz gj hu
 by_cases high:59920<=xKB (yR2 A B r)
 ·have dFee:=(a7 input J e Jn en gPow dPow S).1
  have alt_hi:((0<=7*((yR2 A B r) 10/2)+4*x_C (yR2 A B r)-7*xKB (yR2 A B r)-2*(x_B (yR2 A B r)-(yR2 A B r) 14)-4*x_B (yR2 A B r)+17*((yR2 A B r) 4+(yR2 A B r) 5)-2*(yR2 A B r) 5-14*(yR2 A B r) 6+2*(yR2 A B r) 8-2*((uby.denominator (D.gj 2)).natDegree:ℚ)+2*0+2*(((yR2 A B r) 18-(yR2 A B r) 19)/2)+4*0)\/(0<=16*((yR2 A B r) 10/2)+14*x_C (yR2 A B r)-18*xKB (yR2 A B r)-5*(x_B (yR2 A B r)-(yR2 A B r) 14)-12*x_B (yR2 A B r)+45*((yR2 A B r) 4+(yR2 A B r) 5)-21*(yR2 A B r) 5-36*(yR2 A B r) 6+6*0+16*((8*(((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r))/32)+2*xKB (yR2 A B r))):=by
   rcases kFV A B f df S ((((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left) with tw4|⟨tt,tcap,hua⟩
   ·right
    apply ac.pu3hib75 dn ym dFee
    have pt (x:L):=kLO (hp x) (uqy data input x (hp x)) (K7C data input x) ((aux x).1 mz) (extra x) (tw4 x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   ·left
    apply ac.pu3hia75 dn dz tcap
    have pt (x:L):=kLN (hp x) (uqy data input x (hp x)) (hua x).1 (hua x).2.1 (hua x).2.2
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
  have pt (x:L):=Kfv (K7C data input x) (uqy data input x (hp x)) (hp x) ((aux x).1 mz) (extra x)
  apply ac.u3hi63 alt_hi dn ym high
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have fee:=(jJA input J e Jn en gPow dPow S).resolve_left high
  obtain ⟨dFee,cFee⟩:=a7 input J e Jn en gPow dPow S
  have pt (x:L):=Kcc (K7C data input x) (uqy data input x (hp x)) (hp x) ((aux x).1 mz) (extra x)
  have alt:((0<=100*((yR2 A B r) 10/2)+75*x_C (yR2 A B r)-52*xKB (yR2 A B r)-50*(x_B (yR2 A B r)-(yR2 A B r) 14)-58*x_B (yR2 A B r)+292*((yR2 A B r) 4+(yR2 A B r) 5)-71*(yR2 A B r) 5-208*(yR2 A B r) 6+31*0+16*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+56*((8*(((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r))/32)+61*xKB (yR2 A B r)+12*0/\0<=100*((yR2 A B r) 10/2)+75*x_C (yR2 A B r)-52*xKB (yR2 A B r)-50*(x_B (yR2 A B r)-(yR2 A B r) 14)-58*x_B (yR2 A B r)+292*((yR2 A B r) 4+(yR2 A B r) 5)-71*(yR2 A B r) 5-208*(yR2 A B r) 6+31*0+16*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+56*((8*(((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r))/32)+61*((2097152+33*xKB (yR2 A B r)+8*(((yR2 A B r) 18-(yR2 A B r) 19)/2))/96)+12*0)\/(0<=15*((yR2 A B r) 10/2)+21*x_C (yR2 A B r)-6*xKB (yR2 A B r)-7*(x_B (yR2 A B r)-(yR2 A B r) 14)-15*x_B (yR2 A B r)+50*((yR2 A B r) 4+(yR2 A B r) 5)-22*(yR2 A B r) 5-44*(yR2 A B r) 6+(yR2 A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+6*0+2*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+24*((8*(((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r))/32)/\0<=15*((yR2 A B r) 10/2)+21*x_C (yR2 A B r)-6*xKB (yR2 A B r)-7*(x_B (yR2 A B r)-(yR2 A B r) 14)-15*x_B (yR2 A B r)+50*((yR2 A B r) 4+(yR2 A B r) 5)-22*(yR2 A B r) 5-44*(yR2 A B r) 6+(yR2 A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+6*0+2*((((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r)/4)+24*((8*(((yR2 A B r) 18-(yR2 A B r) 19)/2)+xKB (yR2 A B r))/32))):=by
   rcases kFV A B f df S ((((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left) with tw4|⟨tt,tcap,hua⟩
   ·right
    apply ac.pu3lob75 dn dz ym
    have pt (x:L):=kLQ (hp x) (uqy data input x (hp x)) (K7C data input x) ((aux x).1 mz) (extra x) (tw4 x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   ·left
    apply ac.pu3loa75 dn ym dFee fee tcap
    have pt (x:L):=kLP (hp x) (uqy data input x (hp x)) ((aux x).1 mz) (extra x) (hua x).1 (hua x).2.1 (hua x).2.2
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
  apply ac.u3lo63 alt dn ym fee dFee cFee
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
theorem alternatives (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0) :
  (Bill (yR2 A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)\/uoJ A B r)\/
    (4<=j/\∃ f:EL,rho data=f^(2^(j-2))):=by
 by_cases low:j<=1
 ·left;exact .inl (small_all data input j J e Jn en gPow dPow df₂ (.inl low))
 by_cases mid:j=2
 ·subst j
  left;left
  by_cases z:xmE (rho data)=0
  ·exact small_all data input 2 J e Jn en gPow dPow df₂
    (.inr ⟨rfl,(uh9 _).mp z⟩)
  exact kFX data input J e Jn en gPow dPow df₂ _ z (by simp)
 have j3:3<=j:=by omega
 rcases YL0 data j j3 with h|h|⟨l,hl,f,fd,hf⟩
 ·obtain ⟨rfl,f,hf⟩:=h
  left;left
  by_cases der:xmE f=0
  ·obtain ⟨g,hg⟩:=(uh9 _).mp der
   exact jJh data input J e Jn en gPow dPow df₂ g (by rw[hf,hg,←pow_mul])
  exact jJg data input J e Jn en gPow dPow df₂ f der hf
 ·exact .inr h
 left
 by_cases l0:l=0
 ·subst l
  by_cases h:j=3
  ·subst j;left;exact kFY data input J e Jn en gPow dPow df₂ f fd hf
  exact high_all data input j J e Jn en gPow dPow df₂ (by omega) f fd hf
 rcases hl with ok|⟨rfl,rfl⟩
 ·exact sum_ll data input j J e Jn en gPow dPow df₂ l (by omega) ok f fd hf
 left;exact third_all data input J e Jn en gPow dPow df₂ f fd hf
