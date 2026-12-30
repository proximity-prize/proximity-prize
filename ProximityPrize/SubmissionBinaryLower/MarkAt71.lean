import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionWitness6430
set_option Elab.async false
set_option linter.all false
section ProofsMarkAt71
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
noncomputable section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
open ucn in
private theorem odd71 (D:ubN) (x:K):
  (D.f0.map (evalRingHom x)).coeff 3=(D.gj 1).derivative.eval x ∧
  (D.f0.map (evalRingHom x)).coeff 5=(D.gj 2).derivative.eval x:=by
 have a3:D.f0.coeff 3=(D.gj 1).derivative:=(D.uqE 1).trans (ucP.ulj D 1).symm
 have a5:D.f0.coeff 5=(D.gj 2).derivative:=(D.uqE 2).trans (ucP.ulj D 2).symm
 rw[coeff_map,coeff_map,a3,a5]
 exact ⟨rfl,rfl⟩
private theorem uB7Z (v:K[X]) (x:K) (n:v≠0) (h:2≤ v.rootMultiplicity x):
  v.eval x=0∧v.derivative.eval x=0:=by
 refine ⟨(rootMultiplicity_pos n).mp (by omega),?_⟩
 by_cases z:v.derivative=0
 ·rw[z,eval_zero]
 have r:=rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero v x z
 exact (rootMultiplicity_pos z).mp (by omega)
noncomputable def uABC (D:ubN):Finset L:=
 (u2S D).map
  ⟨fun i => (algebraMap K L) (BinaryIRSProfile.domain i),fun _ _ h =>
   BinaryIRSProfile.domain.injective ((algebraMap K L).injective h)⟩
noncomputable def mark71 (D:ubN) (x:L):ℤ:=
 if x∈uABC D then 1 else 0
theorem uCWr (S:Finset L):
  ((∑ x∈S,mark71 D x:ℤ):ℚ)≤terminalCoordinates A B r 22:=by
 unfold mark71
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈uABC D)⊆uABC D:=
  fun _ h => (Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 have eq:(uABC D).card=(u2S D).card:=by
  rw[uABC,Finset.card_map]
 rw[eq] at le
 change _ ≤ ((u2S D).card:ℚ)
 exact_mod_cast le

private theorem mid71 {n:TerminalPointNumbers} (p:TerminalPointRows .one n)
 (hk:n.determinantRoot=6)
 (hr:2*n.terminalDenominator+n.finalSource=7)
 (hw:n.secondNumerator-n.firstDirection=13)
 (hg:n.secondNumerator=8) (ha:n.leading=4):n.middle<0:=by
 have sr:n.firstCoefficient+2*n.crossPolynomial=7:=by
  have h:=p.second_factor
  have z:=p.D_eq
  omega
 have shift:=p.shift_cap
 have loss:=p.loss
 have phi:=p.phi_eq
 have low:=p.determinant_lower
 have det:=p.det_eq
 have pol:=p.polar_exact
 have fee:=p.middle_plane
 rw[p.umD] at fee
 unfold TerminalPointNumbers.middlePayment at fee
 unfold TerminalPointNumbers.halfPole at low pol fee
 simp only [TerminalSiteKind.lowAllowance] at shift low pol fee
 have j:n.wronskianOrder=7 ∧ n.effectivePole=12 ∨
      7≤n.wronskianOrder ∧ 12≤n.effectivePole ∧ n.effectivePole=n.wronskianOrder+5:=by
  have:=p.effective_pole_nonneg
  omega
 by_contra! mid
 have f:=p.first_factor
 have fo:=p.first_source_simple
 have w:=p.wronskian
 have cr:=p.cross_low
 have d1:=p.first_denominator_nonneg
 have d2:=p.second_denominator_nonneg
 have b:=p.second_factor
 have e:=p.second_source_simple
 omega
theorem uAGU (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hb:uem D x=1) (hk:ord x (ext A.terminalK)=6)
  (hr:2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))=7)
  (hw:ord x (ext (planeMap (A.secondG B)))-ord x (ext R)=13)
  (hg:ord x (ext (planeMap (A.secondG B)))=8)
  (ha:ord x (ext (planeMap (D.gj 2)))=4):1≤mark71 D x:=by
 have z:x∈ui8 D:=by by_contra hn; simp [uem,hn] at hb
 obtain ⟨i,hi,ix⟩:=Finset.mem_map.mp z
 have one:= (Finset.mem_filter.mp hi).2
 have atNode:x=(algebraMap K L) (BinaryIRSProfile.domain i):=ix.symm
 have site:TerminalSiteAt D x .one:=.one i atNode one
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x site
 have small:=mid71 pr hk hr hw hg ha
 have me:=site.site_values.1
 change ord x (ext (planeMap Ndom))=1 at me
 change ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))<0 at small
 rw[me,atNode,ucj,←eq_rootMultiplicity_map (algebraMap K L).injective] at small
 have nr:(D.gj 1).eval (BinaryIRSProfile.domain i)≠0:=by
  intro h
  have:0<(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i):=(rootMultiplicity_pos input.bn).mpr h
  omega
 rw[atNode,ucj,←eq_rootMultiplicity_map (algebraMap K L).injective] at ha
 have lead:2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):=by omega
 have zd:=uB7Z _ _ D.ucc lead
 have h4:(D.f1.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0:=by
  rw [coeff_map,show D.f1.coeff 4=D.gj 2 from D.ukh 2]
  exact zd.1
 have hn:D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0:=by
  intro h
  have h2:=congrArg (fun a:K[X] => a.coeff 2) h
  rw [coeff_map,show D.f1.coeff 2=D.gj 1 from D.ukh 1,coeff_zero] at h2
  exact nr h2
 have hd:(D.f1.map (evalRingHom (BinaryIRSProfile.domain i))).natDegree<4:=by
  have hu:=(natDegree_map_le (f:=evalRingHom (BinaryIRSProfile.domain i)) (p:=D.f1)).trans D.uhq.le
  apply lt_of_le_of_ne hu
  intro eq
  exact leadingCoeff_ne_zero.mpr hn (by rw [leadingCoeff,eq];exact h4)
 have cond:i∈u2S D:=Finset.mem_filter.mpr
  ⟨Finset.mem_univ _,one,hn,hd,(odd71 D _).2.trans zd.2⟩
 have mem:x∈uABC D:=Finset.mem_map.mpr ⟨i,cond,atNode.symm⟩
 simp only[mark71,if_pos mem,le_refl]
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsMarkAt71

section ProofsOuterAt72
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
noncomputable section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 420000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
local notation "jK" => (algebraMap K L)
local notation (priority:=high) "X" => Polynomial.X
private theorem uDMF (x:L) (a:L[X]) (an:a≠0) (m:a.rootMultiplicity x=1):
 a.eval x=0 ∧ a.derivative.eval x≠0:=by
 have h:a.eval x=0:=(rootMultiplicity_pos an).mp (by omega)
 refine ⟨h,?_⟩
 obtain ⟨u,hu⟩:=(dvd_iff_isRoot.mpr h : X-C x∣a)
 rw[hu,derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
   eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero]
 intro hz
 obtain ⟨v,hv⟩:=(dvd_iff_isRoot.mpr hz : X-C x∣u)
 have tw:2≤a.rootMultiplicity x:=(le_rootMultiplicity_iff an).mpr
  ⟨v,by rw[hu,hv,sq,mul_assoc]⟩
 omega

private theorem uAvO (x:L) (a b p:K[X]) (ha:(a.map jK).eval x=0)
 (hd:(a.map jK).derivative.eval x≠0)
 (eq:p^2=(a*b).derivative) (hp:(p.map jK).eval x=0):
 (b.map jK).eval x=0:=by
 have h:=congrArg (fun g:K[X] => (g.map jK).eval x) eq
 rw[Polynomial.map_pow,←derivative_map,Polynomial.map_mul,derivative_mul,eval_pow,hp,zero_pow (by decide),
    eval_add,eval_mul,eval_mul,ha,zero_mul,add_zero] at h
 exact (mul_eq_zero.mp h.symm).resolve_left hd

private theorem uCXD {n:TerminalPointNumbers} (p:TerminalPointRows .exterior n)
 (hr:2*n.terminalDenominator+n.finalSource=6)
 (hg:n.secondNumerator=8):n.wronskianOrder=6:=by
 have cn:=p.coprime_second
 have c:0≤n.firstCoefficient:=by simpa [TerminalSiteKind.lowAllowance] using p.uiX
 have d:=p.D_eq
 have e:=p.second_factor
 have f:=p.wronskian
 have s:=p.first_denominator_nonneg
 have a:=p.cross_low
 have b:=p.cross_upper_first
 omega

theorem uCdQ (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hk:ord x (ext A.terminalK)=7)
  (hr:2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))=6)
  (he:ord x (ext (A.terminalY B))=0)
  (hg:ord x (ext (planeMap (A.secondG B)))=8)
  (ha:ord x (ext (planeMap (D.gj 2)))=1):
  (¬ ∃ i:BinaryIRSProfile.Index,x=jK (BinaryIRSProfile.domain i)) ∧
  ((D.gj 2).map jK).eval x=0 ∧ ((D.gj 2).map jK).derivative.eval x≠0 ∧
  ((D.gj 1).map jK).eval x=0 ∧ ((D.gj 0).map jK).eval x=0:=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 have non:kind.isNode≠1:=by
  intro eq
  have hh:=pr.originY1 eq
  change ord x (ext (A.terminalY B))=(if 0<ord x (ext (planeMap (A.secondG B))) then 1 else 0) at hh
  clear * - hh he hg;omega
 cases atSite <;> try exact False.elim (non rfl)
 rename_i away
 have hq:ord x (ext (planeMap q))=6:=uCXD pr hr hg
 have qzero:(q.map jK).eval x=0:=by
  rw[ucj] at hq
  exact (rootMultiplicity_pos (map_ne_zero input.qn)).mp (by omega)
 have pzero:(p.map jK).eval x=0:=by
  have hdet:ord x (ext (udG p q r))=2*ord x (ext A.terminalK):=pr.det_eq
  have mn:ext (planeMap Ndom)≠0:=by
   apply (_root_.map_ne_zero _).mpr
   have nn:Ndom≠0:=fun h=> by have t:=ucP.udu;rw[h,natDegree_zero] at t;omega
   exact fun e=>nn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))
  have kn:ext A.terminalK≠0:=(_root_.map_ne_zero _).mpr data.root_ne
  have dn:ext (udG p q r)≠0:=by rw[data.det,map_pow];exact pow_ne_zero _ kn
  let u:=p^2+q*r
  have eq:ext (planeMap u)=ext (udG p q r)*(ext (planeMap Ndom))^2:=by
   unfold u udG
   rw[map_div₀,map_pow,div_mul_cancel₀ _ (pow_ne_zero _ mn)]
   simp only [map_add,map_pow,map_mul]
  have pos:0<ord x (ext (planeMap u)):=by
   rw[eq,ord_mul x dn (pow_ne_zero _ mn),ord_pow x mn,hdet,hk,usX x away]
   norm_num
  rw[ucj] at pos
  have up:0<(u.map jK).rootMultiplicity x:=by omega
  have un:u.map jK≠0:=fun z=>by rw[z,rootMultiplicity_zero] at up;omega
  have ev:(u.map jK).eval x=0:=(rootMultiplicity_pos un).mp up
  unfold u at ev
  rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,eval_add,eval_mul,eval_pow,qzero,zero_mul,add_zero] at ev
  exact sq_eq_zero_iff.mp ev
 rw[ucj] at ha
 obtain ⟨az,ad⟩:=uDMF x ((D.gj 2).map jK) (map_ne_zero D.ucc) (by exact_mod_cast ha)
 exact ⟨away,az,ad,uAvO x (D.gj 2) (D.gj 1) q az ad input.q2 qzero,uAvO x (D.gj 2) (D.gj 0) p az ad input.p2 pzero⟩
noncomputable def out72 (D:ubN) (x:L):ℤ:=
 if x∈uiU.spots D then 1 else 0
theorem uCdN (S:Finset L):
  ((∑ x∈S,out72 D x:ℤ):ℚ)≤terminalCoordinates A B r 25:=by
 unfold out72
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈uiU.spots D)⊆uiU.spots D:=fun _ h => (Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 change _≤((uiU.spots D).card:ℚ)
 exact_mod_cast le

theorem uAGz (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hk:ord x (ext A.terminalK)=7)
  (hr:2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))=6)
  (he:ord x (ext (A.terminalY B))=0)
  (hg:ord x (ext (planeMap (A.secondG B)))=8)
  (ha:ord x (ext (planeMap (D.gj 2)))=1):1≤out72 D x:=by
 obtain ⟨away,az,ad,bz,cz⟩:=uCdQ data input x hk hr he hg ha
 have e:x∈uiU.spots D:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
    ((mem_roots (map_ne_zero D.ucc)).mpr az),away,ad,bz,cz⟩
 unfold out72;rw[if_pos e]

private theorem outPos9 {n:TerminalPointNumbers} (p:TerminalPointRows .exterior n)
 (hr:2*n.terminalDenominator+n.finalSource<16 ∧ 0<2*n.terminalDenominator+n.finalSource)
 (hg:n.secondNumerator=8):0<n.wronskianOrder:=by
 have cn:=p.coprime_second
 have c:0≤n.firstCoefficient:=by simpa [TerminalSiteKind.lowAllowance] using p.uiX
 have d:=p.D_eq
 have e:=p.second_factor
 have f:=p.wronskian
 have s:=p.first_denominator_nonneg
 have a:=p.cross_low
 have b:=p.cross_upper_first
 omega

theorem outSite9 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hk:0<ord x (ext A.terminalK))
  (hr:2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))<16 ∧ 0<2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
  (he:ord x (ext (A.terminalY B))=0)
  (hg:ord x (ext (planeMap (A.secondG B)))=8)
  (ha:ord x (ext (planeMap (D.gj 2)))=1):
  (¬ ∃ i:BinaryIRSProfile.Index,x=jK (BinaryIRSProfile.domain i)) ∧
  ((D.gj 2).map jK).eval x=0 ∧ ((D.gj 2).map jK).derivative.eval x≠0 ∧
  ((D.gj 1).map jK).eval x=0 ∧ ((D.gj 0).map jK).eval x=0:=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 have non:kind.isNode≠1:=by
  intro eq
  have hh:=pr.originY1 eq
  change ord x (ext (A.terminalY B))=(if 0<ord x (ext (planeMap (A.secondG B))) then 1 else 0) at hh
  clear * - hh he hg;omega
 cases atSite <;> try exact False.elim (non rfl)
 rename_i away
 have hq:0<ord x (ext (planeMap q)):=outPos9 pr hr hg
 have qzero:(q.map jK).eval x=0:=by
  rw[ucj] at hq
  exact (rootMultiplicity_pos (map_ne_zero input.qn)).mp (by omega)
 have pzero:(p.map jK).eval x=0:=by
  have hdet:ord x (ext (udG p q r))=2*ord x (ext A.terminalK):=pr.det_eq
  have mn:ext (planeMap Ndom)≠0:=by
   apply (_root_.map_ne_zero _).mpr
   have nn:Ndom≠0:=fun h=> by have t:=ucP.udu;rw[h,natDegree_zero] at t;omega
   exact fun e=>nn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))
  have kn:ext A.terminalK≠0:=(_root_.map_ne_zero _).mpr data.root_ne
  have dn:ext (udG p q r)≠0:=by rw[data.det,map_pow];exact pow_ne_zero _ kn
  let u:=p^2+q*r
  have eq:ext (planeMap u)=ext (udG p q r)*(ext (planeMap Ndom))^2:=by
   unfold u udG
   rw[map_div₀,map_pow,div_mul_cancel₀ _ (pow_ne_zero _ mn)]
   simp only [map_add,map_pow,map_mul]
  have pos:0<ord x (ext (planeMap u)):=by
   rw[eq,ord_mul x dn (pow_ne_zero _ mn),ord_pow x mn,hdet,usX x away]
   norm_num
   <;> omega
  rw[ucj] at pos
  have up:0<(u.map jK).rootMultiplicity x:=by omega
  have un:u.map jK≠0:=fun z=>by rw[z,rootMultiplicity_zero] at up;omega
  have ev:(u.map jK).eval x=0:=(rootMultiplicity_pos un).mp up
  unfold u at ev
  rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,eval_add,eval_mul,eval_pow,qzero,zero_mul,add_zero] at ev
  exact sq_eq_zero_iff.mp ev
 rw[ucj] at ha
 obtain ⟨az,ad⟩:=uDMF x ((D.gj 2).map jK) (map_ne_zero D.ucc) (by exact_mod_cast ha)
 exact ⟨away,az,ad,uAvO x (D.gj 2) (D.gj 1) q az ad input.q2 qzero,uAvO x (D.gj 2) (D.gj 0) p az ad input.p2 pzero⟩
theorem outerR9 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hk:0<ord x (ext A.terminalK))
  (hr:2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))<16 ∧ 0<2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B)))
  (he:ord x (ext (A.terminalY B))=0)
  (hg:ord x (ext (planeMap (A.secondG B)))=8)
  (ha:ord x (ext (planeMap (D.gj 2)))=1):1≤out72 D x:=by
 obtain ⟨away,az,ad,bz,cz⟩:=outSite9 data input x hk hr he hg ha
 have e:x∈uiU.spots D:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
    ((mem_roots (map_ne_zero D.ucc)).mpr az),away,ad,bz,cz⟩
 unfold out72;rw[if_pos e]
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsOuterAt72
