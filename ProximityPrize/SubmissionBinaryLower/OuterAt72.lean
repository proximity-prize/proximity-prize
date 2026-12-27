import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
import ProximityPrize.SubmissionBinaryLower.GroupOfNativeCompanionWitness6430
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
noncomputable section
open B6430Wall1R B6430Wall1Hasse2 BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 420000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
local notation "jK" => (algebraMap K L)
local notation (priority:=high) "X" => Polynomial.X
private theorem simple72 (x:L) (a:L[X]) (an:a≠0) (m:a.rootMultiplicity x=1):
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

private theorem forced72 (x:L) (a b p:K[X]) (ha:(a.map jK).eval x=0)
 (hd:(a.map jK).derivative.eval x≠0)
 (eq:p^2=(a*b).derivative) (hp:(p.map jK).eval x=0):
 (b.map jK).eval x=0:=by
 have h:=congrArg (fun g:K[X] => (g.map jK).eval x) eq
 rw[Polynomial.map_pow,←derivative_map,Polynomial.map_mul,derivative_mul,eval_pow,hp,zero_pow (by decide),
    eval_add,eval_mul,eval_mul,ha,zero_mul,add_zero] at h
 exact (mul_eq_zero.mp h.symm).resolve_left hd

private theorem matrix72 {n:TerminalPointNumbers} (p:TerminalPointRows .exterior n)
 (hr:2*n.terminalDenominator+n.finalSource=6)
 (hg:n.secondNumerator=8):n.wronskianOrder=6:=by
 have cn:=p.coprime_second
 have c:0≤n.firstCoefficient:=by simpa [TerminalSiteKind.lowAllowance] using p.source_lower
 have d:=p.D_eq
 have e:=p.second_factor
 have f:=p.wronskian
 have s:=p.first_denominator_nonneg
 have a:=p.cross_low
 have b:=p.cross_upper_first
 omega

theorem outer_at72 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hk:ord x (ext A.terminalK)=7)
  (hr:2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))=6)
  (he:ord x (ext (A.terminalY B))=0)
  (hg:ord x (ext (planeMap (A.secondG B)))=8)
  (ha:ord x (ext (planeMap (D.gj 2)))=1):
  (¬ ∃ i:BinaryIRSProfile.Index,x=jK (BinaryIRSProfile.domain i)) ∧
  ((D.gj 2).map jK).eval x=0 ∧ ((D.gj 2).map jK).derivative.eval x≠0 ∧
  ((D.gj 1).map jK).eval x=0 ∧ ((D.gj 0).map jK).eval x=0:=by
 obtain ⟨kind,atSite⟩:=exists_terminalSiteAt D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 have non:kind.isNode≠1:=by
  intro eq
  have hh:=pr.originY1 eq
  change ord x (ext (A.terminalY B))=(if 0<ord x (ext (planeMap (A.secondG B))) then 1 else 0) at hh
  clear * - hh he hg;omega
 cases atSite <;> try exact False.elim (non rfl)
 rename_i away
 have hq:ord x (ext (planeMap q))=6:=matrix72 pr hr hg
 have qzero:(q.map jK).eval x=0:=by
  rw[extended_polynomial_order] at hq
  exact (rootMultiplicity_pos (map_ne_zero input.qn)).mp (by omega)
 have pzero:(p.map jK).eval x=0:=by
  have hdet:ord x (ext (nativeDeterminantValue p q r))=2*ord x (ext A.terminalK):=pr.det_eq
  have mn:ext (planeMap Ndom)≠0:=by
   apply (_root_.map_ne_zero _).mpr
   have nn:Ndom≠0:=fun h=> by have t:=B6407ExteriorNative.locator_degree;rw[h,natDegree_zero] at t;omega
   exact fun e=>nn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using e))
  have kn:ext A.terminalK≠0:=(_root_.map_ne_zero _).mpr data.root_ne
  have dn:ext (nativeDeterminantValue p q r)≠0:=by rw[data.det,map_pow];exact pow_ne_zero _ kn
  let u:=p^2+q*r
  have eq:ext (planeMap u)=ext (nativeDeterminantValue p q r)*(ext (planeMap Ndom))^2:=by
   unfold u nativeDeterminantValue
   rw[map_div₀,map_pow,div_mul_cancel₀ _ (pow_ne_zero _ mn)]
   simp only [map_add,map_pow,map_mul]
  have pos:0<ord x (ext (planeMap u)):=by
   rw[eq,ord_mul x dn (pow_ne_zero _ mn),ord_pow x mn,hdet,hk,square_polar_order_locator_exterior x away]
   norm_num
  rw[extended_polynomial_order] at pos
  have up:0<(u.map jK).rootMultiplicity x:=by omega
  have un:u.map jK≠0:=fun z=>by rw[z,rootMultiplicity_zero] at up;omega
  have ev:(u.map jK).eval x=0:=(rootMultiplicity_pos un).mp up
  unfold u at ev
  rw[Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,eval_add,eval_mul,eval_pow,qzero,zero_mul,add_zero] at ev
  exact sq_eq_zero_iff.mp ev
 rw[extended_polynomial_order] at ha
 obtain ⟨az,ad⟩:=simple72 x ((D.gj 2).map jK) (map_ne_zero D.g2_ne_zero) (by exact_mod_cast ha)
 exact ⟨away,az,ad,forced72 x (D.gj 2) (D.gj 1) q az ad input.q2 qzero,forced72 x (D.gj 2) (D.gj 0) p az ad input.p2 pzero⟩
noncomputable def out72 (D:KerD45Data) (x:L):ℤ:=
 if x∈Outer72.spots D then 1 else 0
theorem outSum72 (S:Finset L):
  ((∑ x∈S,out72 D x:ℤ):ℚ)≤terminalCoordinates A B r 25:=by
 unfold out72
 rw[← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
 have sub:S.filter (·∈Outer72.spots D)⊆Outer72.spots D:=fun _ h => (Finset.mem_filter.mp h).2
 have le:=Finset.card_le_card sub
 change _≤((Outer72.spots D).card:ℚ)
 exact_mod_cast le

theorem out_at72 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
  (hk:ord x (ext A.terminalK)=7)
  (hr:2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))=6)
  (he:ord x (ext (A.terminalY B))=0)
  (hg:ord x (ext (planeMap (A.secondG B)))=8)
  (ha:ord x (ext (planeMap (D.gj 2)))=1):1≤out72 D x:=by
 obtain ⟨away,az,ad,bz,cz⟩:=outer_at72 data input x hk hr he hg ha
 have e:x∈Outer72.spots D:=Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
    ((mem_roots (map_ne_zero D.g2_ne_zero)).mpr az),away,ad,bz,cz⟩
 unfold out72;rw[if_pos e]
end
end ProximityPrize.SubmissionBinaryLower.T60
