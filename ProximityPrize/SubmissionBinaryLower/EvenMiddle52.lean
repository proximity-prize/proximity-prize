import ProximityPrize.SubmissionBinaryLower.Sphere51Pay
set_option Elab.async false
set_option maxHeartbeats 5500000
set_option maxRecDepth 3600
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "jK" => (algebraMap K L)
noncomputable section
open B6407ExteriorNative
local notation "E" => FractionRing K[X]
local notation "ext" => (extend jK)
open B6430Wall1R B6407Prefix.Jet49
theorem plainShape52 {kind:TerminalSiteKind} {n:TerminalPointNumbers} (pr:TerminalPointRows kind n) :
  TShape47 kind.lowAllowance n.leading n.middle n.firstCoefficient n.initialSource
  n.firstNumerator n.secondNumerator n.finalSource n.crossPolynomial n.effectivePole
  n.determinantRoot (n.secondNumerator-n.firstDirection) (2*n.terminalDenominator+n.finalSource) := by
 obtain ⟨_,_,_,_,_,_,hi,_,_,src⟩:=wall1_basic pr
 have pe:=pr.second_factor
 have ow:=pr.wronskian
 have de:=pr.D_eq
 have node : kind.lowAllowance=1 → kind.isNode=1 := by
  cases kind <;> decide
 refine ⟨hi,pr.leading_nonneg,pr.middle_lower,pr.source_lower,pr.first_source_simple,
  pr.second_source_simple,pr.first_numerator_nonneg,pr.cross_polynomial_nonneg,pr.effective_pole_nonneg,
  pr.first_factor,by omega,by omega,?_,?_,?_,?_,fun i=>pr.originY (node i),?_,src,?_,?_,?_,?_⟩
 ·rw [←ow]; exact pr.effective_pole_cap
 ·have ht:=pr.determinant_lower
  unfold TerminalPointNumbers.halfPole at ht
  have du:=pr.det_eq
  omega
 ·have x:=pr.shift_cap
  have y:=pr.loss
  have z:=pr.phi_eq
  omega
 ·have x:=pr.middle_plane
  have y:=pr.cross_formula
  unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole at x
  clear * - x y ow pe
  omega
 ·intro z i
  have o:=pr.originY1 (node i)
  simp [z] at o
  exact o
 ·intro pos
  exact ⟨fun h=>(wall1_caseB_lt pr pos h).1,fun h=>(wall1_caseB_ge pr pos h).1⟩
 all_goals
  have x:=pr.w_eq
  have y:=pr.phi_eq
  have z:=pr.polar_eq
  first
  | have t:=pr.polar_triangle; clear * - x y z t; omega
  | have t:=pr.root_triangle; clear * - x y z t; omega
  | have t:=pr.shift_triangle; clear * - x y z t; omega
theorem middleHigh52 {i a h u y g G e p m k w r:ℤ} (s:TShape47 i a h u y g G e p m k w r)
  (pos:0 < G) (up:r+i < w) (bill:r-e < 2*(w-G-i)) : 2*h+w ≤ 2*r ∧ w ≤ 2*r+i := by
 have i0:=s.low
 have rn:=(s.basic pos.le).1
 have pg:p < G := by
  by_contra! ge
  have lo:=(s.atFar pos ge).2
  omega
 have gg:=(s.cross pos).1 pg
 have ur:=s.pay
 have sh:=s.shift
 have mp:=s.midpay
 have mw:w-i ≤ m:=by omega
 have mm:=s.wr
 clear * - mp mw gg ur bill i0 mm
 omega
def MidBill52 (i k r w a e G σ : ℤ) : Prop :=
 8*k-4*w-34-31*i+a+e ≤ σ ∧
 (0 < G → r+i < w → r-e < 2*(w-G-i) → 0 ≤ 8*k-4*w-34-31*i+a+e →
  5*(8*k-4*w-34-31*i)-20*r+10*w-5*a+66 ≤ 3*σ)
private theorem cashMid52 {A B R node pole:ℕ} {i a h M e d r w G:ℤ}
  (ia:0 ≤ i) (iu:i ≤ 1) (aa:0 ≤ a) (ee:0 ≤ e)
  (eqA:(A:ℤ)=a+4*d-2*(d%2)) (eqB:(B:ℤ)=h+2*d+node)
  (eqR:(R:ℤ)=11*node+A+e+M+34+31*i+12*d+4*(d%2))
  (dp:(pole:ℤ)=2*d)
  (md:0 < G → r+i < w → r-e < 2*(w-G-i) → 2*h+w ≤ 2*r ∧ w ≤ 2*r+i) :
  let due:=34+11*node+31*i.toNat+8*pole
  let σ:ℤ:=((min ((R-due)+(if due ≤ R then extra51 R A B else 0))
  ((R-due)+4*(R-due+34-9*pole)):ℕ):ℤ)+8*pole
  M+a+e ≤ σ ∧ (0 < G → r+i < w → r-e < 2*(w-G-i) → 0 ≤ M+a+e →
  5*M-20*r+10*w-5*a+66 ≤ 3*σ):=by
 intro due σ
 have hd:(due:ℤ)=34+11*node+31*i+8*pole:=by unfold due; omega
 have v:M+a+e ≤ ((R-due:ℕ):ℤ):=by omega
 constructor
 ·unfold σ
  omega
 intro gp up bill nonneg
 have mh:=md gp up bill
 have rr:due ≤ R:=by omega
 unfold σ extra51
 rw [if_pos rr]
 omega
def MidTicket52 (kind:TerminalSiteKind) (n:TerminalPointNumbers) (db dt σ : ℤ) : Prop :=
 ∀ d m:ℤ,db=0 → dt=2*d →
  TShape47 kind.lowAllowance (n.leading-4*d+2*(d%2)) (n.middle-2*d)
   (n.firstCoefficient-3*d+d%2) n.initialSource n.firstNumerator n.secondNumerator n.finalSource
   n.crossPolynomial m (n.determinantRoot-2*d)
   (n.secondNumerator-n.firstDirection-d+d%2) (2*n.terminalDenominator+n.finalSource-3*d+d%2) →
  MidBill52 kind.lowAllowance (n.determinantRoot-2*d) (2*n.terminalDenominator+n.finalSource-3*d+d%2)
   (n.secondNumerator-n.firstDirection-d+d%2) (n.leading-4*d+2*(d%2)) n.finalSource n.secondNumerator σ
private theorem midTicketCore52 {n:TerminalPointNumbers} {kind:TerminalSiteKind}
  {x:L} {A B:Polynomial L} {R c p node:ℕ} (bn:B≠0)
  (pr:TerminalPointRows kind n)
  (aa:(A.rootMultiplicity x:ℤ)=n.leading) (bb:(B.rootMultiplicity x:ℤ)=n.middle+node)
  (ro:(R:ℤ)=11*(node:ℤ)+n.leading+n.finalSource+4*n.resultantDirection) :
  MidTicket52 kind n c p
   ((guarded51 x A B R (34+11*node+31*kind.lowAllowance.toNat+20*c+8*p) (9*p):ℤ)+8*p) := by
 intro d m hc hp sh
 have c0:c=0:=by omega
 have ia:=sh.low
 have ee:=pr.second_source_simple
 have de:=pr.det_eq
 have dr:=pr.S_eq
 simp only [guarded51,cash51,profit51,ite_eq_right bn,c0,mul_zero,add_zero]
 apply cashMid52 (h:=n.middle-2*d) (d:=d) (by omega) (by omega) sh.lead (by omega)
  (by omega) (by omega) (by omega) hp (middleHigh52 sh)
theorem NativeAlphaData.TerminalData.midTicket52 {D:KerD45Data} {s:KerD45Syzygy D}
  {p q:K[X]} {R T:E} {A:NativeAlphaData s p q R T}
  {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q} {r:K[X]}
  (data:A.TerminalData B r)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (cut pole:K[X]) (x:L) {kind:TerminalSiteKind} (atSite:TerminalSiteAt D x kind)
  {m:ℤ} (pr:TerminalPointRows kind (data.pointNumbers x m))
  (bn:D.gj 1≠0)
  : MidTicket52 kind (data.pointNumbers x m) (ord x (ext (planeMap cut))) (ord x (ext (planeMap pole)))
   ((refund49 D cut pole x:ℤ)+8*ord x (ext (planeMap pole))) := by
 let n:=data.pointNumbers x m
 have ro:ord x (ext (planeMap D.ResY))=11*ord x (ext (planeMap Ndom))+n.leading+n.finalSource+
   4*n.resultantDirection:=data.resultant_order p2 q2 r2 x
 have aa:ord x (ext (planeMap (D.gj 2)))=n.leading:=rfl
 have bb:ord x (ext (planeMap (D.gj 1)))=n.middle+ord x (ext (planeMap Ndom)):=by
  change _ = _-_+_
  exact (sub_add_cancel _ _).symm
 obtain ⟨_,low,_⟩:=atSite.site_values
 rw [extended_polynomial_order] at aa
 rw [extended_polynomial_order,extended_polynomial_order] at bb ro
 unfold refund49
 rw [extended_polynomial_order,extended_polynomial_order,low]
 have nb:(D.gj 1).map jK≠0:=fun h=>bn ((Polynomial.map_injective jK (jK).injective) (by simpa using h))
 intro d m hc hp sh
 have mid:=midTicketCore52 nb pr aa bb ro d m hc hp sh
 unfold MidBill52 at mid ⊢
 exact ⟨mid.1.trans (add_le_add_left (Int.ofNat_le.mpr (le_max_left _ _)) _),
  fun g w h a=>(mid.2 g w h a).trans (mul_le_mul_of_nonneg_left
   (add_le_add_left (Int.ofNat_le.mpr (le_max_left _ _)) _) (by decide))⟩
end
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
