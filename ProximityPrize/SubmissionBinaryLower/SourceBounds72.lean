import ProximityPrize.SubmissionBinaryLower.GroupOfThirdGlobal6438
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
open B6430Wall1Hasse2 B6430Wall1R BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 4500000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

structure SourceBounds72 (x:ℕ→ℚ) (z:ℚ):Prop where
 second:0≤x 19+x 4+x 5
 first:0≤x 15+x 4+x 5
 even:x 8-z≤2*x 15+2*(x 4+x 5)
 den:0≤x 16

private theorem local72 {kind:TerminalSiteKind} {n:TerminalPointNumbers}
 (p:TerminalPointRows kind n):
 -kind.lowAllowance≤n.secondCoefficient ∧ -kind.lowAllowance≤n.firstCoefficient ∧
 n.leading-n.leading%2≤2*n.firstCoefficient+2*kind.lowAllowance:=by
 have a:=p.source_lower
 have b:=p.second_factor
 have c:=p.second_source_simple
 have d:=p.middle_lower
 have e:=p.first_factor
 have f:=p.first_source_simple
 have j:0≤kind.lowAllowance:=by cases kind<;>decide
 omega

theorem sourceBounds72 (data:A.TerminalData B r) (input:NativeInputs A r):
 SourceBounds72 (terminalCoordinates A B r)
  ((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℚ):=by
 let lead:=planeMap (D.gj 2)
 let u:=ext A.layer.next
 let t:=ext B.next
 let sites:=((terminalSupport u∪terminalSupport t)∪terminalSupport (ext lead))∪
   ((D.gj 2).map jK).roots.toFinset
 have su:terminalSupport u⊆sites:=by intro x hx;simp[sites,hx]
 have st:terminalSupport t⊆sites:=by intro x hx;simp[sites,hx]
 have sa:terminalSupport (ext lead) ⊆ sites:=by intro x hx; simp[sites,hx]
 let odd (x:L):=ord x (ext lead)%2
 have osum:(∑ x∈sites,odd x)=((B6407ScaledShearPullback.denominator (D.gj 2)).natDegree:ℤ):=by
  have h:=reduced_leading_degree_eq_odd_sum jK (D.gj 2) D.g2_ne_zero sites (by intro x hx;simp[sites,hx])
  rw[h,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[odd,lead]
  rw[extended_polynomial_order]; omega
 have asum:(∑ x∈sites,ord x (ext lead))=((D.gj 2).natDegree:ℤ):=by
  rw[terminal_sum_degree (ext lead) sites sa,spatialDegree_extend jK lead (plane_ne D.g2_ne_zero)]
  exact spatialDegree_algebraMap _
 have low:=sum_allowance_le D sites
 have pt (x:L) (_:x∈sites):
    -squarePolarAllowance D x≤ord x t ∧ -squarePolarAllowance D x≤ord x u ∧
    ord x (ext lead)-odd x≤2*ord x u+2*squarePolarAllowance D x:=by
  obtain ⟨kind,site⟩:=exists_terminalSiteAt D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
   input.Tn input.norm input.width input.cap input.primitive x site
  rw[site.site_values.2.1]
  exact local72 pr
 have h0:=Finset.sum_le_sum fun x hx=>(pt x hx).1
 have h1:=Finset.sum_le_sum fun x hx=>(pt x hx).2.1
 have h2:=Finset.sum_le_sum fun x hx=>(pt x hx).2.2
 have hu:spatialDegree u=spatialDegree A.layer.next:=spatialDegree_extend jK _ A.layer.next_ne
 have ht:spatialDegree t=spatialDegree B.next:=spatialDegree_extend jK _ B.next_ne
 simp only[Finset.sum_neg_distrib,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
  terminal_sum_degree u sites su,terminal_sum_degree t sites st,osum,asum,hu,ht] at h0 h1 h2
 constructor
 ·simp only[terminalCoordinates]
  exact_mod_cast (show (0:ℤ)≤spatialDegree B.next+D.n0+D.n1 by omega)
 ·simp only[terminalCoordinates]
  exact_mod_cast (show (0:ℤ)≤spatialDegree A.layer.next+D.n0+D.n1 by omega)
 ·simp only[terminalCoordinates]
  exact_mod_cast (show ((D.gj 2).natDegree:ℤ)-(B6407ScaledShearPullback.denominator (D.gj 2)).natDegree≤
    2*spatialDegree A.layer.next+2*((D.n0:ℤ)+D.n1) by omega)
 ·simp only[terminalCoordinates];positivity

end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
