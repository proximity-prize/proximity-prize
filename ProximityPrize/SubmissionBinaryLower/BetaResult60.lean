import ProximityPrize.SubmissionBinaryLower.BetaRaise62
import ProximityPrize.SubmissionBinaryLower.BetaMixOne63
import ProximityPrize.SubmissionBinaryLower.BetaMixEight063
import ProximityPrize.SubmissionBinaryLower.BetaMixSixteen063
import ProximityPrize.SubmissionBinaryLower.BetaMixSixteen163
import ProximityPrize.SubmissionBinaryLower.BetaMixSixteen3463
import ProximityPrize.SubmissionBinaryLower.BetaMixBig163
import ProximityPrize.SubmissionBinaryLower.BetaMixBig263
import ProximityPrize.SubmissionBinaryLower.BetaMixFour63
import ProximityPrize.SubmissionBinaryLower.BetaMixTwo63
import ProximityPrize.SubmissionBinaryLower.BetaMixEight163
import ProximityPrize.SubmissionBinaryLower.BetaMixEight263
import ProximityPrize.SubmissionBinaryLower.BetaMixEight3463
import ProximityPrize.SubmissionBinaryLower.BetaMixSixteen263
import ProximityPrize.SubmissionBinaryLower.BetaMixThirty063
import ProximityPrize.SubmissionBinaryLower.BetaMixBig063
import ProximityPrize.SubmissionBinaryLower.BetaUniformHigh63
import ProximityPrize.SubmissionBinaryLower.BetaJointLift63
import ProximityPrize.SubmissionBinaryLower.BetaBase60
import ProximityPrize.SubmissionBinaryLower.BetaMake60
import ProximityPrize.SubmissionBinaryLower.BetaTwo60
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407ExteriorNative
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => rationalDerivative
attribute [local irreducible] Ndom
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430
open ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open B6407ExteriorHasse
namespace Jet60
variable {x:L} {A T V W J:G} {a H ρ τ y θ γ u i m:ℤ} {k l:ℕ}
set_option maxHeartbeats 1950000
theorem makeOutside (B:BetaExteriorOrders a H ρ τ y θ γ u)
 (hpole:τ=0→ρ<0→BetaExteriorPoleClass a H ρ y)
 (hD:0≤betaD a ρ τ) (ho:τ=0→a%2=1→1≤betaD a ρ τ)
 (he:0<τ→betaD a ρ τ=0→a%2=1→ρ≤ -2)
 (D:Tape A T) (hl:l≤4→l=D.j)
 (R:0<τ→Ready x A T V W J a ρ τ y θ)
 (fl:l≤4→Floor60 l (zz a ρ τ y) (tt θ τ y) (D.fee x)):
 Site 4 l a H ρ τ y (tt θ τ y) (D.fee x) 0 0:=by
 have ha:=B.leading_nonnegative
 have ht:=B.numerator_nonnegative
 have hy:=B.source_order
 have hh:=B.middle_nonnegative
 have hw:=B.wronskian_order
 have it:2*tt θ τ y=a+H+y:=by unfold tt;omega
 have sy:=B.source_unit_at_denominator_root
 refine ⟨by decide,ha,ht,it,le_rfl,le_rfl,by omega,by omega,by omega,by omega,fun _=>hh,
  by omega,by omega,by omega,by omega,?_,fl,by omega,?_,?_,by omega,fun _=>⟨⟨θ,γ,u,B⟩,hpole⟩,by omega,by omega,by omega,?_⟩
 ·intro _
  refine ⟨hy,sy,hD,ho,ext_polar48 B,?_,?_,?_,?_⟩
  ·intro h e
   exact ⟨(ext_order42 B e h).1,fun odd=>⟨he h e odd,(ext_odd45 B e h odd).1⟩⟩
  ·intro hτ hd
   have y0:=sy (by omega)
   have hc:=B.middle_wronskian_contact
   have par:=B.leading_parity
   have pol:=ext_polar48 B
   unfold betaD at pol
   have e:=B.minimum_alternative
   clear * - e hτ hd y0 hw hc par pol ha hh
   rcases e with h|h|h<;>omega
  ·intro hτ ea er eh
   have y0:=sy (by omega)
   have c:=R (by omega) 0 (by omega) le_rfl (by omega) (by omega)
    (by unfold zz;omega) (by omega) (by omega)
   have p:=c.parity.1 (by unfold zz;omega)
   unfold zz at p
   omega
  ·intro hτ ea er eh
   have y0:=sy (by omega)
   have c:=R (by omega) 6 (by omega) (by decide) (by omega) (by omega)
    (by unfold zz;omega) (by omega) (by omega)
   rw[show zz a ρ τ y= -4 by unfold zz;omega,show tt θ τ y=5 by omega] at c
   obtain ⟨p,_⟩:=square_order (c.tf.prod (c.zat (by decide))) c.base (by decide)
   omega
 ·intro _ hτ ea er eh u
  have y0:=sy (by omega)
  have c:=R (by omega) 6 (by omega) (by decide) (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
  rw[show zz a ρ τ y= -4 by unfold zz;omega,show tt θ τ y=4 by omega] at c
  exact c.outside0 D (by have:=hl (by omega);omega)
 ·intro _ hτ ea er u
  have y0:=sy (by omega)
  have c:=R (by omega) 1 (by omega) (by decide) (by omega) (by omega)
   (by unfold zz;omega) (by omega) (by omega)
  have e:D.j=0:=by have:=hl (by omega);omega
  rw[D.f0 e]
  apply le_trans _ (c.logA (D.a e))
  unfold zz
  omega
 ·intro _ le big shape tp
  have w:=(R (by omega)).exterior63 D (sy (by omega)) big ha tp shape
  rw[hl le]
  exact w.map (fun _=>True.intro)
end Jet60
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace
namespace ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
open Polynomial B6401Params B6407Table4Common B6407Table4Common.KerD45Data B6407Table4K
open B6407NativePlace B6407TerminalResultant B6407ExteriorNative B6407ExteriorHasse
open B6407HighThreeProfile B6407ScaledShearPullback
open BetaKernel.NativeTypes B6407NativePlace.Jet60
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxRecDepth 6500
set_option maxHeartbeats 1950000
set_option linter.unusedSectionVars false
local notation "Fld" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure Fld
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => algebraMap Fld L
attribute [local irreducible] Ndom
variable {D:KerD45Data} {S:KerD45Syzygy D} {p q r:Fld[X]}
variable {data:NativeFlatBetaData S p q r} {g:Fld}
section
def level (F:NativeRootLevel data) (D₁:Lab data g):ℕ:=if 2≤F.j then D₁.j else 5
noncomputable def amount (F:NativeRootLevel data) (D₁:Lab data g) (x:L):ℤ:=
 if level F D₁≤4 then D₁.fee x else 0
theorem ofSite {F:NativeRootLevel data} {D₁:Lab data g} {x:L}
 {k:ℕ} {a H ρ τ y t i m:ℤ}
 (B:Site k (level F D₁) a H ρ τ y t (D₁.fee x) i m):
 Site k (level F D₁) a H ρ τ y t (amount F D₁ x) i m:=by
 unfold amount
 split_ifs with h
 ·exact B
 exact ⟨B.kind,B.ha,B.ht,B.intt,B.nn,B.mn,B.one,B.two,B.node,B.low,B.mid,B.z,B.o,B.d,
  B.tri,B.out,fun e=>False.elim (h e),B.hit,by omega,by omega,fun e=>False.elim (h e),B.ext62,by omega,B.fresh1,B.orders63,fun _ e=>False.elim (h e)⟩
theorem label (F:NativeRootLevel data) (D₁:Lab data g)
 (h:level F D₁≤4):2≤F.j∧level F D₁=D₁.j:=by
 unfold level at *
 split_ifs at *<;>omega
theorem po_node (P:Fld[X]) (i:I):
 po P (nativeDomainEmbedding i)=(P.rootMultiplicity (BinaryIRSProfile.domain i):ℤ):=by
 unfold po
 rw[show nativeDomainEmbedding i=jK (BinaryIRSProfile.domain i) from rfl,
  ←eq_rootMultiplicity_map (jK).injective]
theorem grid (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (qn:q≠0) (x:L) (h:level F D₁≤4):
 Floor60 (level F D₁) (zz (leadingOrder D x) (ROrder data x) (tauOrder data x) (sourceOrder data x))
 (tt (po q x) (tauOrder data x) (sourceOrder data x)) (D₁.fee x):=by
 obtain ⟨hf,e⟩:=label F D₁ h
 rw[e]
 exact lower F hf c qn D₁ x
theorem feeSum (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (qn:q≠0):
 (∑ x∈betaPlaceSet data,amount F D₁ x)≤0:=by
 by_cases h:level F D₁≤4
 ·simp only[amount,ite_eq_left h]
  apply D₁.sum
  intro x hx
  have miss (f:L[X]) (cover:f.roots.toFinset⊆betaPlaceSet data):
    f.rootMultiplicity x=0:=by
   rw[←count_roots]
   exact Multiset.count_eq_zero.mpr (fun i=>hx (cover (Multiset.mem_toFinset.mpr i)))
  have empty:tauOrder data x=0:=by
   have no:¬0<tauOrder data x:=fun hp=>hx (by
    have u:=(mem_betaRoots data x).mpr hp
    simp only[betaPlaceSet,Finset.mem_union];tauto)
   have nn:0≤tauOrder data x:=Int.natCast_nonneg _
   omega
  have f:=grid F D₁ c qn x h
  rw[empty] at f
  unfold zz tt po leadingOrder sourceOrder ROrder ord at f
  rw[miss,miss,miss,miss,miss] at f
  ·simp only[Nat.cast_zero,zero_add,sub_zero,mul_zero] at f
   exact f.miss
  all_goals intro y hy;clear * - hy;simp only[betaPlaceSet,Finset.mem_union];tauto
 simp[amount,h]
end
section
structure Marks (F:NativeRootLevel data) (J J₄:Finset I):Prop where
 cap:∀ i,D.k i≤3
 prim:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0 ∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0
 hit:∀ i,((D.k i=1∧2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)) ∨
   (D.k i=2∧1≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i))) →
    2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i) →
    (if F.j≤2 then 16 else 32)≤ q.rootMultiplicity (BinaryIRSProfile.domain i)→i∈J
 hit₄:∀ i,D.k i=1→2≤(D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i)→
    2≤(D.gj 1).rootMultiplicity (BinaryIRSProfile.domain i)→
    (if F.j≤2 then 16 else 32)≤ q.rootMultiplicity (BinaryIRSProfile.domain i)→
    (D.f0.map (evalRingHom (BinaryIRSProfile.domain i))).coeff 4=0→i∈J₄
def mark (J:Finset I) (i:I):ℤ:=if i∈J then 1 else 0
def sample (F:NativeRootLevel data) (D₁:Lab data g) (x:L) (k:ℕ) (a b:ℤ):Prop:=
 Site k (level F D₁) (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x)
  (sourceOrder data x) (tt (po q x) (tauOrder data x) (sourceOrder data x)) (amount F D₁ x) a b
theorem atNode (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (i:I):
 sample F D₁ (nativeDomainEmbedding i) (D.k i) (mark J i) (mark J₄ i):=by
 obtain ⟨liftY,_,_,_,row,hH3,hpole3⟩:=
  native_beta_node_orders_k3 data i ((M.cap i).trans (by decide))
   G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
 have pos (hk:D.k i=3):nodeLeading D i=1∧0<nodeROrder data i:=
  native_positive_at_three data G i hk (M.prim i)
 obtain ⟨hL,h0,h3,_⟩:=local_node_lower row (M.cap i) pos hH3 hpole3
 have one:=data.k1_lower42 i liftY G.middle row
 have enter (ha:1≤((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ))
   (hh:1≤ord (BinaryIRSProfile.domain i) (planeMap (D.gj 1)/planeMap Ndom))
   (ht:4≤(data.d.rootMultiplicity (BinaryIRSProfile.domain i):ℤ)):
   (if F.j≤2 then 16 else 32)≤q.rootMultiplicity (BinaryIRSProfile.domain i):=by
  have sy:=row.source_order
  have wr:=row.wronskian_order
  split_ifs with sm
  ·clear * - ha hh ht sy wr;split_ifs at sy<;>omega
  have div:=(high_order42 F sm).trans (F.order_divides (nativeDomainEmbedding i))
  rw[node_tau_mapped] at div
  unfold nodeTau at div
  clear * - ha hh ht sy wr div;split_ifs at sy<;>omega
 have check (ht:0<tauOrder data (nativeDomainEmbedding i)):
   po Ndom (nativeDomainEmbedding i)=sourceOrder data (nativeDomainEmbedding i):=by
  rw[po_node,node_source_mapped,(locator_simple44 i).2,Nat.cast_one]
  rw[node_tau_mapped] at ht
  exact (row.source_order.trans (ite_eq_left ht)).symm
 have R:=fun h=>ready c G.qNonzero (nativeDomainEmbedding i) h (check h)
 have fl:=grid F D₁ c G.qNonzero (nativeDomainEmbedding i)
 unfold sample
 apply ofSite
 simp only[node_leading_mapped,node_rOrder_mapped,node_tau_mapped,node_source_mapped,po_node] at R fl ⊢
 rw[node_middle_mapped D G.middle]
 refine makeNode row (M.cap i) hL h0 h3 (fun hk=>(pos hk).1) hH3 one D₁
  (fun h=>(label F D₁ h).2) R fl (by unfold mark;split_ifs<;>decide)
  (by unfold mark;split_ifs<;>decide) ?_ ?_ ?_ ?_
 ·intro hk ha hh ht
  have v:=M.hit i (Or.inl ⟨hk,by clear * - ha;omega⟩) (middle_mult44 i G.middle hh)
   (enter (by omega) hh ht)
  simp[mark,v]
 ·intro hk ha hh ht
  have v:=M.hit i (Or.inr ⟨hk,by clear * - ha;omega⟩) (middle_mult44 i G.middle hh)
   (enter ha hh (by omega))
  simp[mark,v]
 ·intro hk ha hh ht hu
  have v:=M.hit₄ i hk (by clear * - ha;omega) (middle_mult44 i G.middle hh)
   (enter (by omega) hh ht) (u0 i hu)
  simp[mark,v]
 ·intro hk ha hh hu
  exact k2top i hk (M.prim i) (by clear * - ha;omega) (middle_mult44 i G.middle hh) (u0 i hu)
theorem outside (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) (x:L) (out:Outside x):
 sample F D₁ x 4 0 0:=by
 obtain ⟨_,_,row,hpole⟩:=
  native_beta_exterior_orders_and_poles data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare x out
 have hpole':tauOrder data x=0→ROrder data x<0 →
   BetaExteriorPoleClass (leadingOrder D x) (middleExteriorOrder D x) (ROrder data x) (sourceOrder data x):=by
  intro ht hr
  have ht0:(data.d.map jK).rootMultiplicity x=0:=by
   unfold tauOrder at ht;exact_mod_cast ht
  exact hpole ht0 hr
 obtain ⟨hD,ho,he⟩:=local_exterior_lower row hpole'
 have check (ht:0<tauOrder data x):po Ndom x=sourceOrder data x:=by
  rw[po,Polynomial.rootMultiplicity_eq_zero (map_locator_at x out),Nat.cast_zero]
  exact (row.source_unit_at_denominator_root ht).symm
 unfold sample
 apply ofSite
 rw[exterior_middle_eq D G.middle x out]
 exact makeOutside row hpole' hD ho (fun i j k=>(he i j k).1) D₁ (fun h=>(label F D₁ h).2)
  (fun h=>ready c G.qNonzero x h (check h)) (grid F D₁ c G.qNonzero x)
end
section
theorem sum_node (D:KerD45Data) (cap:∀ i,D.k i≤3) (w:Rate):
 (∑ i:I,w.node (D.k i))=w.z*D.n0+w.o*D.n1-w.v*D.n3:=by
 have hterm (i:I):w.node (D.k i) =
   (if D.k i=0 then w.z else 0)+(if D.k i=1 then w.o else 0)-
   (if 3≤D.k i then w.v else 0):=by
  have hi:=cap i
  simp only[Rate.node,show D.k i=3↔3≤D.k i by omega]
 have hc0:(Finset.univ.filter fun i:I=> D.k i=0).card=D.n0:=by
  unfold KerD45Data.n0;congr 1
 have hc1:(Finset.univ.filter fun i:I=> D.k i=1).card=D.n1:=by
  unfold KerD45Data.n1;congr 1
 have hc3:(Finset.univ.filter fun i:I=> 3≤ D.k i).card=D.n3:=by
  unfold KerD45Data.n3;congr 1
 simp_rw[hterm]
 rw[Finset.sum_sub_distrib,Finset.sum_add_distrib,
  ←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter,
  Finset.sum_const,Finset.sum_const,Finset.sum_const,hc0,hc1,hc3]
 simp only[nsmul_eq_mul]
 ring
theorem sum_pen (D:KerD45Data) (w:Rate):
 (∑ i:I,w.pen (D.k i) (leadingOrder D (nativeDomainEmbedding i)))=
  w.e*(nativeExceptionalTwoSites D).card:=by
 have pt (i:I):w.pen (D.k i) (leadingOrder D (nativeDomainEmbedding i))=
   if D.k i=2∧(D.gj 2).eval (BinaryIRSProfile.domain i)=0 then w.e else 0:=by
  rw[node_leading_mapped]
  have mult:=rootMultiplicity_pos (x:=BinaryIRSProfile.domain i) D.g2_ne_zero
  unfold Rate.pen nodeLeading
  simp only[Polynomial.IsRoot] at mult
  have cond:1≤((D.gj 2).rootMultiplicity (BinaryIRSProfile.domain i):ℤ) ↔
    (D.gj 2).eval (BinaryIRSProfile.domain i)=0:=by
   refine Iff.trans ?_ mult
   clear * - mult;omega
  simp only[cond]
 simp only[pt,←Finset.sum_filter,nativeExceptionalTwoSites,Finset.sum_const,nsmul_eq_mul]
 ring
theorem sum_mark (J:Finset I):(∑ i:I,mark J i)=(J.card:ℤ):=by
 simp[mark,←Finset.sum_filter]
theorem aggregate (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0):
 Total F.order (level F D₁) (betaWeight D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (nativeExceptionalTwoSites D).card J.card J₄.card:=by
 obtain ⟨hsa,hsr,hsτ,hsy,hso⟩:=betaPlaceSet_sums data
 let s:=betaPlaceSet data
 have he:8*(data.e.natDegree:ℤ)≤(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear * - this;omega
 refine ⟨(D.gj 2).natDegree,spatialDegree data.R,∑ x∈s,middleOrder D x,∑ x∈s,sourceOrder data x,
  data.source.natDegree,data.e.natDegree,∑ x∈s,max 0 (tauOrder data x-(F.order:ℤ)),∑ x∈s,amount F D₁ x,
  ⟨middle_sum40 data G M.cap,(beta_scalar_U_bound data G p0 m21).1,hsy,he,derivative_excess_int F,
   Int.natCast_nonneg _,feeSum F D₁ c G.qNonzero,beta_infinity48 data G⟩,?_⟩
 intro b w test
 let cost (x:L):ℤ:=b.eval (8*leadingOrder D x+20*ROrder data x-8*tauOrder data x)
   (middleOrder D x) (leadingOrder D x) (sourceOrder data x) (tauOrder data x)
   (max 0 (tauOrder data x-(F.order:ℤ))) (amount F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map nativeDomainEmbedding
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes ⊆ s:=by
  intro x hx
  simp only[s,betaPlaceSet,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes ∪ ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(leadingOrder D (nativeDomainEmbedding i)%2)+w.pen (D.k i) (leadingOrder D (nativeDomainEmbedding i))≤
   cost (nativeDomainEmbedding i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i):=
  test (atNode F D₁ c G M i) (F.order_divides _)
 have hext (x:L) (hx:x∈ext):w.den*(leadingOrder D x%2)≤cost x:=by
  have hout:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have h:=test (outside F D₁ c G x hout) (F.order_divides x)
  simpa [Rate.pen,Rate.node,cost] using h
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=> hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_mark,sum_mark]
 have all:
    (∑ x∈s,w.den*(leadingOrder D x%2))+w.e*(nativeExceptionalTwoSites D).card≤
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card):=by
  rw[←hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   hp,sum_pen,sum_node D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[←Finset.mul_sum,hso] at all
 simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 exact all
theorem payJoint63 (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0) (five:5≤F.j) (three:3≤level F D₁∧level F D₁≤4):
 Rate.paid tall 3999554 (betaWeight D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (nativeExceptionalTwoSites D).card J.card J₄.card:=by
 obtain ⟨hsa,hsr,hsτ,hsy,hso⟩:=betaPlaceSet_sums data
 let s:=betaPlaceSet data
 have he:8*(data.e.natDegree:ℤ)≤(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear * - this;omega
 have bnd:Bounds (betaWeight D) (D.gj 2).natDegree (spatialDegree data.R)
  (∑ x∈s,middleOrder D x) (∑ x∈s,sourceOrder data x) data.source.natDegree data.e.natDegree
  (∑ x∈s,max 0 (tauOrder data x-(F.order:ℤ))) (∑ x∈s,amount F D₁ x):=
  ⟨middle_sum40 data G M.cap,(beta_scalar_U_bound data G p0 m21).1,hsy,he,derivative_excess_int F,
   Int.natCast_nonneg _,feeSum F D₁ c G.qNonzero,beta_infinity48 data G⟩
 have sourced:(∑ x∈s,sourceOrder data x)=(data.source.natDegree:ℤ):=by
  have cover:(data.source.map jK).roots.toFinset ⊆ s:=by
   intro x hx
   simp only[s,betaPlaceSet,Finset.mem_union]
   exact Or.inl (Or.inl (Or.inr (Or.inl hx)))
  have hm:=sum_multiplicities_eq_degree (data.source.map jK) s cover
  rw[natDegree_map_eq_of_injective (jK).injective] at hm
  simp only[sourceOrder,← Nat.cast_sum]
  exact_mod_cast hm
 rw[sourced] at bnd
 have div32:(32:ℤ)∣(F.order:ℤ):=by
  have hh:32∣F.order:=by unfold NativeRootLevel.order;exact pow_dvd_pow 2 five
  exact_mod_cast hh
 let b:=mixHigh63
 let w:=tall
 let cost (x:L):ℤ:=b.eval (8*leadingOrder D x+20*ROrder data x-8*tauOrder data x)
   (middleOrder D x) (leadingOrder D x) (sourceOrder data x) (tauOrder data x)
   0 (amount F D₁ x)
 let nodes:Finset L:=(Finset.univ:Finset I).map nativeDomainEmbedding
 let ext:Finset L:=s \ nodes
 have hnodes_sub:nodes ⊆ s:=by
  intro x hx
  simp only[s,betaPlaceSet,Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hx))))
 have hs_union:nodes ∪ ext=s:=Finset.union_sdiff_of_subset hnodes_sub
 have hdisj:Disjoint nodes ext:=Finset.disjoint_sdiff
 have hnode (i:I):
   w.den*(leadingOrder D (nativeDomainEmbedding i)%2)+w.pen (D.k i) (leadingOrder D (nativeDomainEmbedding i))≤
   cost (nativeDomainEmbedding i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i)+3185500*sourceOrder data (nativeDomainEmbedding i):=
  nodeHigh63 (atNode F D₁ c G M i) (M.cap i) (div32.trans (F.order_divides _)) three
 have hext (x:L) (hx:x∈ext):w.den*(leadingOrder D x%2)≤cost x:=by
  have hout:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  exact outsideHigh63 (outside F D₁ c G x hout) (div32.trans (F.order_divides x)) three
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=> hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_mark,sum_mark]
 have hyMark:(∑ i:I,3185500*sourceOrder data (nativeDomainEmbedding i))=
   3185500*∑ i:I,sourceOrder data (nativeDomainEmbedding i):=by rw[Finset.mul_sum]
 have all:
    (∑ x∈s,w.den*(leadingOrder D x%2))+w.e*(nativeExceptionalTwoSites D).card≤
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card)+
     3185500*(∑ i:I,sourceOrder data (nativeDomainEmbedding i)):=by
  rw[←hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   Finset.sum_add_distrib,hp,hyMark,sum_pen,sum_node D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all sourced
 rw[←Finset.mul_sum,hso] at all
 simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const_zero] at all
 rw[hsa,hsr,hsτ,sourced] at all
 exact costHigh63 bnd (jointLift63 F five) all
end
section
def other (D:KerD45Data):Prop:=
 273747*1000000≤1000000*betaWeight D+2150612*(D.n0:ℤ)+1075118*(D.n1:ℤ)-
   1068395*(D.n3:ℤ)-131179*((denominator (D.gj 2)).natDegree:ℤ)
private theorem tall_order64 (F:NativeRootLevel data) (h:6≤F.j):(64:ℤ)∣(F.order:ℤ):=by
 have hh:64∣F.order:=by unfold NativeRootLevel.order;exact pow_dvd_pow 2 h
 exact_mod_cast hh
theorem choose (F:NativeRootLevel data) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0) (no:¬other D):
 Rate.paid (if F.j≤2 then ⟨6927126,3404929,3588514,864759,74120,114671,407463⟩ else tall) 3999554
   (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (nativeExceptionalTwoSites D).card J.card J₄.card ∨
 (¬F.j≤2 ∧ Rate.paid ⟨6877097,3373696,3573933,877620,122869,127167,454277⟩ 3994698
   (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (nativeExceptionalTwoSites D).card J.card J₄.card):=by
 obtain ⟨g,c,_⟩:=data.rootK_form
 obtain ⟨T⟩:=tower (alpha data) (temp data g)
 obtain ⟨A,R,H,Y₀,s,U,C₀,B,b,invoice⟩:=aggregate F T c G M p0 m21
 by_cases sm:F.j≤1
 ·left
  rw[ite_eq_left (by omega:F.j≤2)]
  have h:(F.order:ℤ)=1∨(F.order:ℤ)=2:=by
   unfold NativeRootLevel.order
   interval_cases F.j<;>decide
  have l:level F T=5:=by simp only[level,ite_eq_right (by omega:¬2≤F.j)]
  rcases h with h|h
  ·exact paymixOne63 b invoice h l
  exact paymixTwo63 b invoice h l
 have cap:level F T≤4:=by rw[level,ite_eq_left (by omega:2≤F.j)];exact T.cap
 by_cases four:F.j=2
 ·left
  have h:(F.order:ℤ)=4:=by rw[NativeRootLevel.order,four];rfl
  rw[ite_eq_left (by omega:F.j≤2)]
  by_cases active:level F T≤2
  ·apply False.elim
   apply no
   have pay:Rate.paid cross 4177400 (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
      (nativeExceptionalTwoSites D).card J.card J₄.card:=by
    rcases b.alt with h0|h1
    ·exact pay9new b invoice h active h0
    exact pay10new b invoice h active h1
   clear * - pay
   unfold other
   simp only[Rate.paid,cross] at pay
   omega
  exact paymixFour63 b invoice h (by omega)
 have notSmall:¬F.j≤2:=by omega
 rw[ite_eq_right notSmall]
 by_cases eight:F.j=3
 ·left
  have h:(F.order:ℤ)=8:=by rw[NativeRootLevel.order,eight];rfl
  by_cases z:level F T=0
  ·exact paymixEight063 b invoice h z
  by_cases one:level F T=1
  ·exact paymixEight163 b invoice h one
  by_cases two:level F T=2
  ·exact paymixEight263 b invoice h two
  exact paymixEight3463 b invoice h (by omega)
 by_cases lev:F.j=4
 ·left
  have h:(F.order:ℤ)=16:=by rw[NativeRootLevel.order,lev];rfl
  by_cases z:level F T=0
  ·exact paymixSixteen063 b invoice h z
  by_cases one:level F T=1
  ·exact paymixSixteen163 b invoice h one
  by_cases two:level F T=2
  ·exact paymixSixteen263 b invoice h two
  exact paymixSixteen3463 b invoice h (by omega)
 have dw:=tall_order44 F notSmall eight lev
 by_cases one:level F T=1
 ·exact Or.inl (paymixBig163 b invoice dw one)
 by_cases two:level F T=2
 ·exact Or.inl (paymixBig263 b invoice dw two)
 by_cases z:level F T=0
 ·by_cases five:F.j=5
  ·have h:(F.order:ℤ)=32:=by rw[NativeRootLevel.order,five];rfl
   exact Or.inl (paymixThirty063 b invoice h z)
  exact Or.inr ⟨notSmall,paymixBig063 b invoice (tall_order64 F (by omega)) z⟩
 exact Or.inl (payJoint63 F T c G M p0 m21 (by omega) (by omega))
end
end ProximityPrize.SubmissionBinaryLower.BetaDirect6430.J60
