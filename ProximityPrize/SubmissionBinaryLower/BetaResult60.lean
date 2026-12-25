import ProximityPrize.SubmissionBinaryLower.BetaLocal10bStep63
import ProximityPrize.SubmissionBinaryLower.BetaJoin65
import ProximityPrize.SubmissionBinaryLower.BetaLocal0Step63
import ProximityPrize.SubmissionBinaryLower.BetaLocal1Step63
import ProximityPrize.SubmissionBinaryLower.BetaLocal2Step63
import ProximityPrize.SubmissionBinaryLower.BetaLocal9aStep63
import ProximityPrize.SubmissionBinaryLower.BetaLocal9bStep63
import ProximityPrize.SubmissionBinaryLower.BetaLocal10Step63
import ProximityPrize.SubmissionBinaryLower.BetaLocal64u0x8hi
import ProximityPrize.SubmissionBinaryLower.BetaLocal64u1x8hi
import ProximityPrize.SubmissionBinaryLower.BetaLocal64u2x8hi
import ProximityPrize.SubmissionBinaryLower.BetaLocal64u3x64hi
import ProximityPrize.SubmissionBinaryLower.BetaLocal64high8L34
import ProximityPrize.SubmissionBinaryLower.BetaLocal64high16L34
import ProximityPrize.SubmissionBinaryLower.BetaLocal64high32L4
import ProximityPrize.SubmissionBinaryLower.BetaLocal64high64L4
import ProximityPrize.SubmissionBinaryLower.BetaLocal64max128
import ProximityPrize.SubmissionBinaryLower.BetaLocal64max256
import ProximityPrize.SubmissionBinaryLower.BetaLocal64max512
import ProximityPrize.SubmissionBinaryLower.BetaSource64
import ProximityPrize.SubmissionBinaryLower.BetaDeep64
import ProximityPrize.SubmissionBinaryLower.BetaOutside63
import ProximityPrize.SubmissionBinaryLower.BetaFifteen62
import ProximityPrize.SubmissionBinaryLower.BetaJoint62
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
  B.tri,B.out,(fun ek=>by
   obtain ⟨a1,a2,a3,a4,a5,_⟩:=B.extra ek
   exact ⟨a1,a2,a3,a4,a5,fun eq=>False.elim (h (by omega))⟩),
  fun e=>False.elim (h e),B.hit,by omega,by omega,fun e=>False.elim (h e),B.ext62,by omega,B.fresh1,by omega,B.node63,by omega,fun e=>False.elim (h e)⟩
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
 refine makeNode row (M.cap i) hL h0 h3 (fun hk=>(pos hk).1) hH3 one (node64 G i liftY row) D₁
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
 obtain ⟨liftY,_,row,hpole⟩:=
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
 exact makeOutside row hpole' (native62 G x liftY row) hD ho (fun i j k=>(he i j k).1) (exterior64 G x liftY row) D₁ (fun h=>(label F D₁ h).2)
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
noncomputable def fee65 (D₁:Lab data g) (x:L):ℤ:=
 if D₁.j≤1 then D₁.fee x else 0
theorem mini65 (D₁:Lab data g) (c:g^4=Ndom.coeff 1) (qn:q≠0)
 (x:L) (k:ℕ) (hk:k=4→Outside x)
 (theta65:2*tt (po q x) (tauOrder data x) (sourceOrder data x)=leadingOrder D x+middleOrder D x+sourceOrder data x):
 Mini65 D₁.j k (leadingOrder D x) (middleOrder D x) (ROrder data x) (tauOrder data x)
  (sourceOrder data x) (tt (po q x) (tauOrder data x) (sourceOrder data x)) (fee65 D₁ x):=by
 have ha:At x (pol (D.gj 2)) (leadingOrder D x):=po_at _ _ D.g2_ne_zero
 have hs:At x (pol data.source) (sourceOrder data x):=po_at _ _ (sn data)
 have hd:At x (pol data.d) (tauOrder data x):=po_at _ _ data.d_ne
 have he:=po_at x _ data.e_ne
 have af:At x (alpha data) (leadingOrder D x+sourceOrder data x+ROrder data x-2*tauOrder data x-6*po data.e x):=
  (((ha.prod hs).prod (ra data x)).quot (((he.power 3).prod hd).power 2)).scale (by omega)
 have tf:At x (temp data g) (tt (po q x) (tauOrder data x) (sourceOrder data x)-4*po data.e x):=
  ((hs.prod (po_at x _ qn)).quot ((((ga x c).prod (he.power 2)).prod (hd.power 2)).power 2)).scale (by unfold tt;omega)
 have fl:=D₁.fl af tf
 refine ⟨?_,?_,?_,?_,?_⟩
 ·intro h;rw[fee65,if_pos (by omega)]
  have:=fl.a h;omega
 ·intro h;have:=fl.az h;omega
 ·intro h;rw[fee65,if_pos (by omega)]
  have:=fl.s h;omega
 ·intro h;have:=fl.sz h;omega
 intro h u dt da dh dy dr
 have m:po Ndom x=sourceOrder data x:=by
  rw[po,Polynomial.rootMultiplicity_eq_zero (map_locator_at x (hk u)),Nat.cast_zero,dy]
 have r:=ready c qn x (show 0<tauOrder data x by omega) m
 rw[dt,da,dy,dr] at r
 -- The relation for the middle order fixes the order of the Wronskian.
 have θ:po q x=10:=by
  have E:=theta65
  rw[da,dh,dy,dt] at E
  unfold tt at E;omega
 rw[θ] at r
 have C:=r 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
 rw[fee65,if_pos h]
 interval_cases hx:D₁.j
 ·rw[D₁.f0 hx]
  exact le_trans (by decide) (C.logA (D₁.a hx))
 ·rw[D₁.f1 hx]
  exact le_trans (by decide) (C.logT (D₁.s hx) (by decide))
theorem sum65 (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (qn:q≠0):
 (∑ x∈betaPlaceSet data,fee65 D₁ x)≤0:=by
 by_cases h:D₁.j≤1
 ·simp only[fee65,ite_eq_left h]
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
  have a:leadingOrder D x=0:=by
   unfold leadingOrder;rw[miss,Nat.cast_zero];intro y hy;clear * - hy;simp only[betaPlaceSet,Finset.mem_union];tauto
  have r:ROrder data x=0:=by
   unfold ROrder ord;rw[miss,miss];all_goals first|simp|intro y hy;clear * - hy;simp only[betaPlaceSet,Finset.mem_union];tauto
  have y:sourceOrder data x=0:=by
   unfold sourceOrder;rw[miss,Nat.cast_zero];intro y hy;clear * - hy;simp only[betaPlaceSet,Finset.mem_union];tauto
  have qx:po q x=0:=by
   unfold po;rw[miss,Nat.cast_zero];intro y hy;clear * - hy;simp only[betaPlaceSet,Finset.mem_union];tauto
  have af:=(((po_at x _ D.g2_ne_zero).prod (po_at x _ (sn data))).prod (ra data x)).quot
   ((((po_at x _ data.e_ne).power 3).prod (po_at x _ data.d_ne)).power 2)
  have tf:=((po_at x _ (sn data)).prod (po_at x _ qn)).quot
   ((((ga x c).prod ((po_at x _ data.e_ne).power 2)).prod ((po_at x _ data.d_ne).power 2)).power 2)
  have fl:=D₁.fl af tf
  change po (D.gj 2) x=0 at a
  change po data.source x=0 at y
  change po data.d x=0 at empty
  interval_cases eq:D₁.j
  ·have e:=fl.a rfl; omega
  ·have e:=fl.s rfl; omega
 simp[fee65,h]
theorem aggregate65 (F:NativeRootLevel data) (sm:F.j≤1) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0):
 Total65 F.order D₁.j (betaWeight D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (nativeExceptionalTwoSites D).card J.card J₄.card:=by
 obtain ⟨hsa,hsr,hsτ,hsy,hso⟩:=betaPlaceSet_sums data
 let s:=betaPlaceSet data
 have he:8*(data.e.natDegree:ℤ)≤(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear * - this;omega
 refine ⟨(D.gj 2).natDegree,spatialDegree data.R,∑ x∈s,middleOrder D x,∑ x∈s,sourceOrder data x,
  data.source.natDegree,data.e.natDegree,∑ x∈s,max 0 (tauOrder data x-(F.order:ℤ)),∑ x∈s,fee65 D₁ x,
  ⟨middle_sum40 data G M.cap,(beta_scalar_U_bound data G p0 m21).1,hsy,he,derivative_excess_int F,
   Int.natCast_nonneg _,sum65 D₁ c G.qNonzero,beta_infinity48 data G⟩,?_⟩
 intro b w test
 let cost (x:L):ℤ:=b.eval (8*leadingOrder D x+20*ROrder data x-8*tauOrder data x)
   (middleOrder D x) (leadingOrder D x) (sourceOrder data x) (tauOrder data x)
   (max 0 (tauOrder data x-(F.order:ℤ))) (fee65 D₁ x)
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
  by
   have r:=atNode F D₁ c G M i
   have l:level F D₁=5:=by rw[level,if_neg (by omega)]
   simp only[sample,amount,l,show ¬(5:ℕ)≤4 by decide,ite_false] at r
   exact test r (F.order_divides _) (mini65 D₁ c G.qNonzero _ _ (by have:=M.cap i;omega) r.intt)
 have hext (x:L) (hx:x∈ext):w.den*(leadingOrder D x%2)≤cost x:=by
  have hout:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have r:=outside F D₁ c G x hout
  have l:level F D₁=5:=by rw[level,if_neg (by omega)]
  simp only[sample,amount,l,show ¬(5:ℕ)≤4 by decide,ite_false] at r
  have h:=test r (F.order_divides x) (mini65 D₁ c G.qNonzero x 4 (fun _=>hout) r.intt)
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
theorem feeSum64 (F:NativeRootLevel data) (D₁:Lab data g) (hf:4≤F.j) (P:Extension64 D₁)
 (c:g^4=Ndom.coeff 1) (qn:q≠0):
 (∑ x∈betaPlaceSet data,P.fee x)≤0:=by
  apply P.total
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
  have f:=deepFloor F hf c qn P x
  rw[empty] at f
  unfold zz tt po leadingOrder sourceOrder ROrder ord at f
  rw[miss,miss,miss,miss,miss] at f
  ·simp only[Nat.cast_zero,zero_add,sub_zero,mul_zero] at f
   simpa [floor64,root4,root3,root2,root1] using f
  all_goals intro y hy;clear * - hy;simp only[betaPlaceSet,Finset.mem_union];tauto

def deepSample64 {D₁:Lab data g} (P:Extension64 D₁) (x:L) (k:ℕ):Prop:=
 Deep64 k (leadingOrder D x) (ROrder data x) (tauOrder data x)
  (sourceOrder data x) (tt (po q x) (tauOrder data x) (sourceOrder data x)) (P.fee x)
theorem nodeDeep64 (F:NativeRootLevel data) (D₁:Lab data g) (hf:4≤F.j) (P:Extension64 D₁)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (i:I):
 deepSample64 P (nativeDomainEmbedding i) (D.k i):=by
 obtain ⟨liftY,_,_,_,row,hH3,hpole3⟩:=
  native_beta_node_orders_k3 data i ((M.cap i).trans (by decide))
   G.middle G.qNonzero G.pSquare G.qSquare G.rSquare
 have check (ht:0<tauOrder data (nativeDomainEmbedding i)):
   po Ndom (nativeDomainEmbedding i)=sourceOrder data (nativeDomainEmbedding i):=by
  rw[po_node,node_source_mapped,(locator_simple44 i).2,Nat.cast_one]
  rw[node_tau_mapped] at ht
  exact (row.source_order.trans (ite_eq_left ht)).symm

 have s:=atNode F D₁ c G M i
 have rdy:=fun h=>ready c G.qNonzero (nativeDomainEmbedding i) h (check h)
 have b:=deepFloor F hf c G.qNonzero P (nativeDomainEmbedding i)
 unfold sample at s
 unfold deepSample64
 simp only[node_leading_mapped,node_rOrder_mapped,node_tau_mapped,node_source_mapped,po_node] at s rdy b ⊢
 rw[node_middle_mapped D G.middle] at s
 refine P.site s b rdy (node64 G i liftY row) ?_
 intro hk ha hh hu
 exact k2top i hk (M.prim i) (by unfold nodeLeading at ha;clear * - ha;omega) (middle_mult44 i G.middle hh) (u0 i hu)
theorem outDeep64 (F:NativeRootLevel data) (D₁:Lab data g) (hf:4≤F.j) (P:Extension64 D₁)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) (x:L) (out:Outside x):
 deepSample64 P x 4:=by
 obtain ⟨liftY,_,row,hpole⟩:=
  native_beta_exterior_orders_and_poles data G.middle G.qNonzero G.pSquare G.qSquare G.rSquare x out
 have check (ht:0<tauOrder data x):po Ndom x=sourceOrder data x:=by
  rw[po,Polynomial.rootMultiplicity_eq_zero (map_locator_at x out),Nat.cast_zero]
  exact (row.source_unit_at_denominator_root ht).symm

 have s:=outside F D₁ c G x out
 unfold sample at s
 rw[exterior_middle_eq D G.middle x out] at s
 exact P.site s (deepFloor F hf c G.qNonzero P x)
  (fun h=>ready c G.qNonzero x h (check h)) (exterior64 G x liftY row) (by omega)
theorem aggregate64 (F:NativeRootLevel data) (D₁:Lab data g)
 (hf:4≤F.j) (P:Extension64 D₁) (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0):
 Total64 F.order (level F D₁) (betaWeight D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (nativeExceptionalTwoSites D).card J.card J₄.card:=by
 obtain ⟨hsa,hsr,hsτ,hsy,hso⟩:=betaPlaceSet_sums data
 let s:=betaPlaceSet data
 have he:8*(data.e.natDegree:ℤ)≤(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear * - this;omega
 refine ⟨(D.gj 2).natDegree,spatialDegree data.R,∑ x∈s,middleOrder D x,∑ x∈s,sourceOrder data x,
  data.source.natDegree,data.e.natDegree,∑ x∈s,max 0 (tauOrder data x-(F.order:ℤ)),∑ x∈s,P.fee x,
  ⟨middle_sum40 data G M.cap,(beta_scalar_U_bound data G p0 m21).1,hsy,he,derivative_excess_int F,
   Int.natCast_nonneg _,feeSum64 F D₁ hf P c G.qNonzero,beta_infinity48 data G⟩,beta_source_mass64 F,?_⟩
 intro b w test
 let cost (x:L):ℤ:=b.eval (8*leadingOrder D x+20*ROrder data x-8*tauOrder data x)
   (middleOrder D x) (leadingOrder D x) (sourceOrder data x) (tauOrder data x)
   (max 0 (tauOrder data x-(F.order:ℤ))) (P.fee x)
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
  test (atNode F D₁ c G M i) (nodeDeep64 F D₁ hf P c G M i) (F.order_divides _)
 have hext (x:L) (hx:x∈ext):w.den*(leadingOrder D x%2)≤cost x:=by
  have hout:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have h:=test (outside F D₁ c G x hout) (outDeep64 F D₁ hf P c G x hout) (F.order_divides x)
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
theorem aggregate256_65 (F:NativeRootLevel data) (D₁:Lab data g)
 (hf:4≤F.j) (P:Extension64 D₁) (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0) (eight:F.j=8) (last:level F D₁=4):
 Rate.paid eight62 4007354 (betaWeight D) D.n0 D.n1 D.n3
   (denominator (D.gj 2)).natDegree (nativeExceptionalTwoSites D).card J.card J₄.card:=by
 obtain ⟨hsa,hsr,hsτ,hsy,hso⟩:=betaPlaceSet_sums data
 let s:=betaPlaceSet data
 have he:8*(data.e.natDegree:ℤ)≤(data.source.natDegree:ℤ):=by
  have:=data.degree_source
  clear * - this;omega
 have bnd:Bounds (betaWeight D) (D.gj 2).natDegree (spatialDegree data.R)
  (∑ x∈s,middleOrder D x) (∑ x∈s,sourceOrder data x) data.source.natDegree data.e.natDegree
  (∑ x∈s,max 0 (tauOrder data x-(F.order:ℤ))) (∑ x∈s,P.fee x):=
  ⟨middle_sum40 data G M.cap,(beta_scalar_U_bound data G p0 m21).1,hsy,he,derivative_excess_int F,
   Int.natCast_nonneg _,feeSum64 F D₁ hf P c G.qNonzero,beta_infinity48 data G⟩
 have ho:(F.order:ℤ)=256:=by rw[NativeRootLevel.order,eight];rfl
 have test:Check64 price256_65 eight62 F.order (level F D₁):=certmax256 ho last
 let b:=price256_65
 let w:=eight62
 apply paymax256 bnd (by rw[←ho];exact beta_source_mass64 F)
 let cost (x:L):ℤ:=b.eval (8*leadingOrder D x+20*ROrder data x-8*tauOrder data x)
   (middleOrder D x) (leadingOrder D x) (sourceOrder data x) (tauOrder data x)
   (max 0 (tauOrder data x-(F.order:ℤ))) (P.fee x)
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
  test (atNode F D₁ c G M i) (nodeDeep64 F D₁ hf P c G M i) (F.order_divides _)
 have hext (x:L) (hx:x∈ext):w.den*(leadingOrder D x%2)+1250000*sourceOrder data x≤cost x:=by
  have hout:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  have o:=outside F D₁ c G x hout
  unfold sample at o
  rw[last] at o
  have dv:=F.order_divides x
  rw[ho] at dv
  unfold cost
  rw[ho]
  exact ext256_65 o (outDeep64 F D₁ hf P c G x hout) dv
 have exterior:1023≤∑x∈ext,sourceOrder data x:=by
  have eq:(∑x∈s,sourceOrder data x)=(data.source.natDegree:ℤ):=hsy
  rw[←hs_union,Finset.sum_union hdisj,Finset.sum_map] at eq
  linarith only[eq,sourceExterior65 F eight]
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=> hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_mark,sum_mark]
 rw[Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.mul_sum] at hx
 have all:
    (∑ x∈s,w.den*(leadingOrder D x%2))+w.e*(nativeExceptionalTwoSites D).card+1250000*1023≤
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card):=by
  rw[←hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   hp,sum_pen,sum_node D M.cap] at hn
  linarith only[hn,hx,exterior]
 unfold s at all
 rw[←Finset.mul_sum,hso] at all
 simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 exact all
theorem payJoint15 (F:NativeRootLevel data) (D₁:Lab data g)
 (c:g^4=Ndom.coeff 1) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0) (five:F.j=5) (three:level F D₁=3):
 Rate.paid tall 4028856 (betaWeight D) D.n0 D.n1 D.n3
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
 have levelEq:(F.order:ℤ)=32:=by rw[NativeRootLevel.order,five];rfl
 let b:=mix15
 let w:=tall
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
   cost (nativeDomainEmbedding i)+w.node (D.k i)+(w.i*mark J i+w.m*mark J₄ i)+1329701*sourceOrder data (nativeDomainEmbedding i):=
  node15 (atNode F D₁ c G M i) (M.cap i) levelEq (F.order_divides _) three
 have hext (x:L) (hx:x∈ext):w.den*(leadingOrder D x%2)≤cost x:=by
  have hout:Outside x:=fun i hi=>
   (Finset.mem_sdiff.mp hx).2 (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,hi⟩)
  exact outside15 (outside F D₁ c G x hout) levelEq (F.order_divides x) three
 have hn:=Finset.sum_le_sum (s:=(Finset.univ:Finset I)) (fun i _=> hnode i)
 have hx:=Finset.sum_le_sum (s:=ext) hext
 have hp:(∑ i:I,(w.i*mark J i+w.m*mark J₄ i))=w.i*J.card+w.m*J₄.card:=by
  rw[Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,sum_mark,sum_mark]
 have hyMark:(∑ i:I,1329701*sourceOrder data (nativeDomainEmbedding i))=
   1329701*∑ i:I,sourceOrder data (nativeDomainEmbedding i):=by rw[Finset.mul_sum]
 have all:
    (∑ x∈s,w.den*(leadingOrder D x%2))+w.e*(nativeExceptionalTwoSites D).card≤
    (∑ x∈s,cost x)+(w.z*D.n0+w.o*D.n1-w.v*D.n3)+(w.i*J.card+w.m*J₄.card)+
     1329701*(∑ i:I,sourceOrder data (nativeDomainEmbedding i)):=by
  rw[←hs_union,Finset.sum_union hdisj,Finset.sum_union hdisj,Finset.sum_map,Finset.sum_map]
  rw[Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   Finset.sum_add_distrib,hp,hyMark,sum_pen,sum_node D M.cap] at hn
  linarith only[hn,hx]
 unfold s at all
 rw[←Finset.mul_sum,hso] at all
 simp only[cost,Mix.eval,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at all
 rw[hsa,hsr,hsτ] at all
 exact cost15 bnd (jointBound62 F five) all
end
section
section
def other (D:KerD45Data):Prop:=
 274520*1000000≤1000000*betaWeight D+2157363*(D.n0:ℤ)+1078506*(D.n1:ℤ)-
   1072975*(D.n3:ℤ)-131578*((denominator (D.gj 2)).natDegree:ℤ)
private theorem tall_order64 (F:NativeRootLevel data) (h:6≤F.j):(64:ℤ)∣(F.order:ℤ):=by
 have hh:64∣F.order:=by unfold NativeRootLevel.order;exact pow_dvd_pow 2 h
 exact_mod_cast hh
theorem choose (F:NativeRootLevel data) (G:PlaceInputs D p q r) {J J₄:Finset I}
 (M:Marks F J J₄) (p0:S.P0=0) (m21:S.M21≠0) (no:¬other D):
 Second65 (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (nativeExceptionalTwoSites D).card J.card J₄.card ∨
 Rate.paid (low (decide (F.j≤2))) 4004610
   (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (nativeExceptionalTwoSites D).card J.card J₄.card ∨
 (¬F.j≤2 ∧ Rate.paid tall 4028856
   (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (nativeExceptionalTwoSites D).card J.card J₄.card) ∨
 (¬F.j≤2 ∧ Rate.paid eight62 4007354
   (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
    (nativeExceptionalTwoSites D).card J.card J₄.card):=by
 obtain ⟨g,c,_⟩:=data.rootK_form
 obtain ⟨T⟩:=tower (alpha data) (temp data g)
 obtain ⟨A,R,H,Y₀,s,U,C₀,B,b,invoice⟩:=aggregate F T c G M p0 m21
 by_cases sm:F.j≤1
 ·have h:(F.order:ℤ)=1∨(F.order:ℤ)=2:=by
   unfold NativeRootLevel.order
   interval_cases F.j<;>decide
  rw[decide_eq_true (by omega:F.j≤2)]
  rcases paySmall65 (aggregate65 F sm T c G M p0 m21) h (Int.natCast_nonneg _) no with d|d
  ·exact Or.inr (Or.inl d)
  exact Or.inl d
 right
 have cap:level F T≤4:=by rw[level,ite_eq_left (by omega:2≤F.j)];exact T.cap
 by_cases four:F.j=2
 ·left
  have h:(F.order:ℤ)=4:=by rw[NativeRootLevel.order,four];rfl
  rw[decide_eq_true (by omega:F.j≤2)]
  by_cases active:level F T≤2
  ·apply False.elim
   apply no
   have pay:Rate.paid cross 4188805 (betaWeight D) D.n0 D.n1 D.n3 (denominator (D.gj 2)).natDegree
      (nativeExceptionalTwoSites D).card J.card J₄.card:=by
    rcases b.alt with h0|h1
    ·by_cases ll:level F T=0
     ·exact pay9a b invoice h ll h0
     exact pay9b b invoice h (by omega) h0
    by_cases ll:level F T=0
    ·exact pay10 b invoice h ll h1
    exact pay10b b invoice h (by omega) h1
   clear * - pay
   unfold other
   simp only[Rate.paid,cross] at pay
   omega
  rcases b.alt with h0|h1
  ·exact pay0 b invoice h (by omega) h0
  exact pay1 b invoice h (by omega) h1
 have notSmall:¬F.j≤2:=by omega
 have div8:(8:ℤ)∣(F.order:ℤ):=by
  have dd:8∣F.order:=by unfold NativeRootLevel.order;exact pow_dvd_pow 2 (by omega:3≤F.j)
  exact_mod_cast dd
 by_cases z:level F T=0
 ·exact Or.inr (Or.inl ⟨notSmall,payu0x8hi b invoice div8 z⟩)
 by_cases one:level F T=1
 ·exact Or.inr (Or.inl ⟨notSmall,payu1x8hi b invoice div8 one⟩)
 by_cases two:level F T=2
 ·exact Or.inr (Or.inl ⟨notSmall,payu2x8hi b invoice div8 two⟩)
 by_cases eight:F.j=3
 ·have h:(F.order:ℤ)=8:=by rw[NativeRootLevel.order,eight];rfl
  exact Or.inr (Or.inl ⟨notSmall,payhigh8L34 b invoice h (by omega)⟩)
 by_cases lev:F.j=4
 ·have h:(F.order:ℤ)=16:=by rw[NativeRootLevel.order,lev];rfl
  exact Or.inr (Or.inl ⟨notSmall,payhigh16L34 b invoice h (by omega)⟩)
 by_cases u:level F T=3
 ·by_cases five:F.j=5
  ·exact Or.inr (Or.inl ⟨notSmall,payJoint15 F T c G M p0 m21 five u⟩)
  exact Or.inr (Or.inl ⟨notSmall,payu3x64hi b invoice (tall_order64 F (by omega)) u⟩)
 have fourL:level F T=4:=by omega
 by_cases five:F.j=5
 ·have h:(F.order:ℤ)=32:=by rw[NativeRootLevel.order,five];rfl
  exact Or.inr (Or.inl ⟨notSmall,payhigh32L4 b invoice h fourL⟩)
 by_cases six:F.j=6
 ·have h:(F.order:ℤ)=64:=by rw[NativeRootLevel.order,six];rfl
  exact Or.inr (Or.inl ⟨notSmall,payhigh64L4 b invoice h fourL⟩)
 have last:T.j=4:=(label F T cap).2.symm.trans fourL
 obtain ⟨P⟩:=extend64 T last
 obtain ⟨A',R',H',Y',S',U',C',B',b',extra,invoice'⟩:=aggregate64 F T (by omega) P c G M p0 m21
 by_cases seven:F.j=7
 ·have h:(F.order:ℤ)=128:=by rw[NativeRootLevel.order,seven];rfl
  exact Or.inr (Or.inl ⟨notSmall,paymax128 b' extra invoice' h fourL⟩)
 by_cases eight':F.j=8
 ·have h:(F.order:ℤ)=256:=by rw[NativeRootLevel.order,eight'];rfl
  exact Or.inr (Or.inr ⟨notSmall,aggregate256_65 F T (by omega) P c G M p0 m21 eight' fourL⟩)
 have dd:512∣F.order:=by unfold NativeRootLevel.order;exact pow_dvd_pow 2 (by omega:9≤F.j)
 have big:512≤F.order:=Nat.le_of_dvd (by unfold NativeRootLevel.order;positivity) dd
 left
 rw[decide_eq_false notSmall]
 exact paymax512 b' extra invoice' (by exact_mod_cast dd) (by exact_mod_cast big) fourL
end
