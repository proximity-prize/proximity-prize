import ProximityPrize.SubmissionLower.LegacyPart162
import Mathlib.Algebra.Order.Sub.Prod
import ArkLib.Data.MvPolynomial.WeightAtMost
import ArkLib.ToMathlib.Polynomial.HasseTaylor.Shift
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineDegree
import ArkLib.ToMathlib.RingTheory.MvPolynomial.CoefficientEvaluation
import Mathlib.Algebra.EuclideanDomain.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.Tactic.ClearExcept
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsSepClosed
import Mathlib.FieldTheory.Minpoly.IsConjRoot
set_option linter.all false

set_option Elab.async false

private theorem Kq{p:Prop}(h:p:=by decide+kernel):p:=h
private theorem Dp{p:Prop}(h:p:=by decide):p:=h
set_option autoImplicit false
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_R6960HelperSourceArithmetic
section Merged_UpperBranch8
set_option autoImplicit true
section
set_option autoImplicit false
namespace P1_7_8_3
noncomputable section
open P1 (K I node)
open K1_14 (FX Equation Seeds atX graphEval seedEmbedding)
open K1_14_6_1 (Dx)
open Polynomial (eval₂RingHom)
abbrev JetRing:=Polynomial Equation
instance jetCommRing:CommRing JetRing:= @AddMonoidAlgebra.commRing Equation ℕ inferInstance _
open scoped BigOperators
end
end P1_7_8_3
end
end Merged_UpperBranch8
section Merged_UpperBranch4
set_option autoImplicit true
section
namespace P1_7_4
noncomputable section
open Polynomial
open P1 (K p)
open P1_7 (Stage)
open K1_14 (Shape Jet Seeds FX Banks atX jetAt seedHasse graphEval)
open K1_14_2 (Ambient ODE OnJet)
open K1_14_2_2 (Active Fits FixedPart ODECaps fixedOn mass sectionDegree weight dot)
open K1_14_2_2_4 (pairCap residualShape highCap highScale)
open scoped BigOperators Classical
abbrev Mass:=Fin 4→ℚ
def massQ(S:Finset (Ideal Ambient)):Mass:=fun k=>mass S k
def dotQ(a c:Mass):ℚ:= ∑k,a k*c k
def pairMinSeed(s t:Shape):ℕ:=min s.U t.U
def pairMinOrdinate(s t:Shape):ℕ:=min s.B t.B
def sharedBound(s t:Shape)(x z r m:ℕ)(square:Bool)(k:Fin 4):ℚ:=
 let n:=m+1-r
 let d:=if square || (k == 3) then n^2 else n
 (highCap x z k:ℚ)/highScale r k +
  (pairCap (residualShape s x z) (residualShape t x z) k:ℚ)/d
def cornerBound(s t:Shape)(r m:ℕ)(square:Bool)(k:Fin 4):ℚ:=
 let xs:=[0,pairMinSeed s t]
 let zMax:=pairMinOrdinate s t
 let zs:=[0,zMax,min zMax (s.B-s.J),min zMax (t.B-t.J)]
 (xs.flatMap fun x=>zs.map fun z=>sharedBound s t x z r m square k).foldl max 0
def pairedCap(s t:Shape)(reserve:ℕ)(square:Bool):Mass:=
 fun k=>
  let m:=reserve+1
  (List.range m).foldl
   (fun a r=>min a (cornerBound s t (r+1) m square k))
   (cornerBound s t 1 m square k)
def PairedMass:Prop:=
 ∀(s t:Shape) (r:ℕ) (square:Bool) (P Q:Jet),
  0<r→ r<p→s.B<p→t.B<p→s.U<p→t.U<p →
  s.J≤ s.B→t.J≤t.B→ P≠0→Q≠0 →
  K1_14_3.RowCaps P s→K1_14_3.RowCaps Q t→K1_14_3.NoMovingCommon P Q →
  ∀(A:FixedPart P s) (B:FixedPart Q t) (S:Finset (Ideal Ambient)),
  (square=true→ ∀I∈S,K1_14_2_2.dual I) →
  (∀I∈S,Active I∧K1_14_2_2R.chainCompatible P Q I ∧
   ¬ fixedOn A.equation I∧ ¬ fixedOn B.equation I ∧
   K1_14_2_2.orderOn I P (r+1)∧K1_14_2_2.orderOn I Q (r+1)) →
  ∀k,massQ S k≤pairedCap s t r square k
def degreeVector(s:Shape):Fin 3→ℕ:= ![s.B,s.J,s.U]
def introWeight(s:Shape)(k:Fin 4):Fin 3→ℕ:=
 ![![s.J,s.B-s.J,0], ![0,s.U,s.J], ![s.U,0,s.B], ![0,0,s.U]] k
def introJump(cap old:Fin 3→ℕ)(s:Shape)(k:Fin 4):ℕ:=
 ∑j,(max (old j) (introWeight s k j)-old j)*cap j
def envelope(s:Stage):Shape:=
 let a:=s.free.shape
 let b:=s.moving.shape
 let j:=max a.J b.J
 ⟨0,max (a.B-a.J) (b.B-b.J)+j,j,max a.U b.U⟩
def running(v:ℕ→Mass):ℕ→Mass
 | 0=>fun _=>0
 | i+1=>fun k=>max (running v i k) (v i k)
def weightedBill(n:ℕ)(v:ℕ→Mass)(hist:ℕ→Mass):ℚ:=
 ∑i∈Finset.range n,dotQ (fun k=>running v (i+1) k-running v i k) (hist i)
structure ODEGuard(B J:ℕ):Prop where
 bmin:2≤B
 jpos:0<J
 jb:J≤B
 small:B<p
end
end P1_7_4
end
section
set_option backward.isDefEq.respectTransparency false
section
set_option maxHeartbeats 900000
namespace P1_7_4
noncomputable section
open K1_14_2 (Ambient)
open K1_14_2_2 (mass)
open scoped BigOperators Classical
theorem massQ_mono{S T:Finset (Ideal Ambient)}(h:S⊆T)(k:Fin 4):
  massQ S k≤ massQ T k:=by
 exact(Nat.cast_le (α:=ℚ)).mpr (K1_14_2_2.mass_mono h k)
theorem massQ_nonneg(S:Finset (Ideal Ambient))(k:Fin 4):0≤ massQ S k:=
 Nat.cast_nonneg _
theorem massQ_split{S T:Finset (Ideal Ambient)}(h:T⊆S)(k:Fin 4):
  massQ (S \ T) k+massQ T k=massQ S k:=by
 unfold massQ
 exact_mod_cast (Finset.sum_sdiff h:
  mass (S \ T) k+mass T k=mass S k)
theorem dotQ_nonneg{v c:Mass}(hv:∀k,0≤v k)(hc:∀k,0≤c k):
  0≤dotQ v c:=
 Finset.sum_nonneg fun k _=>mul_nonneg (hv k) (hc k)
theorem dotQ_mono_mass{v c d:Mass}(hv:∀k,0≤v k)(h:∀k,c k≤d k):
  dotQ v c≤dotQ v d:=
 Finset.sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (h k) (hv k)
theorem dotQ_mono_weight{v w c:Mass}(hc:∀k,0≤c k)(h:∀k,v k≤w k):
  dotQ v c≤dotQ w c:=
 Finset.sum_le_sum fun k _=>mul_le_mul_of_nonneg_right (h k) (hc k)
theorem dotQ_scale_add(a h:ℚ)(v w x:Mass):
  a*dotQ v x+h*dotQ w x=dotQ (fun k=>a*v k+h*w k) x:=by
 simp only[dotQ,Finset.mul_sum, ←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro k _
 ring
private theorem running_nonneg(v:ℕ→Mass)(i:ℕ)(k:Fin 4):
  0≤running v i k:=by
 induction i with
 | zero=>exact le_rfl
 | succ i ih=>exact ih.trans (le_max_left _ _)
private theorem jump_nonneg(v:ℕ→Mass)(i:ℕ)(k:Fin 4):
  0≤running v (i+1) k-running v i k:=
 sub_nonneg.mpr (le_max_left _ _)
private theorem running_succ_dot(v:ℕ→Mass)(i:ℕ)(c:Mass):
  dotQ (running v (i+1)) c=dotQ (running v i) c +
   dotQ (fun k=>running v (i+1) k-running v i k) c:=by
 unfold dotQ
 rw[←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro k _
 ring
private theorem pay_one(v:ℕ→Mass)(hist:ℕ→Mass)(i:ℕ)
  {S T U:Finset (Ideal Ambient)}(hT:T⊆S)(hU:U⊆S \ T)
  (hcap:∀k,massQ S k≤hist i k):
  dotQ (v i) (massQ U)+dotQ (running v (i+1)) (massQ T) ≤
   dotQ (running v i) (massQ S) +
    dotQ (fun k=>running v (i+1) k-running v i k) (hist i):=by
 have hleft:dotQ (v i) (massQ U)≤dotQ (running v (i+1)) (massQ (S \ T)):=
  (dotQ_mono_weight (massQ_nonneg U) (fun k=>le_max_right _ _)).trans
   (dotQ_mono_mass (running_nonneg v (i+1)) (massQ_mono hU))
 have hsplit:
   dotQ (running v (i+1)) (massQ (S \ T))+dotQ (running v (i+1)) (massQ T) =
    dotQ (running v (i+1)) (massQ S):=by
  unfold dotQ
  rw[←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _=>by rw[←mul_add,massQ_split hT]
 calc
  _≤_:=add_le_add hleft le_rfl
  _=_:=hsplit
  _=_:=running_succ_dot v i _
  _≤_:=add_le_add le_rfl (dotQ_mono_mass (jump_nonneg v i) hcap)
theorem bill_bound_with_final(n:ℕ)(v hist:ℕ→Mass)
  (live lost:ℕ→Finset (Ideal Ambient))
  (next:∀i<n,live (i+1)⊆live i)
  (fail:∀i<n,lost i⊆live i \ live (i+1))
  (cap:∀i<n, ∀k,massQ (live i) k≤hist i k):
  (∑i∈Finset.range n,dotQ (v i) (massQ (lost i))) +
   dotQ (running v n) (massQ (live n))≤weightedBill n v hist:=by
 induction n with
 | zero=>simp[running,dotQ,weightedBill]
 | succ n ih=>
  have old:=ih (fun i hi=>next i (by omega)) (fun i hi=>fail i (by omega))
   (fun i hi=>cap i (by omega))
  have step:=pay_one v hist n (next n (by omega)) (fail n (by omega)) (cap n (by omega))
  unfold weightedBill at old ⊢
  rw[Finset.sum_range_succ,Finset.sum_range_succ]
  linarith
theorem final_credit_nonneg(n:ℕ)(v:ℕ→Mass)(S:Finset (Ideal Ambient)):
  0≤dotQ (running v n) (massQ S):=
 dotQ_nonneg (running_nonneg v n) (massQ_nonneg S)
theorem bill_bound(n:ℕ)(v hist:ℕ→Mass)
  (live lost:ℕ→Finset (Ideal Ambient))
  (next:∀i<n,live (i+1)⊆live i)
  (fail:∀i<n,lost i⊆live i \ live (i+1))
  (cap:∀i<n, ∀k,massQ (live i) k≤hist i k):
  (∑i∈Finset.range n,dotQ (v i) (massQ (lost i)))≤weightedBill n v hist:=by
 have h:=bill_bound_with_final n v hist live lost next fail cap
 exact(le_add_of_nonneg_right (dotQ_nonneg (running_nonneg v n) (massQ_nonneg _))).trans h
end
end P1_7_4
end
section
set_option maxSynthPendingDepth 10
namespace P1_7_4
noncomputable section
open Polynomial
open P1 (K p)
open P1_7 (Stage)
open K1_14 (Shape Banks Jet Equation jetAt seedHasse seedEmbedding)
open K1_14_2 (Ambient OnJet jetMarkHom toJet eval_toJet CoordinateRing SeedField JetSeedSection JetYSection ODE)
open K1_14_2_2 (Active dual orderOn FixedPart ODECaps fixedOn RowCaps CutCover sectionDegree weight dot joinCuts joinCuts_cost sum_dot emptyCut mass)
open K1_14_2_2_3
open K1_14_2_2_7
open K1_14_2_2_3 (specialize_shiftedWord shift_word)
open K1_14_2_2_7 (seed_value_eq)
open K1_14_2_2_5 (parent_caps)
open scoped BigOperators Classical
theorem rank_equation(S:Finset (Ideal Ambient))
  (hS:∀I∈S,Active I∧ ¬ dual I){B J:ℕ}
  (hord:mass S 1≤J)(hmix:mass S 2≤B):
  ∃G:ODE,ODECaps G B J∧ ∀I∈S,fixedOn G I:=by
 have hchoose (I:Ideal Ambient):
   ∃G:ODE,I∈S→ODECaps G (sectionDegree I 2) (sectionDegree I 1)∧fixedOn G I:=by
  by_cases hI:I∈S
  · obtain⟨G,hg⟩:=parent_caps K1_14_2_2_5_1.proof K1_14_2_2_5_2.proof
     (hS I hI).1 (hS I hI).2
    exact⟨G,fun _=>hg⟩
  · exact⟨1,fun h=>(hI h).elim⟩
 choose G hG using hchoose
 have hp:=K1_14_2_2_5.product_caps S G (fun I=>sectionDegree I 2)
  (fun I=>sectionDegree I 1) (fun I hI=>(hG I hI).1)
 exact⟨∏I∈S,G I,⟨hp.1,hp.2.1.trans hord,fun j i h=>(hp.2.2 j i h).trans hmix⟩,
  fun I hI=>K1_14_2_2_5.product_fixedOn hI G (hG I hI).2⟩
end
end P1_7_4
end
section
set_option maxSynthPendingDepth 12
set_option maxHeartbeats 1500000
namespace P1_7_4
noncomputable section
open Polynomial
open P1 (K p)
open K1_14 (Jet Banks seedHasse jetAt atX graphEval)
open K1_14_2 (Ambient ODE fixedAt)
open K1_14_2_2 (FixedPart ODECaps fixedOn dual)
open K1_14_3 (SeedCover Surface RowCaps NoMovingCommon)
open P0_10R.Bridge (surfaceOf parent_of_dual)
open scoped BigOperators Classical
def c2:Prop:=PairedMass
end
end P1_7_4
end
section
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 1000000
namespace P1_7_4_2
noncomputable section
open P1 (p)
open P1_7_4 (massQ sharedBound)
open K1_14 (Jet Shape)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 K1_14_2_2_4 Polynomial
open scoped Classical
open K1_14_2_2_4 (cancel_fixed)
open K1_14_2_2_4_1 (factor_caps)
private theorem cancellation:K1_14_2_2_4.c3:=
 K1_14_2_2_4_3.of_children K1_14_2_2_4_3_1.proof K1_14_2_2_4_3_2.proof
theorem sections:K1_14_2_2_4.c5:=
 K1_14_2_2_4_5.of_children K1_14_2_2_4_5_1.proof K1_14_2_2_4_5_2.proof
  K1_14_2_2_4_5_3.proof K1_14_2_2_4_5_4.proof K1_14_2_2_4_5_5.proof
private theorem scaled_le_div{d m c:ℕ}(hd:0<d)(h:d*m≤c):
  (m:ℚ)≤(c:ℚ)/(d:ℚ):=by
 apply(le_div_iff₀ (by exact_mod_cast hd:(0:ℚ)<(d:ℚ))).mpr
 rw[mul_comm]
 exact_mod_cast h
private theorem paired_stage{s t:Shape}{P Q:Jet}{A:FixedPart P s}{B:FixedPart Q t}
  (G:P0_10R_2.SharedGcd A B)(S:Finset (Ideal Ambient))(square:Bool)
  (m r:ℕ)(k:Fin 4)(hr:0<r)(hrm:r≤ m)
  (hx:seedDegree G.ordinary<p)(hz:G.ordinary.natDegree<p)
  (hdual:square=true→ ∀I∈S,dual I)
  (hpass:∀I∈S,Active I∧K1_14_2_2R.chainCompatible P Q I ∧
   ¬ fixedOn A.equation I∧ ¬ fixedOn B.equation I∧orderOn I P m∧orderOn I Q m):
  massQ S k≤ sharedBound s t (seedDegree G.ordinary) G.ordinary.natDegree r m square k:=by
 let x:=seedDegree G.ordinary
 let z:=G.ordinary.natDegree
 let n:=m+1-r
 let d:=if square || (k == 3) then n^2 else n
 have hn:0<n:=by dsimp[n];omega
 have hd:0<d:=by
  unfold d
  split
  · exact Nat.pow_pos hn
  · exact hn
 have hg:0<highScale r k:=by
  fin_cases k<;>first | exact hr | exact Nat.pow_pos hr
 have hh:highScale r k*mass (S.filter (HighOn G.ordinary r)) k≤highCap x z k:=by
  apply K1_14_2_2R.high_graph_mass K1_14_2_2_4_4.proof sections G.ordinary P Q
   _ r G.ordinary_ne hz hr
  · refine⟨fixedIncl A.equation*G.left,G.left_factor.trans ?_⟩
    ring
  · refine⟨fixedIncl B.equation*G.right,G.right_factor.trans ?_⟩
    ring
  intro I hI
  obtain⟨hm,hf⟩:=Finset.mem_filter.mp hI
  exact⟨(hpass I hm).1,(hpass I hm).2.1,hf⟩
 have hl:d*mass (S.filter fun I=> ¬ HighOn G.ordinary r I) k ≤
   pairCap (residualShape s x z) (residualShape t x z) k:=by
  apply sections G.left G.right _ _ _ k d G.left_ne G.right_ne G.relativelyPrime
   (min_le_right _ _) (min_le_right _ _) G.left_caps G.right_caps hd
  intro I hI
  obtain⟨hm,hf⟩:=Finset.mem_filter.mp hI
  obtain⟨ha,_,hA,hB,hP,hQ⟩:=hpass I hm
  rw[G.left_factor] at hP
  rw[G.right_factor] at hQ
  have hlP:=cancellation G.ordinary G.left I m r G.ordinary_ne hx hz ha hr hrm hf
   (cancel_fixed ha.prime _ _ m hA hP)
  have hlQ:=cancellation G.ordinary G.right I m r G.ordinary_ne hx hz ha hr hrm hf
   (cancel_fixed ha.prime _ _ m hB hQ)
  have hlen:=K1_14_2_2_4_4.proof G.left G.right I ha n hn hlP hlQ
  refine⟨ha,fun hdegree=> ?_⟩
  by_cases hIdual:dual I
  · rw[ite_eq_left hIdual] at hlen
    apply le_trans _ hlen
    apply Nat.cast_le.mpr
    unfold d
    split
    · exact le_rfl
    · simpa only[pow_two,mul_one] using Nat.mul_le_mul_left n (show 1≤n by omega)
  · have hs:square=false:=Bool.eq_false_iff.mpr fun he=>hIdual (hdual he I hm)
    have hk:k≠3:=fun he=>hIdual (show 0<sectionDegree I 3 by
     rw[←he]
     exact Nat.pos_of_ne_zero hdegree)
    simpa[d,hs,hk,hIdual] using hlen
 have hadd:mass (S.filter (HighOn G.ordinary r)) k +
   mass (S.filter fun I=> ¬ HighOn G.ordinary r I) k=mass S k:=
  Finset.sum_filter_add_sum_filter_not _ _ _
 change (mass S k:ℚ)≤(highCap x z k:ℚ)/highScale r k +
  (pairCap (residualShape s x z) (residualShape t x z) k:ℚ)/d
 rw[←hadd,Nat.cast_add]
 exact add_le_add (scaled_le_div hg hh) (scaled_le_div hd hl)
theorem paired_thresholds(s t:Shape)(m:ℕ)(square:Bool)(P Q:Jet)
  (hsB:s.B<p)(hsU:s.U<p)(hP:P≠0)(hQ:Q≠0)
  (hPs:RowCaps P s)(hQt:RowCaps Q t)(hno:K1_14_3.NoMovingCommon P Q)
  (A:FixedPart P s)(B:FixedPart Q t)(S:Finset (Ideal Ambient))
  (hdual:square=true→ ∀I∈S,dual I)
  (hpass:∀I∈S,Active I∧K1_14_2_2R.chainCompatible P Q I ∧
   ¬ fixedOn A.equation I∧ ¬ fixedOn B.equation I∧orderOn I P m∧orderOn I Q m):
  ∃x≤P1_7_4.pairMinSeed s t, ∃z≤P1_7_4.pairMinOrdinate s t,
   ∀r,0<r→ r≤ m→ ∀k,massQ S k≤ sharedBound s t x z r m square k:=by
 obtain⟨G⟩:=P0_10R_2.sharedGcd A B hP hQ hPs hQt hno
 obtain⟨hU,hB,_⟩:=factor_caps hQ G.ordinary_ne hQt G.right_factor
 refine⟨seedDegree G.ordinary,le_min G.seed_le hU,G.ordinary.natDegree,
  le_min G.ordinate_le hB, ?_⟩
 intro r hr hrm k
 exact paired_stage G S square m r k hr hrm (G.seed_le.trans_lt hsU)
  (G.ordinate_le.trans_lt hsB) hdual hpass
end
end P1_7_4_2
end
end
section
set_option maxHeartbeats 1000000
namespace P1_7_4_2
noncomputable section
open P1_7_4 (pairMinSeed pairMinOrdinate cornerBound sharedBound)
open K1_14 (Shape)
open K1_14_2_2_4 (highCap highScale pairCap residualShape)
private theorem at_endpoints{F:ℕ→ℚ}{l x u:ℕ}{a b c M:ℚ}
  (hl:l≤x)(hu:x≤u)(ha:0≤a)
  (hF:∀y,l≤y→y≤u→F y=a*(y:ℚ)^2+b*(y:ℚ)+c)
  (hL:F l≤M)(hU:F u≤M):F x≤M:=by
 have hl':(l:ℚ)≤x:=by exact_mod_cast hl
 have hu':(x:ℚ)≤u:=by exact_mod_cast hu
 have hchord:=mul_nonneg ha (mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr hu'))
 rw[hF x hl hu]
 rw[hF l le_rfl (hl.trans hu)] at hL
 rw[hF u (hl.trans hu) le_rfl] at hU
 by_cases hs:0≤a*((l:ℚ)+u)+b
 · have h:=mul_nonneg hs (sub_nonneg.mpr hu')
   linarith only[hU,hchord,h]
 · have h:=mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) (sub_nonneg.mpr hl')
   linarith only[hL,hchord,h]
private def sectionBound(s t:Shape)(a b:ℚ)(k:Fin 4)(x z:ℕ):ℚ:=
 a*(highCap x z k:ℚ)+b*(pairCap (residualShape s x z) (residualShape t x z) k:ℚ)
private theorem cast_trapezoid(B C J E:ℕ)(hJ:J≤B):
  ((B*E+C*J-J*E:ℕ):ℚ) =
   (B:ℚ)*E+(C:ℚ)*J-(J:ℚ)*E:=by
 have h:=(Nat.mul_le_mul_right E hJ).trans (Nat.le_add_right (B*E) (C*J))
 simp only[Nat.cast_sub h,Nat.cast_add,Nat.cast_mul]
private theorem seed_endpoints(s t:Shape){a b M:ℚ}(hb:0≤b)
  {x z:ℕ}(hz:z≤pairMinOrdinate s t)(hsJ:s.J≤ s.B)(htJ:t.J≤t.B)
  (h0:sectionBound s t a b 0 0 0≤M)
  (hZ:sectionBound s t a b 0 0 (pairMinOrdinate s t)≤M)
  (hC:sectionBound s t a b 0 0 (min (s.B-s.J) (t.B-t.J))≤M):
  sectionBound s t a b 0 x z≤M:=by
 let C:=min (s.B-s.J) (t.B-t.J)
 let limit:=pairMinOrdinate s t
 let F (y:ℕ):=sectionBound s t a b 0 0 y
 have hcS:C≤ s.B-s.J:=min_le_left _ _
 have hcT:C≤t.B-t.J:=min_le_right _ _
 change F z≤M
 by_cases hlow:z≤C
 · refine at_endpoints (F:=F) (l:=0) (u:=C) (a:=0)
    (b:=a-b*((s.J:ℚ)+t.J))
    (c:=b*((s.B:ℚ)*t.J+(t.B:ℚ)*s.J-(s.J:ℚ)*t.J))
    (Nat.zero_le z) hlow le_rfl ?_ h0 hC
   intro y _ hy
   have hsj:s.J≤ s.B-y:=by omega
   have htj:t.J≤t.B-y:=by omega
   change a*(y:ℚ)+b*(((s.B-y)*min t.J (t.B-y) +
    (t.B-y)*min s.J (s.B-y)-min s.J (s.B-y)*min t.J (t.B-y):ℕ):ℚ)=_
   rw[min_eq_left hsj,min_eq_left htj,cast_trapezoid _ _ _ _ hsj,
    Nat.cast_sub (show y≤ s.B by omega),Nat.cast_sub (show y≤t.B by omega)]
   ring
 · refine at_endpoints (F:=F) (l:=C) (u:=limit) (a:=b)
    (b:=a-b*((s.B:ℚ)+t.B)) (c:=b*(s.B:ℚ)*t.B)
    (by omega) hz hb ?_ hC hZ
   intro y hy hyZ
   have hyS:=hyZ.trans (min_le_left s.B t.B)
   have hyT:=hyZ.trans (min_le_right s.B t.B)
   change a*(y:ℚ)+b*(((s.B-y)*min t.J (t.B-y) +
    (t.B-y)*min s.J (s.B-y)-min s.J (s.B-y)*min t.J (t.B-y):ℕ):ℚ)=_
   rw[cast_trapezoid _ _ _ _ (min_le_right _ _)]
   rcases min_choice (s.B-s.J) (t.B-t.J) with hc | hc
   · have hj:s.B-y≤ s.J:=by change min (s.B-s.J) (t.B-t.J)≤y at hy;omega
     rw[min_eq_right hj,Nat.cast_sub hyS,Nat.cast_sub hyT]
     ring
   · have hj:t.B-y≤t.J:=by change min (s.B-s.J) (t.B-t.J)≤y at hy;omega
     rw[min_eq_right hj,Nat.cast_sub hyS,Nat.cast_sub hyT]
     ring
private theorem ordinate_endpoints(s t:Shape){a b M:ℚ}(hb:0≤b)
  {x z:ℕ}(hx:x≤pairMinSeed s t)(hsJ:s.J≤ s.B)(htJ:t.J≤t.B)
  (h0:sectionBound s t a b 1 0 0≤M)
  (hX:sectionBound s t a b 1 (pairMinSeed s t) 0≤M):
  sectionBound s t a b 1 x z≤M:=by
 have hmono:sectionBound s t a b 1 x z≤ sectionBound s t a b 1 x 0:=by
  change a*(x:ℚ)+b*(((s.U-x)*min t.J (t.B-z) +
   (t.U-x)*min s.J (s.B-z):ℕ):ℚ)≤a*(x:ℚ) +
   b*(((s.U-x)*min t.J (t.B-0)+(t.U-x)*min s.J (s.B-0):ℕ):ℚ)
  simp only[Nat.sub_zero,min_eq_left hsJ,min_eq_left htJ]
  apply add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hb)
  exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_left _ _))
   (Nat.mul_le_mul_left _ (min_le_left _ _))
 apply hmono.trans
 refine at_endpoints (F:=fun y=>sectionBound s t a b 1 y 0)
  (l:=0) (u:=pairMinSeed s t) (a:=0)
  (b:=a-b*((t.J:ℚ)+s.J)) (c:=b*((s.U:ℚ)*t.J+(t.U:ℚ)*s.J))
  (Nat.zero_le x) hx le_rfl ?_ h0 hX
 intro y _ hy
 change a*(y:ℚ)+b*(((s.U-y)*min t.J (t.B-0) +
  (t.U-y)*min s.J (s.B-0):ℕ):ℚ)=_
 simp only[Nat.sub_zero,min_eq_left hsJ,min_eq_left htJ,Nat.cast_add,Nat.cast_mul,
  Nat.cast_sub (hy.trans (min_le_left s.U t.U)),
  Nat.cast_sub (hy.trans (min_le_right s.U t.U))]
 ring
private theorem mixed_endpoints(s t:Shape){a b M:ℚ}{x z:ℕ}
  (hx:x≤pairMinSeed s t)(hz:z≤pairMinOrdinate s t)
  (hC:∀y,(y=0∨y=pairMinSeed s t)→ ∀w,
   (w=0∨w=pairMinOrdinate s t)→sectionBound s t a b 2 y w≤M):
  sectionBound s t a b 2 x z≤M:=by
 have hform (y w:ℕ) (hy:y≤pairMinSeed s t) (hw:w≤pairMinOrdinate s t):
   sectionBound s t a b 2 y w =
    a*(2*(y:ℚ)*(w:ℚ)) +
     b*(((s.U:ℚ)-y)*((t.B:ℚ)-w)+((t.U:ℚ)-y)*((s.B:ℚ)-w)):=by
  change a*((2*y*w:ℕ):ℚ) +
   b*(((s.U-y)*(t.B-w)+(t.U-y)*(s.B-w):ℕ):ℚ)=_
  simp only[Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,
   Nat.cast_sub (hy.trans (min_le_left s.U t.U)),
   Nat.cast_sub (hy.trans (min_le_right s.U t.U)),
   Nat.cast_sub (hw.trans (min_le_left s.B t.B)),
   Nat.cast_sub (hw.trans (min_le_right s.B t.B))]
 have hxCorner (y:ℕ) (hy:y=0∨y=pairMinSeed s t):
   sectionBound s t a b 2 y z≤M:=by
  have hy':y≤pairMinSeed s t:=hy.elim (fun h=>h ▸ Nat.zero_le _) (fun h=>h ▸ le_rfl)
  refine at_endpoints (F:=sectionBound s t a b 2 y)
   (l:=0) (u:=pairMinOrdinate s t) (a:=0)
   (b:=2*a*y-b*(((s.U:ℚ)-y)+((t.U:ℚ)-y)))
   (c:=b*(((s.U:ℚ)-y)*t.B+((t.U:ℚ)-y)*s.B))
   (Nat.zero_le z) hz le_rfl ?_ (hC y hy 0 (Or.inl rfl)) (hC y hy _ (Or.inr rfl))
  intro w _ hw
  rw[hform y w hy' hw]
  ring
 refine at_endpoints (F:=fun y=>sectionBound s t a b 2 y z)
  (l:=0) (u:=pairMinSeed s t) (a:=0)
  (b:=2*a*z-b*(((t.B:ℚ)-z)+((s.B:ℚ)-z)))
  (c:=b*((s.U:ℚ)*((t.B:ℚ)-z)+(t.U:ℚ)*((s.B:ℚ)-z)))
  (Nat.zero_le x) hx le_rfl ?_ (hxCorner 0 (Or.inl rfl)) (hxCorner _ (Or.inr rfl))
 intro y _ hy
 rw[hform y z hy hz]
 ring
private theorem jet_endpoints(s t:Shape){a b M:ℚ}(ha:0≤a)(hb:0≤b)
  {x z:ℕ}(hx:x≤pairMinSeed s t)
  (h0:sectionBound s t a b 3 0 0≤M)
  (hX:sectionBound s t a b 3 (pairMinSeed s t) 0≤M):
  sectionBound s t a b 3 x z≤M:=by
 change sectionBound s t a b 3 x 0≤M
 refine at_endpoints (F:=fun y=>sectionBound s t a b 3 y 0)
  (l:=0) (u:=pairMinSeed s t) (a:=a+b)
  (b:= -b*((s.U:ℚ)+t.U)) (c:=b*(s.U:ℚ)*t.U)
  (Nat.zero_le x) hx (add_nonneg ha hb) ?_ h0 hX
 intro y _ hy
 change a*((y*y:ℕ):ℚ)+b*(((s.U-y)*(t.U-y):ℕ):ℚ)=_
 simp only[Nat.cast_mul,Nat.cast_sub (hy.trans (min_le_left s.U t.U)),
  Nat.cast_sub (hy.trans (min_le_right s.U t.U))]
 ring
private theorem foldMax_ge{w:ℚ}(L:List ℚ)(init:ℚ)
  (h:w≤ init∨w∈L):w≤L.foldl max init:=by
 induction L generalizing init with
 | nil=>exact h.resolve_right List.not_mem_nil
 | cons v L ih=>
  apply ih
  rcases h with h | h
  · exact Or.inl (h.trans (le_max_left _ _))
  · rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl (le_max_right _ _)
    · exact Or.inr h
private def ordinateCorners(s t:Shape):List ℕ:=
 [0,pairMinOrdinate s t,min (pairMinOrdinate s t) (s.B-s.J),
  min (pairMinOrdinate s t) (t.B-t.J)]
private theorem first_break_mem(s t:Shape):
  min (s.B-s.J) (t.B-t.J)∈ordinateCorners s t:=by
 let c:=min (s.B-s.J) (t.B-t.J)
 have hc:c≤pairMinOrdinate s t:=
  le_min ((min_le_left _ _).trans (Nat.sub_le ..)) ((min_le_right _ _).trans (Nat.sub_le ..))
 rcases min_choice (s.B-s.J) (t.B-t.J) with h | h
 · have he:=min_eq_right (show s.B-s.J≤pairMinOrdinate s t from h ▸ hc)
   simp[ordinateCorners,h,he]
 · have he:=min_eq_right (show t.B-t.J≤pairMinOrdinate s t from h ▸ hc)
   simp[ordinateCorners,h,he]
theorem shared_le_corner(s t:Shape){x z r m:ℕ}(square:Bool)(k:Fin 4)
  (hx:x≤pairMinSeed s t)(hz:z≤pairMinOrdinate s t)
  (hsJ:s.J≤ s.B)(htJ:t.J≤t.B):
  sharedBound s t x z r m square k≤cornerBound s t r m square k:=by
 let a:ℚ:=(highScale r k:ℚ)⁻¹
 let n:=m+1-r
 let d:=if square || (k == 3) then n^2 else n
 let b:ℚ:=(d:ℚ)⁻¹
 have ha:0≤a:=inv_nonneg.mpr (Nat.cast_nonneg _)
 have hb:0≤b:=inv_nonneg.mpr (Nat.cast_nonneg _)
 have hEq (y w:ℕ):sharedBound s t y w r m square k=sectionBound s t a b k y w:=by
  simp only[sharedBound,sectionBound,a,b,d,n,div_eq_mul_inv,mul_comm]
 have hcorner (y w:ℕ) (hy:y=0∨y=pairMinSeed s t) (hw:w∈ordinateCorners s t):
   sectionBound s t a b k y w≤cornerBound s t r m square k:=by
  rw[←hEq]
  apply foldMax_ge
  refine Or.inr (List.mem_flatMap.mpr ⟨y, ?_,List.mem_map.mpr ⟨w,hw,rfl⟩⟩)
  exact hy.elim (fun h=>by simp[h]) (fun h=>by simp[h])
 rw[hEq]
 have h0:0∈ordinateCorners s t:=by simp[ordinateCorners]
 have hZ:pairMinOrdinate s t∈ordinateCorners s t:=by simp[ordinateCorners]
 fin_cases k
 · exact seed_endpoints s t hb hz hsJ htJ (hcorner 0 0 (Or.inl rfl) h0)
    (hcorner 0 _ (Or.inl rfl) hZ) (hcorner 0 _ (Or.inl rfl) (first_break_mem s t))
 · exact ordinate_endpoints s t hb hx hsJ htJ (hcorner 0 0 (Or.inl rfl) h0)
    (hcorner _ 0 (Or.inr rfl) h0)
 · exact mixed_endpoints s t hx hz (fun y hy w hw=>
    hcorner y w hy (hw.elim (fun h=>h ▸ h0) (fun h=>h ▸ hZ)))
 · exact jet_endpoints s t ha hb hx (hcorner 0 0 (Or.inl rfl) h0)
    (hcorner _ 0 (Or.inr rfl) h0)
end
end P1_7_4_2
end
section
namespace P1_7_4_2
open P1_7_4 (pairedCap cornerBound)
private theorem le_foldMin(v:ℚ)(f:ℕ→ℚ)(L:List ℕ)(init:ℚ)
  (hi:v≤ init)(h:∀j∈L,v≤f j):
  v≤L.foldl (fun a j=>min a (f j)) init:=by
 induction L generalizing init with
 | nil=>exact hi
 | cons j L ih=>
  exact ih _ (le_min hi (h j (List.mem_cons_self ..)))
   (fun i hii=>h i (List.mem_cons_of_mem _ hii))
theorem proof:P1_7_4.c2:=by
 intro s t r square P Q _ _ hsB _ hsU _ hsJ htJ hP hQ hPs hQt hno A B S hdual hpass k
 let m:=r+1
 obtain⟨x,hx,z,hz,ht⟩:=
  paired_thresholds s t m square P Q hsB hsU hP hQ hPs hQt hno A B S hdual hpass
 have bound (j:ℕ) (hj:j< m):
   P1_7_4.massQ S k≤cornerBound s t (j+1) m square k:=
  (ht (j+1) (Nat.succ_pos _) hj k).trans (shared_le_corner s t square k hx hz hsJ htJ)
 change _≤pairedCap s t r square k
 unfold pairedCap
 exact le_foldMin _ _ _ _ (bound 0 (Nat.succ_pos _))
  (fun j hj=>bound j (List.mem_range.mp hj))
end P1_7_4_2
end
section
namespace P1_7_4_1
noncomputable section
open P1 (K p)
open K1_14 (Jet Shape Seeds FX graphEval seedHasse)
open K1_14_2 (Ambient CoordinateRing ODE OnJet fixedAt)
open K1_14_2_2 (Fits RowCaps)
open K1_14_2_2_2 (FiniteSections residualBudget ordinaryBudget)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open scoped BigOperators
def SectionGeometry(S:Finset (Ideal Ambient)):Prop:=
 ∀I∈S,I.IsPrime∧ringKrullDim (CoordinateRing I)=2∧I.height=2∧FiniteSections I
def factorDegree(D:Jet):Fin 3→ℕ:=
 ![jetDegree D,D.natDegree,seedDegree D]
def factorMass(D:Finset Jet)(j:Fin 3):ℕ:=
 ∑f∈D,factorDegree f j
def IntroHasse:Prop:=
 ∀(s:Shape) (P:Jet),RowCaps P s →
  ∀j a,RowCaps (seedHasse j a P) s
end
end P1_7_4_1
end
section
set_option backward.isDefEq.respectTransparency false
section
set_option maxSynthPendingDepth 10
set_option maxHeartbeats 1200000
namespace P1_7_4_1
noncomputable section
open P1 (K p)
section
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_2 K1_14_3_2 Polynomial
open K1_14_3 (SeedCover joinCovers joinCovers_degree joinCovers_points joinCovers_covers)
open scoped BigOperators Classical
open P0_10R_1 (section_bound seed_projection component_height ordinary_cover)
theorem proper_cover{P Q:Jet}(hp:ProperPair P Q){s t:Shape}
  (hs:s.J≤ s.B)(ht:t.J≤t.B)(hP:RowCaps P s)(hQ:RowCaps Q t):
  ∃S:Finset (Ideal Ambient),SectionGeometry S∧Fits S (residualBudget s t) ∧
   ∀z R,jetAt P z R=0→jetAt Q z R=0→ ∃I∈S,OnJet I z R:=by
 obtain⟨S,hS,hcover⟩:=K1_14_2_2_2_3.proof _ _ hp
 obtain⟨hfinite,hfits⟩:=section_bound _ _ hp s t hs ht hP hQ S hS
 refine⟨S, ?_,hfits,hcover⟩
 intro I hI
 obtain⟨hprime,hdim,hrow,hcut⟩:=hS I hI
 exact⟨hprime,hdim,component_height hp hprime hdim hrow hcut,hfinite I hI⟩
theorem ordinary_component_cover(f:Equation)(hi:Irreducible f)
  (hd:0<f.natDegree)(hp:f.natDegree<p):
  ∃S:Finset (Ideal Ambient),SectionGeometry S ∧
   Fits S (ordinaryBudget (ordinarySeedDegree f) f.natDegree) ∧
   ∀z R,atMark f z R=0→ ∃I∈S,OnJet I z R:=by
 obtain⟨S,hS,hf,hc⟩:=ordinary_cover f hi hd hp
 exact⟨S,fun I hI=>⟨(hS I hI).1,(hS I hI).2.1,(hS I hI).2.2.1,
  (hS I hI).2.2.2.1⟩,hf,hc⟩
theorem collect{α:Type*}(D:Finset α)
  (budget:α→Fin 4→ℕ)(T:α→K→(Polynomial K)→ Prop)
  (h:∀d∈D, ∃S:Finset (Ideal Ambient),SectionGeometry S∧Fits S (budget d) ∧
   ∀z R,T d z R→ ∃I∈S,OnJet I z R):
  ∃S:Finset (Ideal Ambient),SectionGeometry S∧Fits S (fun k=> ∑d∈D,budget d k) ∧
   ∀d∈D, ∀z R,T d z R→ ∃I∈S,OnJet I z R:=by
 classical
 let C (d:α):=if hd:d∈D then Classical.choose (h d hd) else ∅
 have hC (d:α) (hd:d∈D):
   SectionGeometry (C d)∧Fits (C d) (budget d) ∧
   ∀z R,T d z R→ ∃I∈C d,OnJet I z R:=by
  simpa only[C,dite_eq_left hd] using Classical.choose_spec (h d hd)
 refine⟨D.biUnion C, ?_, ?_, ?_⟩
 · intro I hI
   obtain⟨d,hd,hi⟩:=Finset.mem_biUnion.mp hI
   exact(hC d hd).1 I hi
 · intro k
   exact(sum_biUnion_le D C (fun I=>sectionDegree I k)).trans
    (Finset.sum_le_sum fun d hd=>(hC d hd).2.1 k)
 · intro d hd z R hr
   obtain⟨I,hI,hone⟩:=(hC d hd).2.2 z R hr
   exact⟨I,Finset.mem_biUnion.mpr ⟨d,hd,hI⟩,hone⟩
end
section
open P1_7_4 (degreeVector)
open K1_14 K1_14_2 K1_14_2_2 K1_14_3_2 Polynomial UniqueFactorizationMonoid
open K1_14_2_2_2_1 (extractSeed rowCaps_iff jetDegree seedDegree seedDegree_le jetDegree_mul seedDegree_mul seedDegree_seed jetDegree_C)
open K1_14_2_1_1 (view exists_view_degree_pos view_seedHasse view_degree_le OtherSeed)
open K1_14_3_2_1 (seedToJet markEval_fixed markEval_seed)
open K1_14_3 (fixedEmbedding)
open scoped BigOperators Classical
open K1_14_2_2_2_1 (seedContent_cap divisor_caps)
open K1_14_2_2_2_1 (exists_fixedIncl)
open K1_14_2_1_1 (dvd_pow_of_dvd_hasse derivative_not_dvd)
structure Stripped{P:Jet} {s:Shape} (A:FixedPart P s) where
 content:Seeds
 row:Jet
 content_ne:content≠0
 content_le:content.totalDegree≤ s.U
 row_ne:row≠0
 row_dvd:row∣P
 row_caps:RowCaps row s
 residual_eq:A.residual=C (C content)*row
 primitive:∀b:Seeds,C (C b)∣row→IsUnit b
 no_fixed:∀g:ODE,Irreducible (fixedIncl g)→ ¬ fixedIncl g∣row
 covers:∀z S,jetAt P z S=0 →
  graphEval z content=0∨fixedAt A.equation S=0∨jetAt row z S=0
theorem strip{P:Jet}{s:Shape}(hP:P≠0)(hc:RowCaps P s)(A:FixedPart P s):
  Nonempty (Stripped A):=by
 have hr:A.residual≠0:=fun hz=>hP (by rw[A.factorization,hz,mul_zero])
 have hd:A.residual∣P:=⟨_,A.factorization.trans (mul_comm _ _)⟩
 obtain⟨a,R,he,hprim⟩:=extractSeed A.residual hr
 have hm:(C (C a)*R:Jet)≠0:=he ▸ hr
 have hR:=(show R∣A.residual from ⟨_,he.trans (mul_comm _ _)⟩)
 refine⟨⟨a,R,by simpa using left_ne_zero_of_mul hm,
  seedContent_cap hP hc ((show C (C a)∣A.residual from ⟨R,he⟩).trans hd),
  right_ne_zero_of_mul hm,hR.trans hd,divisor_caps hP hc (hR.trans hd),
  he,hprim,fun g hg hgR=>A.stripped g hg (hgR.trans hR), ?_⟩⟩
 intro z S h
 have H:=congrArg (markEval z S) (A.factorization.trans (congrArg (fixedIncl A.equation * ·) he))
 change markEval z S P=0 at h
 rw[h,map_mul,map_mul] at H
 change 0=markEval z S (fixedEmbedding A.equation) *
  (markEval z S (seedToJet a)*markEval z S R) at H
 rw[markEval_fixed,markEval_seed,eq_comm,mul_eq_zero,mul_eq_zero] at H
 rcases H with h | h | h
 · exact Or.inr (Or.inl h)
 · exact Or.inl h
 · exact Or.inr (Or.inr h)
theorem factorDegree_add{P Q:Jet}(hP:P≠0)(hQ:Q≠0)(j:Fin 3):
  factorDegree (P*Q) j=factorDegree P j+factorDegree Q j:=by
 fin_cases j
 · exact jetDegree_mul hP hQ
 · exact natDegree_mul hP hQ
 · exact seedDegree_mul hP hQ
private theorem factorDegree_one(j:Fin 3):factorDegree 1 j=0:=by
 fin_cases j
 · exact jetDegree_C (1:Equation) |>.trans natDegree_one
 · exact natDegree_one
 · exact seedDegree_seed (1:Seeds) |>.trans MvPolynomial.totalDegree_one
theorem factorDegree_pow{P:Jet}(hP:P≠0)(r:ℕ)(j:Fin 3):
  factorDegree (P^r) j=r*factorDegree P j:=by
 induction r with
 | zero=>simp[factorDegree_one]
 | succ r ih=>
  rw[pow_succ,factorDegree_add (pow_ne_zero _ hP) hP,ih,Nat.succ_mul]
theorem factorDegree_prod{S:Finset Jet}{f:Jet→Jet}(hf:∀d∈S,f d≠0)(j:Fin 3):
  factorDegree (∏d∈S,f d) j= ∑d∈S,factorDegree (f d) j:=by
 classical
 induction S using Finset.induction_on with
 | empty=>simp[factorDegree_one]
 | insert d S hd ih=>
  have hS:∀e∈S,f e≠0:=fun e he=>hf e (Finset.mem_insert_of_mem he)
  rw[Finset.prod_insert hd,Finset.sum_insert hd,
   factorDegree_add (hf d (Finset.mem_insert_self _ _)) (Finset.prod_ne_zero_iff.mpr hS),ih hS]
theorem factorDegree_dvd{P Q:Jet}(hQ:Q≠0)(hd:P∣Q)(j:Fin 3):
  factorDegree P j≤factorDegree Q j:=by
 obtain⟨T,rfl⟩:=hd
 rw[factorDegree_add (left_ne_zero_of_mul hQ) (right_ne_zero_of_mul hQ)]
 exact Nat.le_add_right _ _
theorem caps_iff(P:Jet)(s:Shape):
  RowCaps P s↔ ∀j,factorDegree P j≤degreeVector s j:=by
 rw[rowCaps_iff]
 constructor
 · rintro ⟨hB,hJ,hU⟩ j
   fin_cases j<;>assumption
 · intro h
   exact⟨h 0,h 1,h 2⟩
def ownShape(P:Jet):Shape:=
 ⟨0,factorDegree P 0,factorDegree P 1,factorDegree P 2⟩
theorem own_caps(P:Jet):RowCaps P (ownShape P):=by
 apply(caps_iff _ _).mpr
 intro j
 fin_cases j<;>exact le_rfl
theorem own_J_le_B{P:Jet}(hP:P≠0):(ownShape P).J≤(ownShape P).B:=by
 have hc:(P.coeff P.natDegree).coeff P.leadingCoeff.natDegree≠0:=by
  rw[coeff_natDegree,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP)
 exact(Nat.le_add_left _ _).trans ((own_caps P) _ _ hc).1
theorem factorMass_mono{D E:Finset Jet}(h:D⊆E)(j:Fin 3):
  factorMass D j≤factorMass E j:=
 Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _=>Nat.zero_le _)
structure IntroFactors(P:Jet) (D:Finset Jet):Prop where
 factors:∀f∈D,Irreducible f∧f∣P∧UsesSeed f ∧
  f∉Set.range seedToJet∧f∉Set.range fixedEmbedding
 pairwise:(D:Set Jet).Pairwise IsRelPrime
theorem IntroFactors.mono{P:Jet}{D E:Finset Jet}(h:IntroFactors P E)(he:D⊆E):
  IntroFactors P D:=
 ⟨fun f hf=>h.factors f (he hf),h.pairwise.mono he⟩
theorem initial_factors{P:Jet}{s:Shape}{A:FixedPart P s}(R:Stripped A):
  ∃D:Finset Jet,IntroFactors P D∧(∀j,factorMass D j≤degreeVector s j) ∧
   ∀z S,jetAt R.row z S=0→ ∃f∈D,jetAt f z S=0:=by
 classical
 let _:StrongNormalizationMonoid Jet:=UniqueFactorizationMonoid.strongNormalizationMonoid
 let N:=normalizedFactors R.row
 let D:=N.toFinset
 have hmem (f:Jet) (hf:f∈D):f∈N:=Multiset.mem_toFinset.mp hf
 have hirr (f:Jet) (hf:f∈D):Irreducible f:=
  irreducible_of_normalized_factor f (hmem f hf)
 have hdvd (f:Jet) (hf:f∈D):f∣R.row:=dvd_of_mem_normalizedFactors (hmem f hf)
 have hprod:(∏f∈D,f)∣R.row:=
  (Multiset.toFinset_prod_dvd_prod N).trans (prod_normalizedFactors R.row_ne).dvd
 refine⟨D,⟨?_, ?_⟩, ?_, ?_⟩
 · intro f hf
   have hfix:f∉Set.range fixedEmbedding:=by
    rintro ⟨g,rfl⟩
    exact R.no_fixed g (hirr _ hf) (hdvd _ hf)
   have hseed:f∉Set.range seedToJet:=by
    rintro ⟨a,rfl⟩
    exact(hirr _ hf).not_isUnit (isUnit_C.mpr (isUnit_C.mpr (R.primitive a (hdvd _ hf))))
   exact⟨hirr f hf,(hdvd f hf).trans R.row_dvd,
    by_contra (fun h=>hfix (by
     obtain⟨g,hg⟩:=exists_fixedIncl f h
     exact⟨g,hg.symm⟩)),hseed,hfix⟩
 · intro f hf g hg hne
   exact(hirr f hf).isRelPrime_iff_not_dvd.mpr fun hd=>
    hne (normalizedFactors_eq_of_dvd R.row f (hmem _ hf) g (hmem _ hg) hd)
 · intro j
   calc
    _=factorDegree (∏f∈D,id f) j:=
     (factorDegree_prod (f:=id) (fun f hf=>(hirr f hf).ne_zero) j).symm
    _≤factorDegree R.row j:=factorDegree_dvd R.row_ne hprod j
    _≤_:=(caps_iff _ _).mp R.row_caps j
 · intro z S hz
   change markEval z S R.row=0 at hz
   have hm:=map_dvd (markEval z S) (prod_normalizedFactors R.row_ne).symm.dvd
   change markEval z S R.row∣markEval z S N.prod at hm
   rw[hz,zero_dvd_iff,map_multiset_prod,Multiset.prod_eq_zero_iff,Multiset.mem_map] at hm
   obtain⟨f,hf,he⟩:=hm
   exact⟨f,Multiset.mem_toFinset.mpr hf,he⟩
theorem hasse_power{D R:Jet}{s:Shape}(hi:Irreducible D)(hseed:UsesSeed D)
  (hR:R≠0)(hcap:RowCaps R s)(hsmall:s.U<p){e:ℕ}
  (hall:∀i a,a≤e→D∣seedHasse i a R):D^(e+1)∣R:=by
 obtain⟨i,hpos⟩:=exists_view_degree_pos D hseed
 have hD:D∣R:=by
  apply(map_dvd_iff (view i)).mp
  simpa only[view_seedHasse,hasseDeriv_zero'] using
   (map_dvd_iff (view i)).mpr (hall i 0 (Nat.zero_le _))
 have hbound:(view i D).natDegree<p:=
  ((natDegree_le_of_dvd ((map_dvd_iff (view i)).mpr hD)
   ((view i).map_ne_zero_iff.mpr hR)).trans
    (view_degree_le i R s.U ((seedDegree_le _ _).mp ((rowCaps_iff _ _).mp hcap).2.2))).trans_lt hsmall
 let:CharP FX p:=charP_of_injective_ringHom seedEmbedding.injective p
 let:CharP OtherSeed p:=charP_of_injective_ringHom (MvPolynomial.C_injective (Fin 1) FX) p
 have hirr:Irreducible (view i D):=(MulEquiv.irreducible_iff (view i)).mpr hi
 have hprime:Prime (view i D):=UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
 apply(map_dvd_iff (view i)).mp
 rw[map_pow]
 apply dvd_pow_of_dvd_hasse hprime (derivative_not_dvd _ hpos hbound)
 intro a ha
 rw[←view_seedHasse]
 exact(map_dvd_iff (view i)).mpr (hall i a (Nat.le_of_lt_succ ha))
theorem retained_mass{P R:Jet}{D:Finset Jet}(hD:IntroFactors P D)
  {s:Shape}(hR:R≠0)(hcap:RowCaps R s)(hsmall:s.U<p)
  (e:ℕ)(hall:∀f∈D, ∀i a,a≤e→f∣seedHasse i a R)(j:Fin 3):
  factorMass D j≤degreeVector s j/(e+1):=by
 have hprod:(∏f∈D,f^(e+1))∣R:=by
  apply Finset.prod_dvd_of_isRelPrime
  · intro f hf g hg hne
    exact(hD.pairwise hf hg hne).pow_left.pow_right
  · intro f hf
    exact hasse_power (hD.factors f hf).1 (hD.factors f hf).2.2.1 hR hcap hsmall (hall f hf)
 apply(Nat.le_div_iff_mul_le (Nat.succ_pos e)).mpr
 rw[Nat.mul_comm,factorMass,Finset.mul_sum]
 calc
  _=factorDegree (∏f∈D,f^(e+1)) j:=by
   rw[factorDegree_prod (fun f hf=>pow_ne_zero _ (hD.factors f hf).1.ne_zero)]
   exact Finset.sum_congr rfl fun f hf=>
    (factorDegree_pow (hD.factors f hf).1.ne_zero _ j).symm
  _≤factorDegree R j:=factorDegree_dvd hR hprod j
  _≤_:=(caps_iff _ _).mp hcap j
end
end
end P1_7_4_1
end
section
set_option maxHeartbeats 1000000
namespace P1_7_4_1
noncomputable section
open P1_7_4 (introWeight introJump)
open K1_14 (Jet Shape)
open K1_14_2_2_2 (residualBudget ordinaryBudget)
open scoped BigOperators Classical
def factorTariff(s:Shape)(k:Fin 4)(f:Jet):ℕ:=
 ∑j,introWeight s k j*factorDegree f j
def weightedDegree(w:Fin 3→ℕ)(D:Finset Jet):ℕ:=
 ∑j,w j*factorMass D j
theorem weighted_factors(w:Fin 3→ℕ)(D:Finset Jet):
  weightedDegree w D= ∑f∈D, ∑j,w j*factorDegree f j:=by
 unfold weightedDegree factorMass
 simp_rw [Finset.mul_sum]
 rw[Finset.sum_comm]
theorem residual_tariff(f:Jet)(s:Shape)(hs:s.J≤ s.B)(k:Fin 4):
  residualBudget (ownShape f) s k=factorTariff s k f:=by
 fin_cases k
 · simp only[residualBudget,factorTariff,Fin.sum_univ_three,introWeight,ownShape]
   change factorDegree f 0*s.J+s.B*factorDegree f 1-factorDegree f 1*s.J =
    s.J*factorDegree f 0+(s.B-s.J)*factorDegree f 1+0*factorDegree f 2
   have hm:=Nat.mul_le_mul_right (factorDegree f 1) hs
   rw[Nat.mul_comm (factorDegree f 1) s.J,Nat.add_sub_assoc hm, ←Nat.sub_mul]
   ring
 · change _= ∑j,introWeight s 1 j*factorDegree f j
   rw[Fin.sum_univ_three]
   change factorDegree f 2*s.J+s.U*factorDegree f 1 =
    0*factorDegree f 0+s.U*factorDegree f 1+s.J*factorDegree f 2
   ring
 · change _= ∑j,introWeight s 2 j*factorDegree f j
   rw[Fin.sum_univ_three]
   change factorDegree f 2*s.B+s.U*factorDegree f 0 =
    s.U*factorDegree f 0+0*factorDegree f 1+s.B*factorDegree f 2
   ring
 · change _= ∑j,introWeight s 3 j*factorDegree f j
   rw[Fin.sum_univ_three]
   change factorDegree f 2*s.U=0*factorDegree f 0+0*factorDegree f 1+s.U*factorDegree f 2
   ring
theorem tariff_step{D T:Finset Jet}(hT:T⊆D)(cap old:Fin 3→ℕ)
  (s:Shape)(k:Fin 4)(hcap:∀j,factorMass D j≤cap j):
  (∑f∈D \ T,factorTariff s k f) +
   weightedDegree (fun j=>max (old j) (introWeight s k j)) T ≤
   weightedDegree old D+introJump cap old s k:=by
 classical
 let w:=fun j=>max (old j) (introWeight s k j)
 have hadd (j:Fin 3):old j+(w j-old j)=w j:=
  Nat.add_sub_of_le (le_max_left _ _)
 calc
  _≤weightedDegree w (D \ T)+weightedDegree w T:=by
   apply Nat.add_le_add_right
   rw[weighted_factors]
   exact Finset.sum_le_sum fun f _=>
    Finset.sum_le_sum fun j _=>Nat.mul_le_mul_right _ (le_max_right _ _)
  _=weightedDegree w D:=by
   simp only[weighted_factors]
   exact Finset.sum_sdiff hT
  _=weightedDegree old D + ∑j,(w j-old j)*factorMass D j:=by
   unfold weightedDegree
   rw[←Finset.sum_add_distrib]
   exact Finset.sum_congr rfl fun j _=>by rw[←Nat.add_mul,hadd]
  _≤_:=Nat.add_le_add_left
   (Finset.sum_le_sum fun j _=>Nat.mul_le_mul_left _ (hcap j)) _
theorem ordinary_charge(D:Finset Jet)(cap:Fin 3→ℕ)
  (hcap:∀j,factorMass D j≤cap j)(k:Fin 4):
  (∑f∈D,ordinaryBudget (factorDegree f 2) (factorDegree f 0) k) ≤
   ordinaryBudget (cap 2) (cap 0) k:=by
 fin_cases k
 · exact hcap 0
 · exact hcap 2
 · change (∑f∈D,2*factorDegree f 2*factorDegree f 0)≤2*cap 2*cap 0
   calc
    _≤ ∑f∈D,2*factorDegree f 2*cap 0:=by
     exact Finset.sum_le_sum fun f hf=>Nat.mul_le_mul_left _
      ((Finset.single_le_sum (fun _ _=>Nat.zero_le _) hf).trans (hcap 0))
    _=(2*factorMass D 2)*cap 0:=by rw[factorMass,Finset.mul_sum,Finset.sum_mul]
    _≤_:=Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hcap 2))
 · change (∑f∈D,factorDegree f 2*factorDegree f 2)≤cap 2*cap 2
   calc
    _≤ ∑f∈D,factorDegree f 2*cap 2:=by
     exact Finset.sum_le_sum fun f hf=>Nat.mul_le_mul_left _
      ((Finset.single_le_sum (fun _ _=>Nat.zero_le _) hf).trans (hcap 2))
    _=factorMass D 2*cap 2:=(Finset.sum_mul _ _ _).symm
    _≤_:=Nat.mul_le_mul_right _ (hcap 2)
end
end P1_7_4_1
end
section
set_option maxSynthPendingDepth 10
set_option maxHeartbeats 1400000
namespace P1_7_4_1
noncomputable section
open P1 (K p)
open P1_7_4 (introJump introWeight degreeVector)
open K1_14 K1_14_2 K1_14_2_2 K1_14_2_2_2 K1_14_3_2 Polynomial
open K1_14_3 (NoMovingCommon)
open K1_14_2_2_2_1 (jetDegree_C seedDegree_C)
open scoped BigOperators Classical
open K1_14_3_2_1 (ordinary_factor)
theorem irreducible_cut{f C:Jet}(hf:Irreducible f)(hd:¬ f∣C):
  ProperPair f C:=
 ⟨hf.ne_zero,fun h=>hd (h ▸ dvd_zero _),fun _ hD hDf hDC=>
  hd ((hD.associated_of_dvd hf hDf).dvd'.trans hDC)⟩
theorem terminal_piece{P Q:Jet}{t:Shape}{D:Finset Jet}
  (hD:IntroFactors P D)(hnc:NoMovingCommon P Q)
  (hQc:RowCaps Q t)(hJB:t.J≤t.B)(hB:t.B<p)(hQ:Q≠0)
  (f:Jet)(hf:f∈D):
  ∃S:Finset (Ideal Ambient),SectionGeometry S ∧
   Fits S (fun k=>factorTariff t k f+ordinaryBudget (factorDegree f 2) (factorDegree f 0) k) ∧
   ∀z R,(jetAt f z R=0∧jetAt Q z R=0)→ ∃I∈S,OnJet I z R:=by
 obtain⟨hi,hPf,_,hs,hfix⟩:=hD.factors f hf
 by_cases hd:f∣Q
 · have hv:f.natDegree=0:=by
    by_contra h
    exact hfix (hnc f hi hPf hd (Nat.pos_of_ne_zero h))
   obtain⟨hc,hirr,hpos⟩:=ordinary_factor hi hv hs
   have hdegrees:factorDegree f 0=(f.coeff 0).natDegree ∧
     factorDegree f 2= ordinarySeedDegree (f.coeff 0):=
    ⟨(congrArg K1_14_2_2_2_1.jetDegree hc).symm.trans (jetDegree_C _),
    (congrArg K1_14_2_2_2_1.seedDegree hc).symm.trans (seedDegree_C _)⟩
   have hsmall:(f.coeff 0).natDegree<p:=by
    rw[←hdegrees.1]
    exact((factorDegree_dvd hQ hd 0).trans ((caps_iff _ _).mp hQc 0)).trans_lt hB
   obtain⟨S,hG,hF,hC⟩:=ordinary_component_cover _ hirr hpos hsmall
   refine⟨S,hG,fun k=>(hF k).trans ?_,fun z R h=>hC z R ?_⟩
   · rw[hdegrees.1,hdegrees.2]
     exact Nat.le_add_left _ _
   · have hz:=h.1
     rw[←hc] at hz
     simpa[jetAt,atMark] using hz
 · obtain⟨S,hG,hF,hC⟩:=
    proper_cover (irreducible_cut hi hd) (own_J_le_B hi.ne_zero) hJB (own_caps f) hQc
   refine⟨S,hG,fun k=>(hF k).trans ?_,fun z R h=>hC z R h.1 h.2⟩
   rw[residual_tariff f t hJB]
   exact Nat.le_add_right _ _
end
end P1_7_4_1
end
section
namespace P1_7_4_1
def c2:Prop:=IntroHasse
end P1_7_4_1
end
section
namespace P1_7_4_1_2
open K1_14 (FX Seeds Jet seedHasse)
open K1_14_1_3 (translation seedCoeff mapCoeffs mapCoeffs_coeff)
private theorem seedCoeff_totalDegree(i:Fin 2)(r:ℕ)(P:Seeds):
  (seedCoeff i r P).totalDegree≤P.totalDegree:=by
 classical
 let g:Fin 2→MvPolynomial (Option (Fin 2)) FX:=
  fun j=>MvPolynomial.X (some j)+if j=i then MvPolynomial.X none else 0
 let f:Seeds →ₐ[FX] MvPolynomial (Option (Fin 2)) FX:=MvPolynomial.aeval g
 have htrans:translation i=(MvPolynomial.optionEquivLeft FX (Fin 2)).toAlgHom.comp f:=by
  apply MvPolynomial.algHom_ext
  intro j
  by_cases hj:j=i<;>simp[translation,f,g,hj]
 have hg (j:Fin 2):(g j).totalDegree≤1:=by
  by_cases hj:j=i
  · simpa[g,hj] using (MvPolynomial.totalDegree_add
     (MvPolynomial.X (some j):MvPolynomial (Option (Fin 2)) FX)
     (MvPolynomial.X none))
  · simp[g,hj]
 have hf:(f P).totalDegree≤P.totalDegree:=by
  conv_lhs=>rw[P.as_sum]
  rw[map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  change (MvPolynomial.aeval g (MvPolynomial.monomial m (P.coeff m))).totalDegree≤_
  rw[MvPolynomial.aeval_monomial]
  refine(MvPolynomial.totalDegree_mul _ _).trans ?_
  rw[MvPolynomial.algebraMap_eq,MvPolynomial.totalDegree_C,zero_add,Finsupp.prod]
  refine(MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (fun j _=> ?_)) (MvPolynomial.le_totalDegree hm)
  exact(MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m j) (hg j))
 change ((translation i P).coeff r).totalDegree≤_
 rw[htrans]
 exact(MvPolynomial.totalDegree_coeff_optionEquivLeft_le FX (Fin 2) (f P) r).trans hf
private theorem seedHasse_coeff(i:Fin 2)(r:ℕ)(P:Jet)(j k:ℕ):
  ((seedHasse i r P).coeff j).coeff k=seedCoeff i r ((P.coeff j).coeff k):=by
 change ((mapCoeffs (mapCoeffs (seedCoeff i r)) P).coeff j).coeff k=_
 rw[mapCoeffs_coeff,mapCoeffs_coeff]
theorem proof:P1_7_4_1.c2:=by
 intro s P hP i r j k hc
 rw[seedHasse_coeff] at hc ⊢
 have hsource:(P.coeff j).coeff k≠0:=by
  intro hz
  exact hc (by rw[hz,map_zero])
 obtain⟨hB,hJ,hU⟩:=hP j k hsource
 exact⟨hB,hJ,(seedCoeff_totalDegree i r _).trans hU⟩
end P1_7_4_1_2
end
end
section
namespace P1_7_4_3
noncomputable section
open Polynomial Finset
open P1 (K I node)
open K1_13 (Row extend embed)
open K1_13_5 (RegularAt)
open K1_13_5_3
open K1_14_3_6 (totalCap topCap)
def mix(b j:ℕ)(a v:ℚ):ℚ:=(↑(b-j:ℕ):ℚ)*v+j*a
theorem mix_eq{b j:ℕ}(h:j≤b)(a v:ℚ):
  mix b j a v=(b:ℚ)*v+j*(a-v):=by
 unfold mix
 rw[Nat.cast_sub h]
 ring
theorem cast_mixed{b j a v:ℕ}(h:j≤b)(hv:v≤a):
  (MvPolynomial.cappedDegreeMixedVolume b j a v:ℚ)=mix b j a v:=by
 rw[MvPolynomial.cappedDegreeMixedVolume_eq h hv,mix]
 push_cast
 rfl
end
end P1_7_4_3
end
section
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
namespace P1_7_4_3
noncomputable section
open Polynomial PolynomialDifferential
open P1 (K I node p)
open K1_13 (Row Geom extend embed atJet)
open K1_13_5 (RegularAt)
open K1_13_5_3
open K1_14 (seedEmbedding)
open K1_14_3_6 (power totalCap topCap)
open scoped BigOperators
open K1_14_3_6_2 (specialization_flatten eval_at_center)
private theorem solution_taylor{f:Row 2}{S:(Polynomial K)}{d:ℕ}
  (hd:d<p)(hS:RegularAt 1 f (extend S)):
  MvPolynomial.aeval (marked (extend S)) (initialJetSeparant center (chart f))≠0 ∧
  ∀j≤d,rationalTaylorCoefficient center (chart f) (marked (extend S)) j =
   (Polynomial.taylor center (S.map seedEmbedding)).coeff j:=by
 let P:=(extend S).map constants
 have hsol:differentialSpecialization (chart f) P=0:=by
  change differentialSpecialization (chart f) ((extend S).map constants)=0
  rw[chart, ←map_differentialSpecialization,K1_14_3_6_2.specialization_flatten,hS.1,Polynomial.map_zero]
 have hsf:differentialSpecialization (PolynomialDifferential.separant (flatten f) 1) (extend S)≠0:=by
  change differentialSpecialization
   (MvPolynomial.pderiv (some 1) ((MvPolynomial.optionEquivRight Geom (Fin 2)).symm f)) _≠0
  rw[←MvPolynomial.optionEquivRight_symm_pderiv]
  exact(K1_14_3_6_2.specialization_flatten (MvPolynomial.pderiv 1 f) _).substr hS.2
 have hsep:jetEvaluation (PolynomialDifferential.separant (chart f) (Fin.last 1))
   center (marked (extend S))≠0:=by
  change jetEvaluation (PolynomialDifferential.separant (chart f) 1) center (marked (extend S))≠0
  rw[marked, ←eval_differentialSpecialization,chart, ←map_separant,
   ←map_differentialSpecialization,K1_14_3_6_2.eval_at_center]
  exact fun he=>hsf (toCenter_inj (he.trans (map_zero _).symm))
 refine⟨by rwa[aeval_initialJetSeparant], ?_⟩
 have hcharG:CharP Geom p:=charP_of_injective_ringHom embed.injective p
 have:CharP CenterField p:=charP_of_injective_ringHom constants.injective p
 have hP:P=S.map seedEmbedding:=by
  change (extend S).map constants=_
  rw[Polynomial.map_map]
  rfl
 intro j hj
 rw[←hP]
 refine rationalTaylorCoefficient_eq_solution center (chart f) P hsol hsep j (fun i hi ht=> ?_)
 rw[Nat.choose_one_right]
 intro hz
 exact(not_le_of_gt ((ht.trans hj).trans_lt hd))
  (Nat.le_of_dvd (by omega:0< i) ((CharP.cast_eq_zero_iff CenterField p i).mp hz))
private theorem short_numerator_bound(f:Row 2){B J t:ℕ}(hJ:0<J)
  (hB:f.totalDegree≤B)(hj:f.degreeOf 1≤J)(j:Fin (t+1)):
  commonTaylorNumerator center (chart f) (power t) j ∈
   MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1 (totalCap t B) (topCap t B J):=by
 let Q:=chart f
 let N:=commonTaylorNumerator center Q (power t) j
 have hτ:TaylorExponentSufficient 1 (t+1) (power t):=
  taylorExponentSufficient_firstOrder_tight t
 have htot:N.totalDegree≤totalCap t B:=
  (totalDegree_commonTaylorNumerator_le center Q (hτ j)).trans
   (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right ((chart_degree f).trans hB) 1)) 1)
 exact mem_capped _ htot (le_min
  ((MvPolynomial.degreeOf_le_totalDegree _ _).trans htot)
  ((degreeOf_commonTaylorNumerator_firstOrder_le center Q J (t+1) (power t) hτ
   ((chart_top f).trans hj) j).trans (Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) _)))
private theorem short_denominator_bound(f:Row 2){B J t:ℕ}
  (hB:f.totalDegree≤B)(hj:f.degreeOf 1≤J):
  initialJetSeparant center (chart f)^power t ∈
   MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1 (totalCap t B) (topCap t B J):=by
 let Q:=chart f
 let D:=initialJetSeparant center Q^power t
 have hD₀:D.totalDegree≤totalCap t B:=
  (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _
   ((totalDegree_initialJetSeparant_le center Q).trans
    (Nat.sub_le_sub_right ((chart_degree f).trans hB) 1))).trans (Nat.le_add_left _ _))
 have hD₁:D.degreeOf 1≤power t*(J-1):=
  (MvPolynomial.degreeOf_pow_le _ _ _).trans (Nat.mul_le_mul_left _
   ((degreeOf_initialJetSeparant_le center Q).trans
    (Nat.sub_le_sub_right ((chart_top f).trans hj) 1)))
 exact mem_capped D hD₀ (le_min
  ((MvPolynomial.degreeOf_le_totalDegree _ _).trans hD₀) (hD₁.trans (Nat.le_add_right _ _)))
theorem short_cut(f:Row 2){d t B J:ℕ}(hd:d<p)(ht:t≤d)
  (hJ:0<J)(hB:f.totalDegree≤B)(hj:f.degreeOf 1≤J)
  (sites:Finset I)(hs:d≤ sites.card+t)(w:I→K)(i:I):
  ∃cut:MvPolynomial (Fin 2) CenterField,
   cut∈MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1 (totalCap t B) (topCap t B J) ∧
   ∀S:(Polynomial K),S.natDegree≤d→RegularAt 1 f (extend S) →
    (∀j∈sites,S.eval (node j)=w j) →
    (MvPolynomial.aeval (marked (extend S)) cut=0↔S.eval (node i)=w i):=by
 classical
 obtain⟨c,a,ha⟩:=P1_7_3.interpolation_weights sites d t hs w (node i)
 let Q:=chart f
 let D:=initialJetSeparant center Q^power t
 let N (j:Fin (t+1)):=commonTaylorNumerator center Q (power t) j
 let cut:=MvPolynomial.C (c-seedEmbedding (w i))*D + ∑j,MvPolynomial.C (a j)*N j
 have hτ:TaylorExponentSufficient 1 (t+1) (power t):=
  taylorExponentSufficient_firstOrder_tight t
 refine⟨cut, ?_, ?_⟩
 · dsimp only[cut]
   apply Submodule.add_mem
   · rw[←MvPolynomial.smul_eq_C_mul]
     exact Submodule.smul_mem _ _ (short_denominator_bound f hB hj)
   · apply Submodule.sum_mem
     intro j _
     rw[←MvPolynomial.smul_eq_C_mul]
     exact Submodule.smul_mem _ _ (short_numerator_bound f hJ hB hj j)
 · intro S hS hreg hnodes
   obtain⟨hsep,hcoef⟩:=solution_taylor hd hreg
   have hval:=ha (S.map seedEmbedding) (Polynomial.natDegree_map_le.trans hS)
    (fun j hj=>by rw[Polynomial.eval_map_apply,hnodes j hj])
   change (S.map seedEmbedding).eval (seedEmbedding (node i))=_ at hval
   rw[Polynomial.eval_map_apply] at hval
   let x:=marked (extend S)
   have he (j:Fin (t+1)):MvPolynomial.aeval x (N j) =
     MvPolynomial.aeval x D*(Polynomial.taylor center (S.map seedEmbedding)).coeff j:=by
    dsimp only[N,D]
    rw[aeval_commonTaylorNumerator center Q x (hτ j) hsep,map_pow,
     hcoef _ ((Nat.le_of_lt_succ j.isLt).trans ht)]
   have hdne:MvPolynomial.aeval x D≠0:=by
    dsimp only[D]
    rw[map_pow]
    exact pow_ne_zero _ hsep
   have hc:MvPolynomial.aeval x cut =
     MvPolynomial.aeval x D*(seedEmbedding (S.eval (node i))-seedEmbedding (w i)):=by
    dsimp only[cut]
    rw[hval,map_add,map_mul,map_sum,MvPolynomial.aeval_C,Algebra.algebraMap_self_apply,
     mul_sub,mul_add,Finset.mul_sum]
    simp only[map_mul,MvPolynomial.aeval_C,Algebra.algebraMap_self_apply,he]
    have hsum:(∑j:Fin (t+1),a j *
      (MvPolynomial.aeval x D*(Polynomial.taylor center (S.map seedEmbedding)).coeff j)) =
      ∑j:Fin (t+1),MvPolynomial.aeval x D *
       (a j*(Polynomial.taylor center (S.map seedEmbedding)).coeff j):=
     Finset.sum_congr rfl fun _ _=>by ring
    rw[hsum]
    ring
   change MvPolynomial.aeval x cut=0↔_
   rw[hc,mul_eq_zero,or_iff_right hdne,sub_eq_zero,seedEmbedding.injective.eq_iff]
end
end P1_7_4_3
end
end Merged_UpperBranch4
section Merged_R6960PowerLayers
noncomputable section
set_option maxHeartbeats 1400000
namespace Lower6960.PowerLayers
open K1_14 (Shape Jet Equation Seeds FX triangle)
open K1_14_3 (RowCaps)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le seedDegree_le jetDegree_mul seedDegree_mul)
open P1_7_4_1 (factorDegree factorDegree_pow factorDegree_add)
open Polynomial Finset
open scoped BigOperators Classical
open K1_14_2_1_2 (seed_finrank)
theorem forced_power{h N W U:ℕ}(hh:0<h)(hw:W<N){G P R:Jet}
  (irr:Irreducible G)(slope:0<G.natDegree)(seeded:UsesSeed G)
  (np:P≠0)(div:G∣P)(small:U<K1.p)
  (caps:∀j i,((P.coeff j).coeff i).totalDegree≤U)
  (shifts:∀(i:Fin 2) a,W+2*h*a≤N-1→G∣K1_14.seedHasse i a R):
  G^(1+(N-1-W)/(2*h))∣R:=by
 apply K1_14_2_1_1.proof G P R U _ irr slope seeded np div small caps
 intro i a ha
 apply shifts i a
 have le:a≤(N-1-W)/(2*h):=by omega
 have:=(Nat.le_div_iff_mul_le (by omega:0<2*h)).mp le
 rw[Nat.mul_comm a] at this
 omega
def positions(s:Shape)(h W:ℕ)(F:Jet):Finset (ℕ×ℕ):=
 ((range (s.B+1)).product (range (s.J+1))).filter fun a=>
  a.1+a.2+jetDegree F≤s.B∧a.2+F.natDegree≤s.J ∧
  (a.1+a.2+F.leadingCoeff.natDegree+F.natDegree)*(131071-h)≤W+(a.2+F.natDegree)
theorem quotient_rank(s:Shape)(h W:ℕ)(V:Submodule FX Jet)(F:Jet)
  (nf:F≠0)(dvd:∀R∈V,F∣R)(caps:∀R∈V,RowCaps R s)
  (lead:∀R∈V,R≠0 →
   (R.leadingCoeff.natDegree+R.natDegree)*(131071-h)≤W+R.natDegree):
  Module.finrank FX V≤(positions s h W F).card*triangle (s.U-seedDegree F):=by
 classical
 let U:=V.comap (Algebra.lmul FX Jet F)
 let mulF:U →ₗ[FX] V:=(((Algebra.lmul FX Jet F).comp U.subtype).codRestrict V
  (fun Q=>Q.property))
 have eqv:Function.Bijective mulF:=by
  constructor
  · intro x y he
    exact Subtype.ext (mul_left_cancel₀ nf (congrArg Subtype.val he))
  · intro x
    obtain⟨y,hy⟩:=dvd x x.property
    exact⟨⟨y,by change F*y∈V;rw[←hy];exact x.property⟩,Subtype.ext hy.symm⟩
 have cdeg (Q:U):seedDegree (Q:Jet)≤s.U-seedDegree F:=by
  by_cases zero:(Q:Jet)=0
  · simp[zero,seedDegree]
  have hp:seedDegree (F*(Q:Jet))≤s.U:=by
   apply(seedDegree_le ..).2
   intro j i
   by_cases z:(((F*(Q:Jet)).coeff j).coeff i)=0
   · simp[z]
   exact(caps _ Q.property j i z).2.2
  rw[seedDegree_mul nf zero] at hp
  omega
 let T:=MvPolynomial.restrictTotalDegree (Fin 2) FX (s.U-seedDegree F)
 let S:=positions s h W F
 let coord (a:S):U →ₗ[FX] Seeds:=
  (((lcoeff Seeds a.val.1).restrictScalars FX).comp
   ((lcoeff Equation a.val.2).restrictScalars FX)).comp U.subtype
 let proj:U →ₗ[FX] (S→T):=LinearMap.pi fun a=>(coord a).codRestrict T (fun Q=>
  (MvPolynomial.mem_restrictTotalDegree ..).2 ((seedDegree_le ..).1 (cdeg Q) a.val.2 a.val.1))
 have hz:∀Q:U,proj Q=0→Q=0:=by
  intro Q z
  apply Subtype.ext
  by_contra bad
  have nq:(Q:Jet)≠0:=bad
  let j:=(Q:Jet).natDegree
  let i:=(Q:Jet).leadingCoeff.natDegree
  have coeff:(((Q:Jet).coeff j).coeff i)≠0:=by
   dsimp only[i,j]
   rw[coeff_natDegree,coeff_natDegree]
   exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nq)
  have jq:=(jetDegree_le (Q:Jet) _).1 le_rfl j i coeff
  have total:jetDegree (F*(Q:Jet))≤s.B:=(jetDegree_le ..).2 (fun v y ne=>(caps _ Q.property v y ne).1)
  rw[jetDegree_mul nf nq] at total
  have nd:(F*(Q:Jet)).natDegree≤s.J:=by
   let R:=F*(Q:Jet)
   have hn:R≠0:=mul_ne_zero nf nq
   apply(caps R Q.property R.natDegree R.leadingCoeff.natDegree ?_).2.1
   rw[coeff_natDegree,coeff_natDegree];exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hn)
  have l:=lead (F*(Q:Jet)) Q.property (mul_ne_zero nf nq)
  rw[natDegree_mul nf nq] at nd l
  rw[leadingCoeff_mul,natDegree_mul (leadingCoeff_ne_zero.mpr nf) (leadingCoeff_ne_zero.mpr nq)] at l
  have mem:(i,j)∈S:=by
   apply mem_filter.mpr
   refine⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by dsimp[j];omega)⟩,?_,?_,?_⟩
   · omega
   · dsimp[j];omega
   · dsimp[i,j];linarith
  have witness:=congrArg (fun f:S→T=>((f ⟨(i,j),mem⟩:T):Seeds)) z
  exact coeff witness
 have inj:Function.Injective proj:=by
  intro x y hxy
  apply sub_eq_zero.mp
  apply hz
  rw[map_sub,hxy]
  ext a
  exact sub_self _
 let eq:=LinearEquiv.ofBijective mulF eqv
 rw[←eq.finrank_eq]
 calc _≤Module.finrank FX (S→T):=LinearMap.finrank_le_finrank_of_injective inj
    _=_:=by
     let:Module.Free FX T:=Module.Free.of_basis (MvPolynomial.basisRestrictSupport FX _)
     rw[Module.finrank_pi_fintype FX (M:=fun _:S=>T)]
     simp[T,S,seed_finrank]
def eligiblePositions(s:Shape)(h W slope trim:ℕ):Finset (ℕ×ℕ):=
 ((range (s.B+1)).product (range (s.J+1))).filter fun a=>
  a.2≤a.1∧slope≤a.2∧a.1+trim≤s.B∧a.1*(131071-h)≤W+a.2
theorem layer_rank(s:Shape)(h W k slope extra u:ℕ)(V:Submodule FX Jet)
  (G:Jet)(g:G≠0)(sg:slope≤G.natDegree)(ug:u≤seedDegree G)
  (bg:G.natDegree+extra≤jetDegree G)
  (dvd:∀R∈V,G^k∣R)(caps:∀R∈V,RowCaps R s)
  (lead:∀R∈V,R≠0 →
   (R.leadingCoeff.natDegree+R.natDegree)*(131071-h)≤W+R.natDegree):
  Module.finrank FX V≤(eligiblePositions s h W (k*slope) (k*extra)).card *
   (if k*u≤s.U then triangle (s.U-k*u) else 0):=by
 classical
 let F:=G^k
 have nf:F≠0:=pow_ne_zero k g
 have ds:F.natDegree=k*G.natDegree:=natDegree_pow G k
 have du:seedDegree F=k*seedDegree G:=factorDegree_pow g k 2
 have db:jetDegree F=k*jetDegree G:=factorDegree_pow g k 0
 have sfit:k*slope≤F.natDegree:=ds ▸ Nat.mul_le_mul_left _ sg
 have bfit:F.natDegree+k*extra≤jetDegree F:=by
  rw[ds,db,←Nat.mul_add];exact Nat.mul_le_mul_left _ bg
 have ufit:k*u≤seedDegree F:=du ▸ Nat.mul_le_mul_left _ ug
 by_cases zero:s.U<k*u
 · rw[ite_eq_right (Nat.not_le.mpr zero),Nat.mul_zero]
   have sub:V=⊥ := by
    apply bot_unique
    intro R hr
    change R=0
    by_contra nr
    obtain⟨Q,hq⟩:=dvd R hr
    have qn:Q≠0:=right_ne_zero_of_mul (hq ▸ nr)
    have cap:seedDegree R≤s.U:=(seedDegree_le ..).2 (by
     intro j i
     by_cases hz:((R.coeff j).coeff i)=0
     · simp[hz]
     exact(caps R hr j i hz).2.2)
    change R=F*Q at hq
    rw[hq,seedDegree_mul nf qn] at cap
    omega
   rw[sub,finrank_bot]
 · rw[ite_eq_left (Nat.le_of_not_gt zero)]
   have rank:=quotient_rank s h W V F nf dvd caps lead
   have card:(positions s h W F).card≤(eligiblePositions s h W (k*slope) (k*extra)).card:=by
    apply card_le_card_of_injOn (fun a:ℕ×ℕ=>(a.1+a.2+F.natDegree,a.2+F.natDegree))
    · intro a ha
      obtain⟨_,ht,hj,hw⟩:=mem_filter.mp ha
      apply mem_filter.mpr
      dsimp only
      refine⟨mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩,
       by omega,by omega,by omega, ?_⟩
      exact(Nat.mul_le_mul_right _ (by omega)).trans hw
    · rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ he
      simp only[Prod.mk.injEq,Nat.add_left_inj] at he
      obtain⟨ha,rfl⟩:=he
      simp_all
   have tri:triangle (s.U-seedDegree F)≤triangle (s.U-k*u):=by
    unfold triangle
    apply Nat.div_le_div_right
    have:=Nat.sub_le_sub_left ufit s.U
    exact Nat.mul_le_mul (by omega) (by omega)
   exact rank.trans (Nat.mul_le_mul card tri)
def layerCost(s:Shape)(h N W slope extra u:ℕ):ℕ:=
 let k:=1+(N-1-W)/(2*h)
 (eligiblePositions s h W (k*slope) (k*extra)).card *
  (if k*u≤s.U then triangle (s.U-k*u) else 0)
theorem no_common_power(s:Shape)(h N slope extra u:ℕ)
  (rows:ℕ→Submodule FX Jet)(G:Jet)(nz:G≠0)
  (sg:slope≤G.natDegree)(ug:u≤seedDegree G)(bg:G.natDegree+extra≤jetDegree G)
  (caps:∀W<N, ∀R∈rows W,RowCaps R s)
  (lead:∀W<N, ∀R∈rows W,R≠0 →
   (R.leadingCoeff.natDegree+R.natDegree)*(131071-h)≤W+R.natDegree)
  (supply:(∑W∈range N,layerCost s h N W slope extra u) <
   ∑W∈range N,Module.finrank FX (rows W)):
  ¬ (∀W<N, ∀R∈rows W,G^(1+(N-1-W)/(2*h))∣R):=by
 intro power
 apply(Nat.not_lt_of_ge (Finset.sum_le_sum (s:=range N) (fun W mem=>
  layer_rank s h W _ slope extra u (rows W) G nz sg ug bg (power W (mem_range.mp mem))
   (caps W (mem_range.mp mem)) (lead W (mem_range.mp mem))))) supply
theorem avoiding_row(s:Shape)(h N slope extra u:ℕ)(hh:0<h)
  (rows:ℕ→Submodule FX Jet)(G P:Jet)(irr:Irreducible G)
  (gs:0<G.natDegree)(seeded:UsesSeed G)(np:P≠0)(gp:G∣P)
  (small:s.U<K1.p)(pc:∀j i,((P.coeff j).coeff i).totalDegree≤s.U)
  (sg:slope≤G.natDegree)(ug:u≤seedDegree G)(bg:G.natDegree+extra≤jetDegree G)
  (caps:∀W<N, ∀R∈rows W,RowCaps R s)
  (lead:∀W<N, ∀R∈rows W,R≠0 →
   (R.leadingCoeff.natDegree+R.natDegree)*(131071-h)≤W+R.natDegree)
  (shift:∀W<N,∀R∈rows W,∀i a,W+2*h*a≤N-1→K1_14.seedHasse i a R∈rows (N-1))
  (supply:(∑W∈range N,layerCost s h N W slope extra u) <
   ∑W∈range N,Module.finrank FX (rows W)):
  ∃Q∈rows (N-1), ¬ G∣Q:=by
 by_contra! shared
 apply no_common_power s h N slope extra u rows G irr.ne_zero sg ug bg caps lead supply
 intro W hw R hr
 exact forced_power hh hw irr gs seeded np gp small pc
  (fun i a hsp=>shared _ (shift W hw R hr i a hsp))
end Lower6960.PowerLayers
end
end Merged_R6960PowerLayers
section Merged_R6960HelperSource
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
namespace Lower6960.HelperSource
open Finset Polynomial
open K1_14 (Shape Jet FX L Banks shapeSum triangle slots seedHasse jetAt)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (seedDegree jetDegree)
open K1_14_3 (RowCaps)
open K1_14_1 (PoleData CRTLift evaluated evaluated_mono evaluated_shape)
open P1_7 (Bank debit)
open P1_7_1 (nodeRows groupedPoleMoment)
open P1_7_5 (kept)
open PowerLayers (eligiblePositions layerCost)
open P1_7_5 (position_sum)
open P1_7_1 (pole_bound)
open P1_7_6 (slots_anti rise_of_convex)
def orderCap(s:Shape)(d c q j:ℕ):ℕ:=
 if c=0 then j/d else min (j/d) ((s.B-q)/c)
theorem le_orderCap(s:Shape){d c q j k:ℕ}(hd:0<d)(hq:q≤ s.B):
  k≤orderCap s d c q j↔k*d≤j∧q+k*c≤ s.B:=by
 unfold orderCap
 split
 · rename_i hc
   rw[hc,Nat.mul_zero,Nat.add_zero,Nat.le_div_iff_mul_le hd]
   simp[hq]
 · rename_i hc
   rw[le_min_iff,Nat.le_div_iff_mul_le hd,Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hc)]
   omega
def coordinateGain(s:Shape)(A h r d c v q j:ℕ):ℕ:=
 let C:=kept s.U v (orderCap s d c q j)
 ∑i∈range (orderCap s d c q j+1),
  (C i-C (i+1))*(s.m*A+j-q*(131071-h)-2*h*(r+i))
def gain(s:Shape)(A h r d c v:ℕ):ℕ:=
 shapeSum s (coordinateGain s A h r d c v)
def cutoffCount(s:Shape)(A h r:ℕ):ℕ:=s.m*A-2*h*r
private theorem layerCost_eq(s:Shape)(h N W d c v:ℕ)(hd:0<d):
  layerCost s h N W d c v =
   shapeSum s fun q j=>
    if q*(131071-h)≤W+j then
     kept s.U v (orderCap s d c q j) (1+(N-1-W)/(2*h))
    else 0:=by
 classical
 let k:=1+(N-1-W)/(2*h)
 unfold layerCost eligiblePositions
 change (((range (s.B+1)).product (range (s.J+1))).filter (fun a=>
  a.2≤a.1∧k*d≤a.2∧a.1+k*c≤s.B∧a.1*(131071-h)≤W+a.2)).card *
  slots s.U (k*v)=_
 rw[←Nat.nsmul_eq_mul, ←sum_const,sum_filter]
 change (∑a∈range (s.B+1) ×ˢ range (s.J+1),
  if a.2≤a.1∧k*d≤a.2∧a.1+k*c≤s.B∧a.1*(131071-h)≤W+a.2 then slots s.U (k*v) else 0)=_
 rw[sum_product (range (s.B+1)) (range (s.J+1)) (fun a:ℕ×ℕ=>
  if a.2≤a.1∧k*d≤a.2∧a.1+k*c≤s.B∧a.1*(131071-h)≤W+a.2 then slots s.U (k*v) else 0)]
 unfold shapeSum
 apply sum_congr rfl
 intro q hq
 have hqb:q≤ s.B:=Nat.le_of_lt_succ (mem_range.mp hq)
 rw[←sum_subset (s₁:=range (min q s.J+1)) (s₂:=range (s.J+1))
  (range_mono (Nat.succ_le_succ (min_le_right _ _)))]
 · apply sum_congr rfl
   intro j hj
   have hjq:j≤q:=(Nat.le_of_lt_succ (mem_range.mp hj)).trans (min_le_left _ _)
   change (if j≤q∧k*d≤j∧q+k*c≤s.B∧q*(131071-h)≤W+j then slots s.U (k*v) else 0) =
    if q*(131071-h)≤W+j then kept s.U v (orderCap s d c q j) k else 0
   simp only[kept,le_orderCap s hd hqb]
   by_cases hw:q*(131071-h)≤W+j
   · simp only[hjq,hw,true_and,and_true,ite_true]
   · simp only[hw,and_false,ite_false]
 · intro j hj hn
   have hq':¬ j≤q:=by
    simp only[mem_range,Nat.lt_succ_iff,le_min_iff] at hj hn
    omega
   simp[hq']
private theorem coordinate_total(s:Shape)(A h r d c v q j:ℕ)(hh:0<h)
  (hk:1≤131071-h)(hj:j≤q):
  let N:=cutoffCount s A h r
  (∑W∈range N,if q*(131071-h)≤W+j then
   kept s.U v (orderCap s d c q j) (1+(N-1-W)/(2*h)) else 0) +
  coordinateGain s A h r d c v q j=triangle s.U*(N+j-q*(131071-h)):=by
 dsimp only
 let N:=cutoffCount s A h r
 let t:=q*(131071-h)
 let g:=orderCap s d c q j
 have hq:q≤t:=by simpa[t] using Nat.mul_le_mul_left q hk
 have hjt:j≤t:=hj.trans hq
 have he (i:ℕ):N+0-(t-j)-2*h*(0+i)=s.m*A+j-t-2*h*(r+i):=by
  simp only[Nat.add_zero,Nat.zero_add]
  unfold N cutoffCount
  rw[Nat.mul_add]
  omega
 have eq:=position_sum N (2*h) (t-j) 0 s.U v g (Nat.zero_le _) (by omega)
 simp only[Nat.add_zero,Nat.sub_zero,Nat.zero_add] at eq
 have hwidth:N-(t-j)=N+j-t:=by omega
 have he' (i:ℕ):N-(t-j)-2*h*i=s.m*A+j-t-2*h*(r+i):=by simpa using he i
 simp_rw [he'] at eq
 rw[hwidth] at eq
 have hsplit:
   coordinateGain s A h r d c v q j =
   (∑a∈range g,(slots s.U (a*v)-slots s.U ((a+1)*v)) *
     (s.m*A+j-t-2*h*(r+a))) +
   slots s.U (g*v)*(s.m*A+j-t-2*h*(r+g)):=by
  unfold coordinateGain
  rw[sum_range_succ]
  congr 1
  · apply sum_congr rfl
    intro i hi
    have h:=mem_range.mp hi
    simp only[kept,ite_eq_left h.le,ite_eq_left (Nat.succ_le_of_lt h)]
    rfl
  · simp[kept,g,t]
 rw[hsplit]
 have hguard (W:ℕ):t-j≤W↔t≤W+j:=by omega
 simpa only[hguard] using eq
theorem cutoff_total(s:Shape)(A h r d c v:ℕ)(hh:0<h)(hk:1≤131071-h)
  (hd:0<d):
  let N:=cutoffCount s A h r
  (∑W∈range N,layerCost s h N W d c v)+gain s A h r d c v =
   triangle s.U*shapeSum s (fun q j=>N+j-q*(131071-h)):=by
 dsimp only
 let N:=cutoffCount s A h r
 have hswap (F:ℕ→ℕ→ℕ→ℕ):
   (∑W∈range N,shapeSum s (F W)) =
    shapeSum s (fun q j=> ∑W∈range N,F W q j):=by
  unfold shapeSum
  rw[sum_comm]
  apply sum_congr rfl
  intro q _
  rw[sum_comm]
 simp_rw [layerCost_eq s h (cutoffCount s A h r) _ d c v hd]
 rw[hswap]
 simp only[gain,shapeSum, ←sum_add_distrib,mul_sum]
 apply sum_congr rfl
 intro q _
 apply sum_congr rfl
 intro j hj
 exact coordinate_total s A h r d c v q j hh hk
  ((Nat.le_of_lt_succ (mem_range.mp hj)).trans (min_le_left _ _))
theorem crt_rank_floor{h:ℕ}{D:PoleData h}(Crt:CRTLift D)(word:K1.I→ L)
  (t:Bank)(hh:0<h)(hk:h≤131070)
  (hnodes:nodeRows t.shape=t.nodeRows)
  (hmoment:groupedPoleMoment t.shape.B t.shape.J≤t.poleMoment)
  (small:t.shape.B<K1.p)(W:ℕ)
  (hW:K1_14_1.rawWidthCond h t.shape W):
  K1_14_1.rawVolumeAt h t.shape W≤debit h t +
   ∑w∈range (W+1),Module.finrank FX (evaluated Crt word t.shape w):=by
 have hlocal:=P1_7_1_1.of_children P1_7_1_1_1.proof P1_7_1_1_2.proof
 have hvol:=P0_10_1.ambient_bound (by omega:h≤131071) t.shape W hW
 have hcontact:=P0_10_1.physical_bound h word t.shape W
 have hpole:=pole_bound hlocal hh (hk.trans_lt Dp) Crt word t.shape small W
 have hsum:=P1_7_1.telescope hk Crt word t.shape W
 have hphys:K1_14_1.physicalDebit t.shape=triangle t.shape.U*t.nodeRows:=by
  rw[←hnodes]
  unfold K1_14_1.physicalDebit nodeRows
  rw[Nat.mul_assoc]
 rw[hphys] at hcontact
 have hextra:=Nat.mul_le_mul_left (2*h*(t.shape.U+1)) hmoment
 unfold debit
 omega
def WidthGuard(t:Bank)(A h r:ℕ):Prop:=
 t.shape.B*(131071-h)<cutoffCount t.shape A h r
theorem crt_supply{h:ℕ}{D:PoleData h}(Crt:CRTLift D)(word:K1.I→ L)
  (t:Bank)(A r d c v:ℕ)(hh:0<h)(hk:h≤131070)(hd:0<d)
  (hnodes:nodeRows t.shape=t.nodeRows)
  (hmoment:groupedPoleMoment t.shape.B t.shape.J≤t.poleMoment)
  (small:t.shape.B<K1.p)(width:WidthGuard t A h r)
  (surplus:debit h t<gain t.shape A h r d c v):
  let N:=cutoffCount t.shape A h r
  (∑W∈range N,layerCost t.shape h N W d c v) <
   ∑W∈range N,Module.finrank FX (evaluated Crt word t.shape W):=by
 dsimp only
 let N:=cutoffCount t.shape A h r
 have hw:t.shape.B*(131071-h)<N:=width
 have hcomplete:N-1+1=N:=by omega
 have hf:=crt_rank_floor Crt word t hh hk hnodes hmoment small (N-1) (by
  intro q hq j _
  rw[hcomplete]
  exact(Nat.mul_le_mul_right _ hq).trans (hw.le.trans (Nat.le_add_right N j)))
 unfold K1_14_1.rawVolumeAt at hf
 rw[hcomplete] at hf
 have ht:=cutoff_total t.shape A h r d c v hh (by omega) hd
 dsimp only at ht
 change (∑W∈range N,layerCost t.shape h N W d c v)+gain t.shape A h r d c v =
  triangle t.shape.U*shapeSum t.shape (fun q j=>N+j-q*(131071-h)) at ht
 change (∑W∈range N,layerCost t.shape h N W d c v) <
  ∑W∈range N,Module.finrank FX (evaluated Crt word t.shape W)
 omega
theorem nonzero_of_supply{h:ℕ}{D:PoleData h}(Crt:CRTLift D)(word:K1.I→ L)
  (s:Shape)(N:ℕ)(supply:0 < ∑W∈range N,Module.finrank FX (evaluated Crt word s W)):
  ∃P∈evaluated Crt word s (N-1),P≠0:=by
 by_contra! hz
 have hall:(∑W∈range N,Module.finrank FX (evaluated Crt word s W))=0:=by
  apply sum_eq_zero
  intro W hW
  have hW':W≤N-1:=by have:=mem_range.mp hW;omega
  have hb:evaluated Crt word s W= ⊥ := by
   apply bot_unique
   intro P hP
   exact(Submodule.mem_bot FX).mpr
    (hz P (evaluated_mono Crt word rfl rfl rfl le_rfl hW' hP))
  rw[hb,finrank_bot]
 omega
theorem crt_avoiding_row{h:ℕ}{D:PoleData h}(Crt:CRTLift D)(word:K1.I→ L)
  (t:Bank)(A r d c v:ℕ)(hh:0<h)(hk:h≤131070)(hd:0<d)
  (hnodes:nodeRows t.shape=t.nodeRows)
  (hmoment:groupedPoleMoment t.shape.B t.shape.J≤t.poleMoment)
  (small:t.shape.B<K1.p)(smallSeed:t.shape.U<K1.p)(width:WidthGuard t A h r)
  (surplus:debit h t<gain t.shape A h r d c v)
  {G:Jet}(irr:Irreducible G)(seeded:UsesSeed G)
  (slope:d≤G.natDegree)(seed:v≤seedDegree G)(excess:G.natDegree+c≤jetDegree G):
  ∃Q∈evaluated Crt word t.shape (cutoffCount t.shape A h r-1), ¬ G∣Q:=by
 by_contra! shared
 let N:=cutoffCount t.shape A h r
 have supply:=crt_supply Crt word t A r d c v hh hk hd hnodes hmoment small width surplus
 obtain⟨P,hP,hnP⟩:=nonzero_of_supply Crt word t.shape N (lt_of_le_of_lt (Nat.zero_le _) supply)
 have hpc (j i:ℕ):((P.coeff j).coeff i).totalDegree≤t.shape.U:=by
  by_cases hz:((P.coeff j).coeff i)=0
  · simp[hz]
  · exact(evaluated_shape Crt word hP j i hz).2.2
 obtain⟨Q,hQ,hAvoid⟩:=PowerLayers.avoiding_row t.shape h N d c v hh
  (evaluated Crt word t.shape) G P irr (hd.trans_le slope) seeded hnP (shared P hP)
  smallSeed hpc slope seed excess
  (fun _ _ _ hR=>evaluated_shape Crt word hR)
  (fun W _ R hR hnR=>P0_10_1.leading_bound hh hk Crt word t.shape W R hR hnR)
  (fun _ _ _ hR i a hshift=>evaluated_mono Crt word rfl rfl rfl le_rfl hshift
   (P0_10_1.evaluated_shift Crt word hR i a))
  supply
 exact hAvoid (shared Q hQ)
def signedWidth(s:Shape)(A h r q j i:ℕ):ℤ:=
 (s.m:ℤ)*A+j-(131071-(h:ℤ))*q-2*(h:ℤ)*(r+i)
theorem width_cast(s:Shape)(A h r q j i:ℕ)(hk:h≤131071):
  ((s.m*A+j-q*(131071-h)-2*h*(r+i):ℕ):ℤ) =
   max 0 (signedWidth s A h r q j i):=by
 rw[Nat.sub_sub]
 have he:(↑(s.m*A+j:ℕ):ℤ)-(↑(q*(131071-h)+2*h*(r+i):ℕ):ℤ) =
   signedWidth s A h r q j i:=by
  simp only[signedWidth,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hk]
  ring
 generalize s.m*A+j=x at *
 generalize q*(131071-h)+2*h*(r+i)=y at *
 by_cases hxy:y≤x
 · rw[Int.ofNat_sub hxy,he,max_eq_right (by omega)]
 · have hz:x-y=0:=Nat.sub_eq_zero_of_le (by omega)
   rw[hz,Int.ofNat_zero,max_eq_left (by omega)]
private theorem weighted_convex(s:Shape)(A h r q j i c:ℕ)(hk:h+2≤131071):
  let f:=fun h=>((c*(s.m*A+j-q*(131071-h)-2*h*(r+i)):ℕ):ℤ)
  f (h+1)+f (h+1)≤f h+f (h+2):=by
 dsimp only
 simp only[Nat.cast_mul,width_cast s A h r q j i (by omega),
  width_cast s A (h+1) r q j i (by omega),width_cast s A (h+2) r q j i hk, ←mul_add]
 apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg c)
 by_cases hn:signedWidth s A (h+1) r q j i≤0
 · rw[max_eq_left hn,zero_add]
   exact add_nonneg (le_max_left _ _) (le_max_left _ _)
 · rw[max_eq_right (le_of_not_ge hn)]
   have hlin:signedWidth s A (h+1) r q j i+signedWidth s A (h+1) r q j i =
     signedWidth s A h r q j i+signedWidth s A (h+2) r q j i:=by
    simp only[signedWidth,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring
   rw[hlin]
   exact add_le_add (le_max_right _ _) (le_max_right _ _)
def surplus(t:Bank)(A h r d c v:ℕ):ℤ:=
 (gain t.shape A h r d c v:ℤ)-(debit h t:ℤ)
theorem surplus_convex(t:Bank)(A h r d c v:ℕ)(hk:h+2≤131071):
  surplus t A (h+1) r d c v+surplus t A (h+1) r d c v ≤
   surplus t A h r d c v+surplus t A (h+2) r d c v:=by
 have hg:(gain t.shape A (h+1) r d c v:ℤ)+gain t.shape A (h+1) r d c v ≤
   (gain t.shape A h r d c v:ℤ)+gain t.shape A (h+2) r d c v:=by
  simp only[gain,shapeSum,coordinateGain,Nat.cast_sum, ←sum_add_distrib]
  apply sum_le_sum
  intro q _
  apply sum_le_sum
  intro j _
  apply sum_le_sum
  intro i _
  exact weighted_convex t.shape A h r q j i _ hk
 have hd:(debit (h+1) t:ℤ)+debit (h+1) t=(debit h t:ℤ)+debit (h+2) t:=by
  simp only[debit,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  ring
 unfold surplus
 omega
theorem surplus_positive(t:Bank)(A lo h r d c v:ℕ)(hl:lo≤h)(hk:h≤131070)
  (positive:0<surplus t A lo r d c v)
  (increasing:surplus t A lo r d c v≤ surplus t A (lo+1) r d c v):
  debit h t<gain t.shape A h r d c v:=by
 have inc:=rise_of_convex (f:=fun n=>surplus t A n r d c v)
  (fun n hn=>surplus_convex t A n r d c v (by omega)) hl increasing
 have hp:=positive.trans_le inc.1
 unfold surplus at hp
 omega
theorem width_at_height(t:Bank)(A lo h r:ℕ)(hl:lo≤h)(hk:h≤131071)
  (hs:2*r≤t.shape.B)(hw:WidthGuard t A lo r):
  WidthGuard t A h r:=by
 unfold WidthGuard cutoffCount at *
 have hl':lo≤131071:=hl.trans hk
 have z:=Nat.mul_le_mul_left (h-lo) hs
 have hlip:t.shape.B*(131071-h)+2*h*r ≤
   t.shape.B*(131071-lo)+2*lo*r:=by
  have h₁:131071-h+(h-lo)=131071-lo:=by omega
  have h₂:lo+(h-lo)=h:=by omega
  have h₁':=congrArg (t.shape.B * ·) h₁
  have h₂':=congrArg (fun n:ℕ=>2*n*r) h₂
  simp only[Nat.mul_add,Nat.add_mul] at h₁' h₂'
  rw[Nat.mul_comm t.shape.B (h-lo)] at h₁'
  rw[Nat.mul_comm (2*(h-lo)) r, ←Nat.mul_assoc r 2 (h-lo),
   Nat.mul_comm r 2,Nat.mul_comm (2*r) (h-lo)] at h₂'
  omega
 omega
end Lower6960.HelperSource
end Merged_R6960HelperSource
section Merged_R6960HelperSourceArithmetic
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
namespace Lower6960.HelperSource
open Finset
open K1_14 (Shape shapeSum slots)
open P1_7 (Bank debit)
open P1_7_5 (kept)
open P1_7_6 (linearEnd lt_linearEnd)
open P1_7_1_3 (evaluate evaluate_eq)
open P1_7_6 (slots_anti)
def clippedSum(base step bound cap:ℕ):ℕ:=
 let len:=linearEnd base step bound cap
 len*bound-(len*base+step*(len*(len-1)/2))
theorem clippedSum_eq(base step bound cap:ℕ):
  clippedSum base step bound cap= ∑a∈range cap,(bound-(base+step*a)):=by
 let len:=linearEnd base step bound cap
 have hle:len≤cap:=by
  by_contra! bad
  exact(lt_linearEnd base step bound cap cap).mp bad |>.1.false
 rw[←sum_subset (range_mono hle) (f:=fun a=>bound-(base+step*a)) (by
  intro a ha hna
  apply Nat.sub_eq_zero_of_le
  have hn:=fun h=>hna (mem_range.mpr ((lt_linearEnd base step bound cap a).mpr
   ⟨mem_range.mp ha,h⟩))
  exact Nat.le_of_not_gt hn)]
 have hadd:(∑a∈range len,(bound-(base+step*a))) +
   (∑a∈range len,(base+step*a))=len*bound:=by
  rw[←sum_add_distrib]
  calc
   _= ∑_∈range len,bound:=by
    apply sum_congr rfl
    intro a ha
    exact Nat.sub_add_cancel ((lt_linearEnd base step bound cap a).mp (mem_range.mp ha)).2.le
   _=_:=by simp
 rw[sum_add_distrib, ←mul_sum,sum_const,card_range,nsmul_eq_mul,Finset.sum_range_id] at hadd
 change len*bound-(len*base+step*(len*(len-1)/2))=_
 exact(Nat.eq_sub_of_add_eq hadd).symm
private def boxPhase(s:Shape)(A h r d c v δ q j:ℕ):ℕ:=
 ∑i∈range (s.J/d+1),
  if j≤q∧(i+δ)*d≤j∧q+(i+δ)*c≤s.B then
   slots s.U ((i+δ)*v)*(s.m*A+j-q*(131071-h)-2*h*(r+i))
  else 0
private theorem coordinate_phases(s:Shape)(A h r d c v q j:ℕ)
  (hd:0<d)(hq:q≤s.B)(hjq:j≤q)(hj:j≤s.J):
  coordinateGain s A h r d c v q j+boxPhase s A h r d c v 1 q j =
   boxPhase s A h r d c v 0 q j:=by
 let K:=orderCap s d c q j
 let C:=kept s.U v K
 let w:=fun i=>s.m*A+j-q*(131071-h)-2*h*(r+i)
 have hphase (δ:ℕ):boxPhase s A h r d c v δ q j =
   ∑i∈range (s.J/d+1),C (i+δ)*w i:=by
  apply sum_congr rfl
  intro i _
  simp only[C,K,w,kept,le_orderCap s hd hq,hjq,true_and,ite_mul,zero_mul]
 have hmono:Antitone C:=by
  intro i l hi
  by_cases hl:l≤K
  · simp only[C,kept,ite_eq_left hl,ite_eq_left (hi.trans hl)]
    exact slots_anti _ (Nat.mul_le_mul_right _ hi)
  · simp[C,kept,hl]
 have hK:K≤ s.J/d:=by
  have h:=((le_orderCap s hd hq).mp (le_rfl (a:=K))).1.trans hj
  exact(Nat.le_div_iff_mul_le hd).mpr h
 have hsum:coordinateGain s A h r d c v q j =
   ∑i∈range (s.J/d+1),(C i-C (i+1))*w i:=by
  apply sum_subset (range_mono (Nat.succ_le_succ hK))
  intro i _ hi
  have hi':¬ i≤K:=by
   intro h
   exact hi (mem_range.mpr (Nat.lt_succ_of_le h))
  have hi'':¬ i+1≤K:=by omega
  change (C i-C (i+1))*w i=0
  simp only[C,kept,ite_eq_right hi',ite_eq_right hi'',Nat.sub_self,Nat.zero_mul]
 rw[hsum,hphase 1,hphase 0, ←sum_add_distrib]
 apply sum_congr rfl
 intro i _
 rw[←Nat.add_mul,Nat.sub_add_cancel (hmono (Nat.le_succ i)),Nat.add_zero]
def column(s:Shape)(A h r c i δ j:ℕ):ℕ:=
 clippedSum (j*(131071-h)+2*h*(r+i)) (131071-h) (s.m*A+j)
  (s.B+1-(i+δ)*c-j)
theorem column_eq(s:Shape)(A h r c i δ j:ℕ):
  column s A h r c i δ j =
   ∑q∈Ico j (s.B+1-(i+δ)*c),(s.m*A+j-q*(131071-h)-2*h*(r+i)):=by
 rw[column,clippedSum_eq,sum_Ico_eq_sum_range]
 apply sum_congr rfl
 intro a _
 have h:=Nat.add_mul j a (131071-h)
 rw[Nat.sub_sub,h]
 congr 1
 ring
def phaseLayer(s:Shape)(A h r d c v δ i:ℕ):ℕ:=
 slots s.U ((i+δ)*v) *
  evaluate (fun a=>column s A h r c i δ ((i+δ)*d+a)) (s.J+1-(i+δ)*d)
def compressedPhase(s:Shape)(A h r d c v δ:ℕ):ℕ:=
 evaluate (phaseLayer s A h r d c v δ) (s.J/d+1)
private theorem sum_boxPhase(s:Shape)(A h r d c v δ:ℕ):
  (∑q∈range (s.B+1), ∑j∈range (s.J+1),boxPhase s A h r d c v δ q j) =
   compressedPhase s A h r d c v δ:=by
 unfold boxPhase compressedPhase
 rw[evaluate_eq]
 conv_lhs=>
  enter [2,q]
  rw[sum_comm]
 rw[sum_comm]
 apply sum_congr rfl
 intro i _
 rw[sum_comm,phaseLayer,evaluate_eq, ←sum_Ico_eq_sum_range,mul_sum]
 have hfilter:(range (s.J+1)).filter ((i+δ)*d≤ ·)=Ico ((i+δ)*d) (s.J+1):=by
  ext j;simp[and_comm]
 rw[←hfilter,sum_filter]
 apply sum_congr rfl
 intro j _
 by_cases hj:(i+δ)*d≤j
 · rw[ite_eq_left hj,column_eq,mul_sum]
   have hqfilter:
     (range (s.B+1)).filter (fun q=>j≤q∧q+(i+δ)*c≤s.B) =
      Ico j (s.B+1-(i+δ)*c):=by
    ext q
    simp only[mem_filter,mem_range,mem_Ico]
    omega
   simp only[hj,true_and]
   rw[←sum_filter,hqfilter]
 · simp[hj]
theorem gain_eq_compressed(s:Shape)(A h r d c v:ℕ)(hd:0<d):
  gain s A h r d c v =
   compressedPhase s A h r d c v 0-compressedPhase s A h r d c v 1:=by
 have hbox (δ q:ℕ):
   (∑j∈range (s.J+1),boxPhase s A h r d c v δ q j) =
    ∑j∈range (min q s.J+1),boxPhase s A h r d c v δ q j:=by
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ (min_le_right _ _)))
  intro j hj hnot
  have hn:¬ j≤q:=by
   simp only[mem_range,Nat.lt_succ_iff,le_min_iff] at hj hnot
   omega
  simp[boxPhase,hn]
 apply Nat.eq_sub_of_add_eq
 rw[←sum_boxPhase, ←sum_boxPhase]
 simp only[hbox,gain,shapeSum, ←sum_add_distrib]
 apply sum_congr rfl
 intro q hq
 apply sum_congr rfl
 intro j hj
 have hj':=Nat.le_of_lt_succ (mem_range.mp hj)
 exact coordinate_phases s A h r d c v q j hd (Nat.le_of_lt_succ (mem_range.mp hq))
  (hj'.trans (min_le_left _ _)) (hj'.trans (min_le_right _ _))
end Lower6960.HelperSource
end Merged_R6960HelperSourceArithmetic
end Merged_R6960HelperSourceArithmetic
section Merged_HighCore82258ScheduleData
section Merged_HighCore82268JointRankBase
namespace HighCore82268JointRank
open Finset
open K1_14_2 (Ambient)
open P1_7_4 (Mass dotQ massQ weightedBill bill_bound)
theorem fixed_fee_linear(L mu tau pivot:ℚ)(hL:0≤L)(hmu:0≤ mu)
  (htau:0≤tau)(htau':tau≤1){B J Bmax Jmax:ℕ}
  (hJB:J≤B)(hB:B≤Bmax)(hJ:J≤Jmax):
  let a:=mu+2*L*(B-1:ℕ)
  let v:=min a (L*(2*J-1:ℕ))
  ((((B-J:ℕ):ℚ)*v+J*a).ceil.toNat+B^2:ℕ) ≤
   ((4*L*Bmax*tau+mu-4*L*pivot)*J+(4*L*Jmax*(1-tau)+Bmax)*B+2*L*pivot^2+1:ℚ):=by
 dsimp only
 let a:=mu+2*L*(B-1:ℕ)
 let v:=min a (L*(2*J-1:ℕ))
 let q:ℚ:=((B-J:ℕ):ℚ)*v+J*a
 have ha:0≤a:=by dsimp[a];positivity
 have hv:0≤v:=le_min ha (by positivity)
 have hq:0≤q:=by dsimp[q];positivity
 have hb0:(0:ℚ)≤B:=Nat.cast_nonneg _
 have hj0:(0:ℚ)≤J:=Nat.cast_nonneg _
 have hb:(B:ℚ)≤Bmax:=by exact_mod_cast hB
 have hj:(J:ℚ)≤Jmax:=by exact_mod_cast hJ
 have hqceil:0≤q.ceil:=by
  have h:(0:ℚ)≤(q.ceil:ℚ):=hq.trans Rat.le_ceil
  exact_mod_cast h
 have hc:((q.ceil.toNat:ℕ):ℚ)≤q+1:=by
  rw[←Int.cast_natCast,Int.toNat_of_nonneg hqceil]
  exact Rat.ceil_lt.le
 have hva:v≤2*L*J:=by
  have hd:((2*J-1:ℕ):ℚ)≤2*J:=by exact_mod_cast Nat.sub_le (2*J) 1
  exact(min_le_right _ _).trans (by nlinarith only[mul_le_mul_of_nonneg_left hd hL])
 have haa:a≤ mu+2*L*B:=by
  have hd:((B-1:ℕ):ℚ)≤B:=by exact_mod_cast Nat.sub_le B 1
  dsimp[a]
  nlinarith only[mul_le_mul_of_nonneg_left hd hL]
 have hfirst:((B-J:ℕ):ℚ)*v≤((B:ℚ)-J)*(2*L*J):=by
  rw[Nat.cast_sub hJB]
  exact mul_le_mul_of_nonneg_left hva (sub_nonneg.mpr (by exact_mod_cast hJB))
 have hsecond:=mul_le_mul_of_nonneg_left haa hj0
 have hq':q≤4*L*B*J+mu*J-2*L*J^2:=by
  dsimp[q]
  linarith only[hfirst,hsecond]
 have hleft:=mul_le_mul_of_nonneg_left hb (show 0≤4*L*tau*J by positivity)
 have hright:=mul_le_mul_of_nonneg_left hj
  (show 0≤4*L*(1-tau)*B by positivity)
 have hsq:=mul_le_mul_of_nonneg_left hb hb0
 have htan: -2*L*(J:ℚ)^2≤ -4*L*pivot*J+2*L*pivot^2:=by
  nlinarith only[mul_nonneg hL (sq_nonneg ((J:ℚ)-pivot))]
 change ((q.ceil.toNat+B^2:ℕ):ℚ)≤_
 push_cast
 nlinarith only[hq',hc,hleft,hright,hsq,htan]
end HighCore82268JointRank
end Merged_HighCore82268JointRankBase
section Merged_HighCore82258ScheduleData
set_option autoImplicit true
set_option maxRecDepth 18000
set_option autoImplicit true
set_option maxHeartbeats 2000000
section
namespace HighCore82258_3
noncomputable section
open Polynomial
open K1_14 (Shape Jet Seeds FX Banks atX jetAt seedHasse graphEval)
open K1_14_2 (Ambient ODE OnJet)
open K1_14_2_2 (Active Fits FixedPart ODECaps fixedOn mass sectionDegree weight dot)
open K1_14_2_2_4 (pairCap residualShape highCap highScale)
open scoped BigOperators Classical
export P1_7_4 (Mass massQ dotQ pairMinSeed cornerBound pairedCap PairedMass degreeVector introWeight introJump envelope running weightedBill ODEGuard)
end
end HighCore82258_3
end
end Merged_HighCore82258ScheduleData
end Merged_HighCore82258ScheduleData
section Merged_HighCore82258PrefixProcess
section Merged_HighCore82258UpperGeometry
set_option autoImplicit true
section
set_option autoImplicit false
namespace HighCore82258Upper_3
noncomputable section
open P1 (K I node)
open K1_14 (FX Equation Seeds atX graphEval seedEmbedding)
open K1_14_6_1 (Dx)
open Polynomial (eval₂RingHom)
abbrev JetRing:=Polynomial Equation
instance jetCommRing:CommRing JetRing:= @AddMonoidAlgebra.commRing Equation ℕ inferInstance _
open scoped BigOperators
end
end HighCore82258Upper_3
end
end Merged_HighCore82258UpperGeometry
section Merged_HighCore82258PrefixProcess
set_option autoImplicit true
set_option maxRecDepth 18000
set_option maxHeartbeats 3200000
section
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 10
namespace HighCore82258_3
noncomputable section
open Polynomial
open HighCore82258 (Stage)
open K1_14 (Shape Banks Jet Equation jetAt seedHasse seedEmbedding)
open K1_14_2 (Ambient OnJet jetMarkHom toJet eval_toJet CoordinateRing SeedField JetSeedSection JetYSection ODE)
open K1_14_2_2 (Active dual orderOn FixedPart ODECaps fixedOn RowCaps CutCover sectionDegree weight dot joinCuts joinCuts_cost sum_dot emptyCut mass)
open K1_14_2_2_3
open K1_14_2_2_7
open K1_14_2_2_3 (specialize_shiftedWord shift_word)
open scoped BigOperators Classical
theorem envelope_caps{s:Stage}{P:Jet}
  (hb:s.free.shape.J≤ s.free.shape.B)(hc:s.moving.shape.J≤ s.moving.shape.B)
  (hP:RowCaps P s.free.shape∨RowCaps P s.moving.shape):RowCaps P (envelope s):=by
 have ha:s.free.shape.B≤(envelope s).B:=
  (Nat.sub_add_cancel hb).symm.trans_le
   (Nat.add_le_add (le_max_left _ _) (le_max_left _ _))
 have hd:s.moving.shape.B≤(envelope s).B:=
  (Nat.sub_add_cancel hc).symm.trans_le
   (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))
 intro j i h
 rcases hP with hp | hp
 · obtain⟨hg,hj,hu⟩:=hp j i h
   exact⟨hg.trans ha,hj.trans (le_max_left _ _),hu.trans (le_max_left _ _)⟩
 · obtain⟨hg,hj,hu⟩:=hp j i h
   exact⟨hg.trans hd,hj.trans (le_max_right _ _),hu.trans (le_max_right _ _)⟩
end
end HighCore82258_3
end
end Merged_HighCore82258PrefixProcess
end Merged_HighCore82258PrefixProcess
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
section Merged_KoalaRectPoleLocal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace KoalaRectPole
noncomputable section
open Polynomial
open K1_14 (Shape)
open K1_14_1 (jetConstant otherBlock)
open K1_14_1_7 K1_14_1_7_2
open P1_7_1 (columnCount groupedPoleMoment poleRows)
open P1_7_1_1 (Column Offset Pivot bounded_pole_minors firstJet input outputLength pascal_spans poleMatrix polynomialTest polynomialTests_to_poleMatrix rowIndex rowIndex_sum)
open scoped BigOperators Matrix Polynomial
open P1_7_1_1 (polynomialTest_apply side_degrees)
def RectSupport{F:Type} [CommSemiring F](U:Fin 2→ℕ)(P:TrueSource F):Prop:=
 ∀j i a e,sourceCoeff P j i a e≠0→ ∀z,e z≤U z
def rectWindow{F:Type} [Field F](U:Fin 2→ℕ)(d:ℕ)(side:Fin 2)(g:Seed F):Prop:=
 ∀z,g.degreeOf z≤U z+if z=side then d else 0
theorem rect_map{R S:Type} [CommSemiring R][CommSemiring S](f:R →+* S)
  {U:Fin 2→ℕ}{P:TrueSource R}(hP:RectSupport U P):
  RectSupport U (mapSource f P):=by
 intro j i a e hne
 apply hP j i a e
 intro hz
 apply hne
 simpa[sourceCoeff,mapSource,Polynomial.coeff_map,MvPolynomial.coeff_map] using
  (congrArg f hz).trans (map_zero f)
theorem rect_combination{F ι:Type} [Field F][Fintype ι]
  {U:Fin 2→ℕ}{P:ι→TrueSource F}(hP:∀k,RectSupport U (P k))(v:ι→F):
  RectSupport U (Fintype.linearCombination F P v):=by
 intro j i a e hne z
 by_contra hbad
 apply hne
 change readCoeff j i a e (Fintype.linearCombination F P v)=0
 rw[Fintype.linearCombination_apply,map_sum]
 refine Finset.sum_eq_zero fun k _=> ?_
 have he:sourceCoeff (P k) j i a e=0:=by
  by_contra hz
  exact hbad (hP k j i a e hz z)
 rw[map_smul]
 change v k•sourceCoeff (P k) j i a e=0
 rw[he,smul_zero]
private theorem taylor_coordinate{F:Type} [Field F](α:F)(P:TrueSource F)
  {U:Fin 2→ℕ}(hP:RectSupport U P)(j i t:ℕ)(z:Fin 2):
  (inputTaylorCoeff α j i t P).degreeOf z≤U z:=by
 have hc (a:ℕ):(((P.coeff j).coeff i).coeff a).degreeOf z≤U z:=by
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro e he
  exact hP j i a e (MvPolynomial.mem_support_iff.mp he) z
 rw[inputTaylorCoeff_apply,inputTaylor,taylor_coeff,eval_eq_sum_range]
 refine(MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _=> ?_)
 rw[hasseDeriv_coeff]
 have he:
   ((k+t).choose t:Seed F)*((P.coeff j).coeff i).coeff (k+t) *
     (algebraMap F (Seed F) α)^k =
    MvPolynomial.C (((k+t).choose t:F)*α^k) *
     ((P.coeff j).coeff i).coeff (k+t):=by
  simp only[MvPolynomial.algebraMap_eq,map_mul,map_pow,map_natCast]
  ring
 rw[he]
 exact(MvPolynomial.degreeOf_mul_le _ _ _).trans
  (by simpa only[MvPolynomial.degreeOf_C,zero_add] using hc (k+t))
theorem polynomialTest_rect{F:Type} [Field F]{s:Shape}{t:Offset s}
  (α:F)(side:Fin 2)(v:Column s t→(Polynomial F)){U:Fin 2→ℕ}{d:ℕ}
  (hd:∀u,(v u).natDegree≤d){P:TrueSource F}(hP:RectSupport U P):
  rectWindow U d side (polynomialTest α side v P):=by
 intro z
 rw[polynomialTest_apply]
 refine(MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun u _=> ?_)
 refine(MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
 have hg:(input α u P).degreeOf z≤U z:=taylor_coordinate α P hP _ _ _ _
 have hf:=side_degrees side (v u)
 by_cases hz:z=side
 · rw[ite_eq_left hz]
   have hv:=(MvPolynomial.degreeOf_le_totalDegree ((v u).toMvPolynomial side) z).trans
    (hf.2.trans (hd u))
   exact(Nat.add_le_add hv hg).trans_eq (Nat.add_comm _ _)
 · have ho:z= otherBlock side:=by fin_cases z<;>fin_cases side<;>simp_all[otherBlock]
   have hv:((v u).toMvPolynomial side).degreeOf z≤0:=ho.symm ▸ hf.1
   simpa only[ite_eq_right hz,zero_add,add_zero] using Nat.add_le_add hv hg
def LocalTests:Prop:=
 ∀(F:Type) [Field F] [CharP F K1.p] (s:Shape),
  s.B<K1.p→ ∀(U:Fin 2→ℕ) (H:(Polynomial F)) (lift:(Polynomial (SeedFrac F)))
   (α:F)(side:Fin 2)(a b c:F),
   H.eval α=0→H.derivative.eval α≠0→ b≠0 →
   lift.eval (algebraMap F (SeedFrac F) α)=residue side a b c →
   ∃d:Fin (poleRows s)→ℕ,
    (∑r,d r)≤groupedPoleMoment s.B s.J ∧
    ∃tests:Fin (poleRows s)→TrueSource F →ₗ[F] Seed F,
     (∀r P,RectSupport U P→ rectWindow U (d r) side (tests r P)) ∧
     ∀P,Shaped s P→(∀r,tests r P=0) →
      (jetConstant ((Polynomial.X (R:=SeedFrac F) -
        Polynomial.C (algebraMap F (SeedFrac F) α))^(s.B+s.J)):
       JetPolys (SeedFrac F))∣forward H lift P
theorem local_of_children(hLocal:P1_7_1_1.c1)(hBasis:P1_7_1_1.c2):LocalTests:=by
 classical
 intro F _ _ s _ U H lift α side a b c hH _ hb hz
 have hRows (t:Offset s):=
  hBasis F (Pivot s t) (Column s t) _ _ (bounded_pole_minors F s t a b c hb)
 choose Q L d hL hdeg hsum using hRows
 let tests (t:Offset s) (r:Pivot s t):=polynomialTest α side (Q t r)
 let e:=rowIndex s
 refine⟨fun k=>d (e k).1 (e k).2,rowIndex_sum s d hsum,
  fun k=>tests (e k).1 (e k).2, ?_, ?_⟩
 · intro k P hP
   exact polynomialTest_rect α side _ (hdeg _ _) hP
 · intro P hP hzero
   have ht (t:Offset s) (r:Pivot s t):tests t r P=0:=by
    let testAt (k:Σ t:Offset s,Pivot s t):=tests k.1 k.2 P
    have hk:testAt (e (e.symm ⟨t,r⟩))=0:=hzero (e.symm ⟨t,r⟩)
    rw[e.apply_symm_apply] at hk
    exact hk
   let z:=residue side a b c
   have hslots:=hLocal F s α z
    (fun t q=>pascal_spans (SeedFrac F) (firstJet s t) (columnCount s.B s.J t.val q.val)
     (outputLength s t q)) P hP
    (fun t=>polynomialTests_to_poleMatrix t α side a b c P (Q t) (L t) (hL t) (ht t))
   have hd:=K1_14_1_7_2_2.proof F s (localSlots s α z P) hslots
   rw[←K1_14_1_7_2_1.proof F s α z P hP] at hd
   exact transfer_dvd H lift α z (s.B+s.J) P hH hz
    (linear_pole_dvd α z (s.B+s.J) P hd)
theorem local_tests:LocalTests:=
 local_of_children P1_7_1_1_1.proof P1_7_1_1_2.proof
end
end KoalaRectPole
end Merged_KoalaRectPoleLocal
section Merged_KoalaRectPole
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 16
namespace KoalaRectPole
noncomputable section
open Polynomial
open K1_14 (L Shape)
open K1_14_1 K1_14_1_7 K1_14_1_7_3
open P1 (K I)
open P1_7_1 (groupedPoleMoment poleRows)
open scoped BigOperators Polynomial
open K1_14_1_7 (poleTest_of_local)
def poleDebit(h:ℕ)(s:Shape)(U:Fin 2→ℕ):ℕ:=
 2*h*poleRows s*((U 0+1)*(U 1+1)) +
  h*(U 0+U 1+2)*groupedPoleMoment s.B s.J
private abbrev Slots(U:Fin 2→ℕ)(d:ℕ)(side:Fin 2):=
 ∀z:Fin 2,Fin (U z+(if z=side then d else 0)+1)
private def slotExponent{U:Fin 2→ℕ}{d:ℕ}{side:Fin 2}(k:Slots U d side):Exponent:=
 Finsupp.equivFunOnFinite.symm (fun z=>(k z).val)
private theorem read_rect_window(F:Type)[Field F](U:Fin 2→ℕ)(d:ℕ)(side:Fin 2):
  ∃read:Seed F →ₗ[F] (Slots U d side→F),
   ∀g,rectWindow U d side g→ read g=0→ g=0:=by
 let read:Seed F →ₗ[F] (Slots U d side→F):=
  LinearMap.pi fun k=>MvPolynomial.lcoeff F (slotExponent k)
 refine⟨read, ?_⟩
 intro g hg hzero
 apply MvPolynomial.ext
 intro e
 simp only[AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
 by_contra hn
 have he (z:Fin 2):e z≤U z+if z=side then d else 0:=
  (MvPolynomial.le_degreeOf_of_mem_support z (MvPolynomial.mem_support_iff.mpr hn)).trans (hg z)
 let k:Slots U d side:=fun z=>⟨e z,Nat.lt_succ_of_le (he z)⟩
 have hz:=congrFun hzero k
 change g.coeff (Finsupp.equivFunOnFinite.symm (fun z=>e z))=0 at hz
 exact hn ((Finsupp.equivFunOnFinite.symm_apply_apply e) ▸ hz)
private theorem slots_card(U:Fin 2→ℕ)(d:ℕ)(side:Fin 2):
  Fintype.card (Slots U d side) =
   (U 0+1)*(U 1+1)+(U (otherBlock side)+1)*d:=by
 rw[Fintype.card_pi]
 simp only[Fintype.card_fin,Fin.prod_univ_two]
 fin_cases side<;>simp[otherBlock]<;>ring
private abbrev ScalarRows{h:ℕ}(s:Shape)(U:Fin 2→ℕ)
  (side:Fin (2*h)→Fin 2)(d:Fin (2*h)→Fin (poleRows s)→ℕ):=
 Σ t:Fin (2*h),Σ r:Fin (poleRows s),Slots U (d t r) (side t)
private theorem scalar_rows_card_le{h:ℕ}{F:Type} [Field F]{H:(Polynomial F)}
  {lift:(Polynomial (SeedFrac F))}(G:SimplePoles h H lift)(hG:Balanced G)(s:Shape)
  (U:Fin 2→ℕ)(d:Fin (2*h)→Fin (poleRows s)→ℕ)
  (hd:∀t,(∑r,d t r)≤groupedPoleMoment s.B s.J):
  Fintype.card (ScalarRows s U G.side d)≤poleDebit h s U:=by
 classical
 simp only[ScalarRows,Fintype.card_sigma,slots_card]
 let base:=(U 0+1)*(U 1+1)
 let moment:=groupedPoleMoment s.B s.J
 calc
  (∑t:Fin (2*h), ∑r:Fin (poleRows s),(base+(U (otherBlock (G.side t))+1)*d t r)) ≤
    ∑t:Fin (2*h),(poleRows s*base+(U (otherBlock (G.side t))+1)*moment):=by
   apply Finset.sum_le_sum
   intro t _
   rw[Finset.sum_add_distrib]
   simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
   rw[←Finset.mul_sum]
   exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hd t)) _
  _=poleDebit h s U:=by
   obtain⟨e,he⟩:=hG
   simp_rw [he]
   rw[e.sum_comp (fun p=>poleRows s*base+(U (otherBlock p.1)+1)*moment),
    Fintype.sum_prod_type,Fin.sum_univ_two]
   simp only[show otherBlock (0:Fin 2)=1 by decide,
    show otherBlock (1:Fin 2)=0 by decide]
   simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
   change h*(poleRows s*base+(U 1+1)*moment) +
    h*(poleRows s*base+(U 0+1)*moment)=poleDebit h s U
   dsimp[base,moment,poleDebit]
   ring
private theorem simple_rank_le{F ι:Type} [Field F][CharP F K1.p][Fintype ι]{h:ℕ}
  {H:(Polynomial F)}{lift:(Polynomial (SeedFrac F))}(G:SimplePoles h H lift)(hG:Balanced G)
  (s:Shape)(hs:s.B<K1.p)(U:Fin 2→ℕ)(P:ι→TrueSource F)
  (hP:∀k,Shaped s (P k))(hrect:∀k,RectSupport U (P k))
  {n:ℕ}(M:Matrix (Fin n) ι F)
  (hM:∀v,M.mulVec v=0↔PoleTest s H lift (Fintype.linearCombination F P v)):
  M.rank≤poleDebit h s U:=by
 classical
 have ht (t:Fin (2*h)):=local_tests F s hs U H lift (G.root t) (G.side t) (G.a t) (G.b t) (G.c t)
  (G.vanishes t) (G.simple t) (G.b_ne t) (G.centre t)
 choose d hd tests hwindow htest using ht
 have hread (t:Fin (2*h)) (r:Fin (poleRows s)):=read_rect_window F U (d t r) (G.side t)
 choose read hread using hread
 let f:(ι→F) →ₗ[F] (ScalarRows s U G.side d→F):=
  LinearMap.pi fun r=>
   ((LinearMap.proj r.2.2).comp (read r.1 r.2.1)).comp
    ((tests r.1 r.2.1).comp (Fintype.linearCombination F P))
 have hker:LinearMap.ker f≤LinearMap.ker M.mulVecLin:=by
  intro v hv
  apply LinearMap.mem_ker.mpr
  apply(hM v).mpr
  apply poleTest_of_local s G
  intro t
  apply htest t _ (shaped_combination hP v)
  intro r
  apply hread t r _ (hwindow t r _ (rect_combination hrect v))
  funext k
  exact congrFun (LinearMap.mem_ker.mp hv) ⟨t,r,k⟩
 have hn:=Submodule.finrank_mono hker
 have hr:Module.finrank F (LinearMap.range f)≤poleDebit h s U:=by
  refine(LinearMap.range f).finrank_le.trans ?_
  rw[Module.finrank_pi]
  exact scalar_rows_card_le G hG s U d hd
 have hf:=f.finrank_range_add_finrank_ker
 have hm:=M.mulVecLin.finrank_range_add_finrank_ker
 unfold Matrix.rank
 omega
theorem pole_bound{h:ℕ}(hpos:0<h)(hchar:h<K1.p){D:PoleData h}
  (Crt:CRTLift D)(word:I→ L)(s:Shape)(hs:s.B<K1.p)(W:ℕ)
  (U:Fin 2→ℕ)(R:Submodule L Source)(hR:∀P∈R,RectSupport U P):
  Module.finrank L (contacted h word s W⊓R:Submodule L Source)≤poleDebit h s U +
   Module.finrank L (complete Crt word s W⊓R:Submodule L Source):=by
 classical
 obtain⟨E,hE⟩:=balanced_deformation hpos hchar D Crt
 let A:Submodule L Source:=contacted h word s W⊓R
 let B:Submodule L Source:=complete Crt word s W⊓R
 let _:Module.Finite L (contacted h word s W):=contacted_finite h word s W
 let hA:A≤contacted h word s W:=inf_le_left
 let _:Module.Finite L A:=Module.Finite.of_injective
  (Submodule.inclusion hA) (Submodule.inclusion_injective hA)
 let hBA:B≤A:=inf_le_inf inf_le_left le_rfl
 let _:Module.Finite L B:=Module.Finite.of_injective
  (Submodule.inclusion hBA) (Submodule.inclusion_injective hBA)
 let d:=Module.finrank L A
 let basis:=Module.finBasis L A
 let P:Fin d→ Source:=fun k=>basis k
 have hP (k:Fin d):Shaped s (P k):=contacted_shaped (basis k).property.1
 have hrect (k:Fin d):RectSupport U (P k):=hR _ (basis k).property.2
 obtain⟨n,M,hspecial,hg⟩:=K1_14_1_7_4.proof E s (Fin d) P hP
 let embed:=genericPoint.comp (Polynomial.C (R:=L))
 let _:CharP L K1.p:=charP_of_injective_ringHom (algebraMap K L).injective K1.p
 let _:CharP GenericField K1.p:=
  charP_of_injective_ringHom (f:=embed) (generic_injective.comp Polynomial.C_injective) K1.p
 have hgen:=simple_rank_le E.genericPoles hE s hs U _
  (fun k=>shaped_map embed (hP k)) (fun k=>rect_map embed (hrect k)) _ hg
 have hrank:=(specialization_rank_le M).trans hgen
 let f:=(M.map specialPoint).mulVecLin
 have hf:∀v:Fin d→ L,
   Fintype.linearCombination L P v=((basis.equivFun.symm v:A):Source):=by
  intro v
  rw[Fintype.linearCombination_apply,Module.Basis.equivFun_symm_apply]
  symm
  simpa only[map_smul,Submodule.subtype_apply,P] using
   map_sum A.subtype (fun k=>v k•basis k) Finset.univ
 have hk (v:LinearMap.ker f):
   ((basis.equivFun.symm (v:Fin d→ L):A):Source)∈B:=by
  have hv:=(hspecial v.val).mp (LinearMap.mem_ker.mp v.property)
  rw[hf] at hv
  exact⟨⟨(basis.equivFun.symm v.val).property.1,hv⟩,(basis.equivFun.symm v.val).property.2⟩
 let g:LinearMap.ker f →ₗ[L] B:=
  LinearMap.codRestrict _ ((A.subtype.comp basis.equivFun.symm.toLinearMap).comp
   (LinearMap.ker f).subtype) hk
 have hginj:Function.Injective g:=by
  intro v w hvw
  apply Subtype.ext
  apply basis.equivFun.symm.injective
  apply Subtype.ext
  exact congrArg (fun x:B=>(x:Source)) hvw
 have hkd:=LinearMap.finrank_le_finrank_of_injective hginj
 have hdf:=f.finrank_range_add_finrank_ker
 rw[Module.finrank_pi,Fintype.card_fin] at hdf
 change Module.finrank L (LinearMap.range f)≤_ at hrank
 change d≤poleDebit h s U+Module.finrank L B
 omega
end
end KoalaRectPole
end Merged_KoalaRectPole
section Merged_KoalaRectPoleBridge
set_option autoImplicit false
namespace KoalaRect
open K1 (I)
open K1_14 (L Shape)
open K1_14_1 (CRTLift PoleData)
open P1_7_1 (groupedPoleMoment poleRows)
theorem rectPole_bound{h:ℕ}(hpos:0<h)(hchar:h<K1.p){D:PoleData h}
  (Crt:CRTLift D)(word:I→ L)(s:Shape)(hs:s.B<K1.p)(W:ℕ)
  (U:Fin 2→ℕ):
  Module.finrank L (rectContacted h word s W U) ≤
   2*h*poleRows s*area U+h*(U 0+U 1+2)*groupedPoleMoment s.B s.J +
    Module.finrank L (rectComplete Crt word s W U):=
 KoalaRectPole.pole_bound hpos hchar Crt word s hs W U (seedSupport U) (fun _ hp=>hp)
end KoalaRect
end Merged_KoalaRectPoleBridge
section Merged_KoalaRectBridgeCore
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KoalaRect
noncomputable section
open Finset Polynomial
open K1 (I)
open K1_14 (L FX Jet Equation Shape shapeSum seedHasse)
open K1_14_1
open K1_14_3 (Surface Parent ProjectedProduct OrderAt)
open P1_7_1 (poleRows nodeRows groupedPoleMoment)
open scoped BigOperators
theorem rectRankFloor{h:ℕ}(hpos:0<h)(hraw:h≤131070)(hchar:h<K1.p)
  {D:PoleData h}(Crt:CRTLift D)(word:I→ L)(s:Shape)(W:ℕ)
  (U:Fin 2→ℕ)(hbox:U 0+U 1≤ s.U)(hs:s.B<K1.p)(hw:rawWidthCond h s W)
  {nodes moment:ℕ}(hnodes:nodeRows s≤nodes)(hmoment:groupedPoleMoment s.B s.J≤ moment):
  area U*shapeSum s (fun q j=>W+1+j-q*(131071-h)) ≤
   rectDebit h nodes moment U + ∑t∈range (W+1),Module.finrank FX (rectEvaluated Crt word s t U):=by
 have hvol:=rectAmbient_volume h s W U (hraw.trans Dp) hbox hw
 have hphys:=rectPhysical_bound h word s W U
 have hpole:=rectPole_bound hpos hchar Crt word s hs W U
 have hsum:=rectTelescope hraw Crt word s W U
 have hm:=Nat.mul_le_mul_left (h*(U 0+U 1+2)) hmoment
 have hn:=Nat.mul_le_mul_left (area U) hnodes
 rw[show 2*h*poleRows s*area U=2*h*area U*poleRows s by ring] at hpole
 unfold rectDebit
 omega
theorem rectDivides{h:ℕ}(hpos:0<h){D:PoleData h}(Crt:CRTLift D)(word:I→ L)
  (A:ℕ)(s:Shape)(U:Fin 2→ℕ)(hsmall:s.m*A<K1.p)
  {qs:Finset Surface}(hgeo:∀q∈qs,Parent q)
  (hpass:∀q∈qs, ∀P∈evaluated Crt word s (s.m*A-1),P∈q.asIdeal)
  {f:Equation}(hprod:ProjectedProduct qs f){W:ℕ}(hW:W<s.m*A)
  {P:Jet}(hP:P∈rectEvaluated Crt word s W U)(hn:P≠0):
  f^(rectPower A h s W-P.natDegree)∣P.leadingCoeff:=by
 have htri:=rectEvaluated_le Crt word s W U hP
 apply hprod.divides_leading P _ hn
 intro q hq
 apply K1_14_3R_1.proof _ _ _ (hgeo q hq)
 · have hd:=Nat.div_le_self (s.m*A-1-W) (2*h)
   unfold rectPower
   omega
 intro a c hac
 change a+c<1+(s.m*A-1-W)/(2*h) at hac
 have hc:=(Nat.le_div_iff_mul_le (by omega:0<2*h)).mp
  (show a+c≤(s.m*A-1-W)/(2*h) by omega)
 rw[Nat.mul_comm (a+c),Nat.mul_add] at hc
 have hX:W+2*h*a+2*h*c≤ s.m*A-1:=by omega
 have ha:=P0_10_1.evaluated_shift Crt word htri 0 a
 have hb:=P0_10_1.evaluated_shift Crt word ha 1 c
 exact hpass q hq _ (evaluated_mono Crt word rfl rfl rfl le_rfl hX hb)
theorem rectLoss{h:ℕ}(hpos:0<h)(hraw:h≤131070)(hchar:h<K1.p)
  {D:PoleData h}(Crt:CRTLift D)(word:I→ L)(A:ℕ)(s:Shape)
  (U d:Fin 2→ℕ)(hA:0<s.m*A)(hsmall:s.m*A<K1.p)(hbox:U 0+U 1≤ s.U)
  (hs:s.B<K1.p)(hwidth:s.B*(131071-h)≤ s.m*A)
  {nodes moment E:ℕ}(hnodes:nodeRows s≤nodes)(hmoment:groupedPoleMoment s.B s.J≤ moment)
  (he:0<E){qs:Finset Surface}(hgeo:∀q∈qs,Parent q)
  (hpass:∀q∈qs, ∀P∈evaluated Crt word s (s.m*A-1),P∈q.asIdeal)
  {f:Equation}(hf:f≠0)(hE:E≤f.natDegree)(hprod:ProjectedProduct qs f)
  (hslots:∀r,rectSlots U (axisDegree f) r≤rectSlots U d r):
  rectGain A h s E U d≤rectDebit h nodes moment U:=by
 let top:=s.m*A
 have htop:top-1+1=top:=by dsimp[top];omega
 have hrawWidth:rawWidthCond h s (top-1):=by
  intro q hq j _
  rw[htop]
  exact(Nat.mul_le_mul_right _ hq).trans (hwidth.trans (by omega:top≤top+j))
 have hfloor:=rectRankFloor hpos hraw hchar Crt word s (top-1) U hbox hs hrawWidth hnodes hmoment
 rw[htop] at hfloor
 have hcap (W:ℕ) (hW:W∈range top):
   Module.finrank FX (rectEvaluated Crt word s W U)≤rectCapacity A h s E U d W:=by
  apply rectCutoff_finrank_le _ _ _ _ _ _ _ _ hf hE (by omega) he
  · intro P hP j i hn
    exact evaluated_shape Crt word (rectEvaluated_le Crt word s W U hP) j i hn
  · intro P hP
    exact rectEvaluated_axis Crt word hP
  · intro P hP hn
    exact P0_10_1.leading_bound hpos hraw Crt word s W P (rectEvaluated_le Crt word s W U hP) hn
  · intro P hP hn
    exact rectDivides hpos Crt word A s U hsmall hgeo hpass hprod (mem_range.mp hW) hP hn
  · exact hslots
 have hsum:=sum_le_sum (s:=range top) hcap
 have htotal:=rectCapacity_total A h s E U d (by omega) (by omega)
 change (∑W∈range top,rectCapacity A h s E U d W)+rectGain A h s E U d =
  area U*shapeSum s (fun q j=>top+j-q*(131071-h)) at htotal
 omega
end
end KoalaRect
end Merged_KoalaRectBridgeCore
section Merged_R6960HelperPrefix
noncomputable section
set_option maxHeartbeats 1500000
namespace Lower6960.HelperPrefix
open Polynomial Finset
open K1_14 (Jet Shape Banks FX Seeds Equation)
open K1_14_2 (toJet Ambient)
open K1_14_2_2 (Active dual orderOn mass sectionDegree)
open K1_14_2_2_4 (pairCap)
open K1_14_3 (Surface Parent ProjectedProduct)
open scoped Classical
open P1_7_4_2 (sections)
theorem product_power{R G H:Jet}{k:ℕ}(cop:IsRelPrime G H)
  (left:G^k∣R)(right:H^k∣R):(G*H)^k∣R:=by
 let:UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
 let:UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
 let:UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
 rw[mul_pow]
 exact(cop.pow_left.pow_right).mul_dvd left right
theorem proper_power_mass(G Q:Jet)(s t:Shape)(S:Finset (Ideal Ambient))
  (k:ℕ)(pos:0<k)(index:Fin 4)(ng:G≠0)(nq:Q≠0)
  (cop:IsRelPrime (toJet G) (toJet Q))
  (js:s.J≤s.B)(jt:t.J≤t.B)
  (capsG:K1_14_2_2.RowCaps (G^k) s)(capsQ:K1_14_2_2.RowCaps Q t)
  (on:∀I∈S,Active I∧dual I∧toJet G∈I∧orderOn I Q k):
  (k*k)*mass S index≤pairCap s t index:=by
 let:UniqueFactorizationMonoid Ambient:=MvPolynomial.uniqueFactorizationMonoid (Fin 4)
 have hcop:IsRelPrime (toJet (G^k)) (toJet Q):=by rw[map_pow];exact cop.pow_left
 apply sections (G^k) Q s t S index (k*k) (pow_ne_zero k ng) nq hcop js jt capsG capsQ (Nat.mul_pos pos pos)
 intro I hI
 obtain⟨act,hd,hg,hq⟩:=on I hI
 have ho:orderOn I (G^k) k:=by
  let _:=act.prime
  refine⟨1,Ideal.one_notMem I,?_⟩
  rw[one_mul,map_pow]
  exact Ideal.mem_sup_left (Ideal.pow_mem_pow hg k)
 have len:=K1_14_2_2_4_4.proof (G^k) Q I act k pos ho hq
 rw[ite_eq_left hd,pow_two] at len
 exact⟨act,fun _=>len⟩
open K1_14_2_2_3
open K1_14_2_2_3 (shiftedWord specialize_shiftedWord)
theorem dual_order_of_tests{I:Ideal Ambient}(act:Active I)(dualI:dual I)
  (R:Jet)(r:ℕ)(small:r<K1.p)
  (tests:∀t:List (Fin 2),t.length≤r→toJet (shiftedWord R t)∈I):
  orderOn I R (r+1):=by
 let a:=algebraMap K1_14.Seeds K1_14_2.SeedField
 have hc:fibreContact (I.map (specializeJets a)) (specializeJets a (toJet R)) r:=by
  intro t ht
  rw[←specialize_shiftedWord]
  exact Ideal.mem_map_of_mem _ (tests _ ht)
 rw[←mapGenericJets_eq] at hc
 exact clear_dual dualI (K1_14_2_2_3_1.proof I act.prime act.jet_finite dualI act.jet_lt _ r small hc)
theorem not_two_common(s:Shape)(h N:ℕ)(hh:0<h)
  (rows:ℕ→Submodule FX Jet)(G H P:Jet)(g:Irreducible G)(h':Irreducible H)
  (cop:IsRelPrime G H)(gs:0<G.natDegree)(hs:0<H.natDegree)
  (gu:K1_14_2.UsesSeed G)(hu:K1_14_2.UsesSeed H)
  (np:P≠0)(inside:P∈rows (N-1))(small:s.U<K1.p)
  (pc:∀j i,((P.coeff j).coeff i).totalDegree≤s.U)
  (caps:∀W<N, ∀R∈rows W,K1_14_3.RowCaps R s)
  (lead:∀W<N, ∀R∈rows W,R≠0 →
   (R.leadingCoeff.natDegree+R.natDegree)*(131071-h)≤W+R.natDegree)
  (shift:∀W<N,∀R∈rows W,∀i a,W+2*h*a≤N-1→K1_14.seedHasse i a R∈rows (N-1))
  (supply:(∑W∈range N,Lower6960.PowerLayers.layerCost s h N W 2 0 1) <
   ∑W∈range N,Module.finrank FX (rows W))
  (allG:∀Q∈rows (N-1),G∣Q)(allH:∀Q∈rows (N-1),H∣Q):False:=by
 let F:=G*H
 have fn:F≠0:=mul_ne_zero g.ne_zero h'.ne_zero
 have ds:2≤F.natDegree:=by dsimp only[F];rw[natDegree_mul g.ne_zero h'.ne_zero];omega
 have du:1≤K1_14_2_2_2_1.seedDegree F:=by
  obtain⟨j,i,pos⟩:=gu
  have ge:=(K1_14_2_2_2_1.seedDegree_le G _).1 le_rfl j i
  dsimp only[F]
  rw[K1_14_2_2_2_1.seedDegree_mul g.ne_zero h'.ne_zero]
  omega
 have dg:F.natDegree+0≤K1_14_2_2_2_1.jetDegree F:=by
  have co:(F.coeff F.natDegree).coeff F.leadingCoeff.natDegree≠0:=by
   rw[coeff_natDegree,coeff_natDegree]
   exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr fn)
  have:=(K1_14_2_2_2_1.jetDegree_le F _).1 le_rfl _ _ co
  omega
 apply Lower6960.PowerLayers.no_common_power s h N 2 0 1 rows F fn ds du dg caps lead supply
 intro W hw R hr
 apply product_power cop
 · exact Lower6960.PowerLayers.forced_power hh hw g gs gu np (allG P inside) small pc
    (fun i a ha=>allG _ (shift W hw R hr i a ha))
 · exact Lower6960.PowerLayers.forced_power hh hw h' hs hu np (allH P inside) small pc
    (fun i a ha=>allH _ (shift W hw R hr i a ha))
open K1_14_3R (fixed_of_no_seed)
theorem one_helper{ι:Type*} [Fintype ι](P:ι→Jet)(ks:ι→ℕ)
  (V:Submodule FX Jet)(nonempty:∃H∈V,H≠0)
  (proper:∀i,P i≠0)
  (avoid:∀i G,Irreducible G→G∣P i→0<G.natDegree→K1_14_2.UsesSeed G →
   ∃H∈V, ¬ G∣H):
  ∃H∈V,H≠0∧ ∀i,K1_14_3.NoMovingCommon (P i) (H^(ks i)):=by
 classical
 let:UniqueFactorizationMonoid Seeds:=MvPolynomial.uniqueFactorizationMonoid (Fin 2)
 let:UniqueFactorizationMonoid Equation:=Polynomial.uniqueFactorizationMonoid (D:=Seeds)
 let:UniqueFactorizationMonoid Jet:=Polynomial.uniqueFactorizationMonoid (D:=Equation)
 have prod:(∏i,P i)≠0:=Finset.prod_ne_zero_iff.mpr (fun i _=>proper i)
 obtain⟨H,inside,nh,all⟩:=K1_14_2_1.exists_layered (∏i,P i) prod V nonempty (by
  intro G irr divides degree seeded
  obtain⟨i,_,di⟩:=irr.prime.exists_mem_finset_dvd divides
  exact avoid i G irr di degree seeded)
 refine⟨H,inside,nh,?_⟩
 intro i G irr left right degree
 apply fixed_of_no_seed
 intro seeded
 exact all G irr (left.trans (Finset.dvd_prod_of_mem P (Finset.mem_univ i))) degree seeded
  (irr.prime.dvd_of_dvd_pow right)
open P0_10R_1 (section_bound component_height)
open P1_7_4_1 (irreducible_cut)
def timesShape(k:ℕ)(s:Shape):Shape:=⟨k*s.m,k*s.B,k*s.J,k*s.U⟩
theorem scaled_pair(k:ℕ)(s t:Shape)(i:Fin 4):
  pairCap (timesShape k s) t i=k*pairCap s t i:=by
 fin_cases i<;>simp[timesShape,pairCap,Nat.mul_sub,Nat.mul_add,
  Nat.mul_left_comm,Nat.mul_comm]
theorem exceptional_history(G Q:Jet)(s t:Shape)(S:Finset (Ideal Ambient))
  (k:ℕ)(hk:0<k)(i:Fin 4)(ng:G≠0)(nq:Q≠0)
  (cop:IsRelPrime (toJet G) (toJet Q))
  (hs:s.J≤s.B)(ht:t.J≤t.B)
  (hc:K1_14_2_2.RowCaps (G^k) (timesShape k s))(hq:K1_14_2_2.RowCaps Q t)
  (on:∀I∈S,Active I∧dual I∧toJet G∈I∧orderOn I Q k):
  k*mass S i≤pairCap s t i:=by
 have bound:=proper_power_mass G Q (timesShape k s) t S k hk i ng nq cop
  (Nat.mul_le_mul_left _ hs) ht hc hq on
 rw[scaled_pair,Nat.mul_assoc] at bound
 exact Nat.le_of_mul_le_mul_left bound hk
end Lower6960.HelperPrefix
end
end Merged_R6960HelperPrefix
end

section
section Merged_R6966ProofPadeFiltered
namespace Research6966.PadeFiltered
open Polynomial Finset Module
open K1_14 (Jet Shape Seeds FX L)
open K1_14_3 (SeedField SeedClosure fibreRow Parent Surface)
open K1_14_1 (PoleData CRTLift jetConstant)
open K1_14_1_4 (specialized rawPosition doubleMap substitute)
open PadeRank (positions)
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 900000
set_option maxSynthPendingDepth 20
set_option backward.isDefEq.respectTransparency false
def physicalWindow(B J step W:ℕ):Finset (ℕ×ℕ):=
 (positions (B+1) (J+1)).filter (fun t=>step*t.2+(step-1)*t.1≤W)
end
end Research6966.PadeFiltered
end Merged_R6966ProofPadeFiltered
end
end
section
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

section
set_option autoImplicit false
namespace MiscMom
open P1_7_1_3
theorem nat_div_eq(a b:ℕ):Nat.div a b=a/b:=rfl
def mn(x y:ℕ):ℕ:=cond (Nat.ble x y) x y
def mx(x y:ℕ):ℕ:=cond (Nat.ble x y) y x
theorem mn_eq(x y:ℕ):mn x y=min x y:=by
 unfold mn
 by_cases h:x≤y
 · simp[Nat.ble_eq_true_of_le h,h]
 · have:Nat.ble x y=false:=by simpa[Bool.eq_false_iff,Nat.ble_eq] using h
   simp[this,Nat.min_def,h]
theorem mx_eq(x y:ℕ):mx x y=max x y:=by
 unfold mx
 by_cases h:x≤y
 · simp[Nat.ble_eq_true_of_le h,h]
 · have:Nat.ble x y=false:=by simpa[Bool.eq_false_iff,Nat.ble_eq] using h
   simp[this,Nat.max_def,h]
theorem cond_ble{α:Type}(a b:ℕ)(x y:α):cond (Nat.ble a b) x y=if a≤b then x else y:=by
 by_cases h:a≤b
 · simp[Nat.ble_eq_true_of_le h,h]
 · have:Nat.ble a b=false:=by simpa[Bool.eq_false_iff,Nat.ble_eq] using h
   simp[this,h]
theorem cond_blt{α:Type}(a b:ℕ)(x y:α):cond (Nat.blt a b) x y=if a<b then x else y:=by
 by_cases h:a<b
 · simp[Nat.blt_eq.mpr h,h]
 · have:Nat.blt a b=false:=by simpa[Bool.eq_false_iff,Nat.blt_eq] using h
   simp[this,h]
def psF(n a b:ℕ):ℕ:=
 Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.mul 6 n) a) b) (Nat.mul (Nat.mul (Nat.mul 3 (Nat.add a b)) n) (Nat.sub n 1)))
  (Nat.mul (Nat.mul n (Nat.sub n 1)) (Nat.add (Nat.mul 2 (Nat.sub n 1)) 1))
theorem psF_eq(n a b:ℕ):psF n a b=productSum6 n a b:=by
 unfold psF productSum6;simp only[Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
def rcF(N a:ℕ):ℕ:=Nat.mul (Nat.mul 3 (Nat.sub N a)) (Nat.add (Nat.sub N a) 1)
theorem rcF_eq(N a:ℕ):rcF N a=rampCount6 N a:=by
 unfold rcF rampCount6;simp only[Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
def rwF(N a:ℕ):ℕ:=psF (Nat.sub N a) a 1
theorem rwF_eq(N a:ℕ):rwF N a=rampWeight6 N a:=by
 unfold rwF rampWeight6;simp only[psF_eq,Nat.sub_eq]
def reF(N k a:ℕ):ℕ:=psF (Nat.sub N (mx (Nat.add k 1) a)) (Nat.sub (mx (Nat.add k 1) a) k)
 (Nat.sub (Nat.add (mx (Nat.add k 1) a) 1) a)
theorem reF_eq(N k a:ℕ):reF N k a=rampExcess6 N k a:=by
 unfold reF rampExcess6;simp only[psF_eq,Nat.sub_eq,Nat.add_eq,mx_eq]
def lowF(J t:ℕ):ℕ:=Nat.sub J t
def highF(B J t:ℕ):ℕ:=mn J (Nat.sub (Nat.sub (Nat.add B (Nat.mul 2 J)) 1) t)
def edgeF(B J t:ℕ):ℕ:=Nat.sub (Nat.add B (Nat.mul 2 J)) t
def widthF(B J t:ℕ):ℕ:=Nat.sub (Nat.add (highF B J t) 1) (lowF J t)
def peakF(B J t:ℕ):ℕ:=
 mn (widthF B J t) (Nat.div (Nat.add (Nat.sub (edgeF B J t) (lowF J t)) 1) 2)
theorem lowF_eq(J t:ℕ):lowF J t=low J t:=rfl
theorem highF_eq(B J t:ℕ):highF B J t=high B J t:=by
 unfold highF high;simp only[Nat.add_eq,Nat.sub_eq,Nat.mul_eq,mn_eq]
theorem edgeF_eq(B J t:ℕ):edgeF B J t=edge B J t:=by
 unfold edgeF edge;simp only[Nat.add_eq,Nat.sub_eq,Nat.mul_eq]
theorem widthF_eq(B J t:ℕ):widthF B J t=width B J t:=by
 unfold widthF width;simp only[Nat.add_eq,Nat.sub_eq,highF_eq,lowF_eq]
theorem peakF_eq(B J t:ℕ):peakF B J t=peak B J t:=by
 unfold peakF peak;simp only[Nat.add_eq,Nat.sub_eq,nat_div_eq,mn_eq,widthF_eq,edgeF_eq,lowF_eq]
def pvF(B J t:ℕ)(stat:ℕ→ℕ):ℕ:=
 Nat.sub (Nat.add (stat (lowF J t)) (stat (Nat.add (edgeF B J t) 1)))
  (Nat.add (stat (Nat.add (lowF J t) (peakF B J t))) (stat (Nat.sub (Nat.add (edgeF B J t) 1) (peakF B J t))))
theorem pvF_eq(B J t:ℕ)(stat:ℕ→ℕ):pvF B J t stat=pivotVolume6 B J t stat:=by
 unfold pvF pivotVolume6;simp only[Nat.add_eq,Nat.sub_eq,lowF_eq,edgeF_eq,peakF_eq]
def cvF(B J t:ℕ)(stat:ℕ→ℕ):ℕ:=
 Nat.sub (stat (lowF J t)) (stat (Nat.add (lowF J t) (widthF B J t)))
theorem cvF_eq(B J t:ℕ)(stat:ℕ→ℕ):cvF B J t stat=columnVolume6 B J t stat:=by
 unfold cvF columnVolume6;simp only[Nat.add_eq,Nat.sub_eq,lowF_eq,widthF_eq]
def tcF(omitted:ℕ)(fuel:ℕ):ℕ→ℕ→ℕ:=
 Nat.rec (motive:=fun _=>ℕ→ℕ→ℕ) (fun lo _=>lo)
  (fun _ ih lo hi=>
   cond (Nat.blt (Nat.add lo 1) hi)
    (cond (Nat.ble (Nat.mul (Nat.div (Nat.add lo hi) 2) (Nat.add (Nat.div (Nat.add lo hi) 2) 1)) (Nat.mul 2 omitted))
     (ih (Nat.div (Nat.add lo hi) 2) hi) (ih lo (Nat.div (Nat.add lo hi) 2)))
    lo) fuel
theorem tcF_succ(omitted n lo hi:ℕ):tcF omitted (n+1) lo hi =
  cond (Nat.blt (Nat.add lo 1) hi)
   (cond (Nat.ble (Nat.mul (Nat.div (Nat.add lo hi) 2) (Nat.add (Nat.div (Nat.add lo hi) 2) 1)) (Nat.mul 2 omitted))
    (tcF omitted n (Nat.div (Nat.add lo hi) 2) hi) (tcF omitted n lo (Nat.div (Nat.add lo hi) 2)))
   lo:=rfl
theorem tcF_eq(omitted fuel lo hi:ℕ):tcF omitted fuel lo hi=triangularCut omitted fuel lo hi:=by
 induction fuel generalizing lo hi with
 | zero=>rfl
 | succ n ih=>
  rw[tcF_succ]
  simp only[triangularCut,cond_ble,cond_blt,Nat.add_eq,Nat.mul_eq,nat_div_eq]
  by_cases h:lo+1<hi
  · simp only[h,ite_true]
    by_cases h2:(lo+hi)/2*((lo+hi)/2+1)≤2*omitted
    · simp only[h2,ite_true];exact ih _ _
    · simp only[h2,ite_false];exact ih _ _
  · simp[h]
def thrF(B J t:ℕ):ℕ:=
 cond (Nat.ble (Nat.div (pvF B J t (rcF (Nat.add B 1))) 6) (Nat.mul (widthF B J t) (Nat.sub (Nat.add B 1) (highF B J t))))
  (Nat.sub B (Nat.div (Nat.sub (Nat.div (pvF B J t (rcF (Nat.add B 1))) 6) 1) (widthF B J t)))
  (mn B (Nat.add (lowF J t)
   (tcF (Nat.sub (Nat.div (cvF B J t (rcF (Nat.add B 1))) 6) (Nat.div (pvF B J t (rcF (Nat.add B 1))) 6)) 16 0
    (Nat.add (widthF B J t) 1))))
theorem rcF_fun:rcF=rampCount6:=funext fun N=>funext fun a=>rcF_eq N a
theorem rwF_fun:rwF=rampWeight6:=funext fun N=>funext fun a=>rwF_eq N a
theorem reF_fun(N k:ℕ):reF N k=rampExcess6 N k:=funext fun a=>reF_eq N k a
theorem thrF_eq(B J t:ℕ):thrF B J t=threshold B J t:=by
 unfold thrF threshold
 simp only[cond_ble,Nat.add_eq,Nat.sub_eq,nat_div_eq,mn_eq,pvF_eq,cvF_eq,rcF_fun,widthF_eq,highF_eq,
  lowF_eq,tcF_eq,pivotRank6,columnVolume6,Nat.mul_eq]
 rfl
def offF(B J t:ℕ):ℕ:=
 Nat.div (Nat.sub (Nat.add (Nat.mul (pvF B J t (rcF (Nat.add B 1))) (thrF B J t))
   (cvF B J t (reF (Nat.add B 1) (thrF B J t))))
  (pvF B J t (rwF (Nat.add B 1)))) 6
theorem offF_eq(B J t:ℕ):offF B J t= offsetEstimate B J t:=by
 unfold offF offsetEstimate
 simp only[Nat.add_eq,Nat.sub_eq,Nat.mul_eq,nat_div_eq,thrF_eq,pvF_eq,cvF_eq,rcF_fun,rwF_fun,reF_fun,
  pivotRank6,pivotWeight6,excess6]
def lp(f:ℕ→ℕ)(n:ℕ):ℕ:=Nat.rec (motive:=fun _=>ℕ) 0 (fun k acc=>Nat.add acc (f k)) n
theorem lp_eq(g:ℕ→ℕ)(f:ℕ→ℕ)(h:∀k,g k=f k)(n:ℕ):lp g n=evaluate f n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
  show Nat.add _ _=evaluate f n+f n
  rw[←h n];exact congrArg (· + g n) ih
def momF(B J:ℕ):ℕ:=lp (fun i=>offF B J (Nat.add J i)) (Nat.add B J)
theorem momF_eq(B J:ℕ):momF B J=momentEstimate B J:=by
 unfold momF momentEstimate blockEstimate
 exact lp_eq _ _ (fun i=>offF_eq B J (J+i)) _
theorem moment_of_fast(B J total:ℕ)(h:Nat.beq (momF B J) total=true):momentEstimate B J=total:=by
 rw[←momF_eq];exact Nat.eq_of_beq_eq_true h
end MiscMom
end
end
-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

namespace KShort
open P1_7_1_3 (blockEstimate block_append momentEstimate)
set_option maxRecDepth 18000
namespace Row2
def bank(w:ℕ):P1_7.Bank:=⟨⟨919,1284,265,w⟩,22622253875200,72210151616⟩
private theorem receipt:momentEstimate 1284 265=72210151616:=MiscMom.moment_of_fast 1284 265 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=919) (B:=1284) (J:=265) (N:=22622253875200) (M:=72210151616)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row2
namespace Row4
def bank(w:ℕ):P1_7.Bank:=⟨⟨1012,1414,292,w⟩,30208354680832,106185699747⟩
private theorem receipt:momentEstimate 1414 292=106185699747:=MiscMom.moment_of_fast 1414 292 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=1012) (B:=1414) (J:=292) (N:=30208354680832) (M:=106185699747)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row4
namespace Row6
def bank(w:ℕ):P1_7.Bank:=⟨⟨1472,2057,425,w⟩,92868353196032,474846141224⟩
private theorem receipt:momentEstimate 2057 425=474846141224:=MiscMom.moment_of_fast 2057 425 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=1472) (B:=2057) (J:=425) (N:=92868353196032) (M:=474846141224)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row6
namespace Row7
def bank(w:ℕ):P1_7.Bank:=⟨⟨1945,2718,562,w⟩,214195331399680,1446878611304⟩
private theorem receipt:momentEstimate 2718 562=1446878611304:=MiscMom.moment_of_fast 2718 562 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=1945) (B:=2718) (J:=562) (N:=214195331399680) (M:=1446878611304)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row7
namespace Row8
def bank(w:ℕ):P1_7.Bank:=⟨⟨1370,1915,395,w⟩,74808329502720,356333429758⟩
private theorem receipt:momentEstimate 1915 395=356333429758:=MiscMom.moment_of_fast 1915 395 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=1370) (B:=1915) (J:=395) (N:=74808329502720) (M:=356333429758)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row8
namespace Row9
def bank(w:ℕ):P1_7.Bank:=⟨⟨1570,2195,453,w⟩,112599566647296,614971364555⟩
private theorem receipt:momentEstimate 2195 453=614971364555:=MiscMom.moment_of_fast 2195 453 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=1570) (B:=2195) (J:=453) (N:=112599566647296) (M:=614971364555)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row9
namespace Row12
def bank(w:ℕ):P1_7.Bank:=⟨⟨3066,4286,885,w⟩,837581131218944,8926320004875⟩
private theorem receipt:momentEstimate 4286 885=8926320004875:=MiscMom.moment_of_fast 4286 885 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=3066) (B:=4286) (J:=885) (N:=837581131218944) (M:=8926320004875)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row12
namespace Row15
def bank(w:ℕ):P1_7.Bank:=⟨⟨4113,5751,1186,w⟩,2019614409359360,28892382211357⟩
private theorem receipt:momentEstimate 5751 1186=28892382211357:=MiscMom.moment_of_fast 5751 1186 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=4113) (B:=5751) (J:=1186) (N:=2019614409359360) (M:=28892382211357)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row15
namespace Row16
def bank(w:ℕ):P1_7.Bank:=⟨⟨5267,7352,1533,w⟩,4270504724135936,77812994093461⟩
private theorem receipt:momentEstimate 7352 1533=77812994093461:=MiscMom.moment_of_fast 7352 1533 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=5267) (B:=7352) (J:=1533) (N:=4270504724135936) (M:=77812994093461)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row16
namespace Row19
def bank(w:ℕ):P1_7.Bank:=⟨⟨525,732,154,w⟩,4290000977920,7781470079⟩
private theorem receipt:momentEstimate 732 154=7781470079:=MiscMom.moment_of_fast 732 154 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=525) (B:=732) (J:=154) (N:=4290000977920) (M:=7781470079)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row19
namespace Row20
def bank(w:ℕ):P1_7.Bank:=⟨⟨460,641,135,w⟩,2890541301760,4586988475⟩
private theorem receipt:momentEstimate 641 135=4586988475:=MiscMom.moment_of_fast 641 135 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=460) (B:=641) (J:=135) (N:=2890541301760) (M:=4586988475)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row20
namespace Row21
def bank(w:ℕ):P1_7.Bank:=⟨⟨536,747,158,w⟩,4581550194688,8472441750⟩
private theorem receipt:momentEstimate 747 158=8472441750:=MiscMom.moment_of_fast 747 158 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=536) (B:=747) (J:=158) (N:=4581550194688) (M:=8472441750)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row21
namespace Row24
def bank(w:ℕ):P1_7.Bank:=⟨⟨816,1137,241,w⟩,16139382161408,45372450751⟩
private theorem receipt:momentEstimate 1137 241=45372450751:=MiscMom.moment_of_fast 1137 241 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=816) (B:=1137) (J:=241) (N:=16139382161408) (M:=45372450751)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row24
namespace Row25
def bank(w:ℕ):P1_7.Bank:=⟨⟨724,1009,210,w⟩,11126915727360,27767960714⟩
private theorem receipt:momentEstimate 1009 210=27767960714:=MiscMom.moment_of_fast 1009 210 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=724) (B:=1009) (J:=210) (N:=11126915727360) (M:=27767960714)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row25
namespace Row26
def bank(w:ℕ):P1_7.Bank:=⟨⟨849,1183,251,w⟩,18187564351488,53198611685⟩
private theorem receipt:momentEstimate 1183 251=53198611685:=MiscMom.moment_of_fast 1183 251 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=849) (B:=1183) (J:=251) (N:=18187564351488) (M:=53198611685)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row26
namespace Row30
def bank(w:ℕ):P1_7.Bank:=⟨⟨2673,3726,785,w⟩,562542020132864,5180954916759⟩
private theorem receipt:momentEstimate 3726 785=5180954916759:=MiscMom.moment_of_fast 3726 785 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=2673) (B:=3726) (J:=785) (N:=562542020132864) (M:=5180954916759)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row30
namespace Row32
def bank(w:ℕ):P1_7.Bank:=⟨⟨3611,5033,1058,w⟩,1383761917247488,17207988050876⟩
private theorem receipt:momentEstimate 5033 1058=17207988050876:=MiscMom.moment_of_fast 5033 1058 _ Kq
theorem rank(w:ℕ):P3_7_1.BankOK (bank w):=
 P3_7_1.checked (bank w) (m:=3611) (B:=5033) (J:=1058) (N:=1383761917247488) (M:=17207988050876)
  rfl rfl rfl rfl rfl
  Dp Dp Kq Dp receipt
end Row32
end KShort
