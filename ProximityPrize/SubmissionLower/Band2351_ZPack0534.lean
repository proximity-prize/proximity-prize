import ProximityPrize.SubmissionLower.Z6969Pack0526
import ProximityPrize.SubmissionLower.Z6969Pack0527
import ArkLib.ToMathlib.RingTheory.MvPolynomial.CappedBidegree
import Mathlib.LinearAlgebra.Lagrange
import ProximityPrize.SubmissionLower.Band2351_ZPack0520
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertBidegree
import ProximityPrize.SubmissionLower.Band2351_ZNearBook

set_option Elab.async false

namespace B2351

set_option Elab.async false

-- merged module Z6969Pack0528
section Merged_Z6969Pack0528

set_option Elab.async false

-- Source: Research6969.OdeEmbedding
section Z6969Source0541
set_option autoImplicit true
namespace Research6969.OdeEmbedding
open _root_.Research6969
noncomputable section
open K1 (K I p node)
open K1_14 (FX atX)
open _root_.Research6966 B2351.Research6966 _root_.Research6966.NonlinearMarkRows _root_.Research6966.NonlinearMarkDegrees
open MvPolynomial Finset Polynomial
open scoped Polynomial Differential BigOperators
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds

def point {σ:Type*} (z:σ→FX) (y:FX) : Option σ→FX := fun i=>i.elim y z
def poly {σ:Type*} (Q:Eqn σ FX) : MvPolynomial (Option σ) FX :=
  (optionEquivLeft FX σ).symm Q

theorem evaluate_poly {σ:Type*} (Q:Eqn σ FX) (z:σ→FX) (y:FX) :
    MvPolynomial.aeval (point z y) (poly Q)=evaluate z y Q := by
  change MvPolynomial.eval (fun i=>i.elim y z) (poly Q)=_
  rw [optionEquivLeft_elim_eval]
  simp only [poly,AlgEquiv.apply_symm_apply,Polynomial.eval_map]
  rfl

theorem poly_bound {σ:Type*} {Q:Eqn σ FX} {h v:ℕ} (y:Q.natDegree≤h)
    (seed:cap (fun _=>1) v Q) : poly Q∈restrictBidegree σ FX h v := by
  apply mem_restrictBidegree.mpr
  intro m hm
  have nz : (Q.coeff (m none)).coeff m.some≠0 := by
    have eq:=optionEquivLeft_coeff_some_coeff_none FX σ m (poly Q)
    simpa [poly] using (eq.trans_ne (MvPolynomial.mem_support_iff.mp hm))
  have coeff_ne : Q.coeff (m none)≠0 :=fun eq=>nz (by simp [eq])
  have weight:=MvPolynomial.mem_restrictWeightAtMost.mp (seed (m none)) m.some
    (MvPolynomial.mem_support_iff.mpr nz)
  refine ⟨(Polynomial.le_natDegree_of_ne_zero coeff_ne).trans y,?_⟩
  simpa [Finsupp.weight_apply,Finsupp.degree_apply,Finsupp.sum] using weight

theorem exists_cut (sites:Finset I) (recv:I→K) (d t:ℕ) (short:d≤sites.card+t)
    (tame:t<p) {r u:ℕ} (rp:1≤r) (A B:Eqn (Fin 2) FX)
    (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (az:cap (fun _=>1) u A) (bz:cap (fun _=>1) u B) (i:I) :
    ∃ cut:MvPolynomial (bidegreeExponents (Fin 2) r u) FX, cut.totalDegree≤max 1 (2*t) ∧
      ∀ (z:Fin 2→FX) (S:Polynomial K), (∀ j,Differential.deriv (z j)=0) → S.natDegree≤d →
        (∀ k∈sites,S.eval (node k)=recv k) →
        evaluate z (atX S) A * atX S.derivative = evaluate z (atX S) B →
        evaluate z (atX S) A ≠ 0 →
        (MvPolynomial.aeval (monomialPoint (bidegreeExponents (Fin 2) r u) (point z (atX S))) cut=0 ↔
          S.eval (node i)=recv i) := by
  obtain ⟨Q,degree,axes,detect⟩:=ShortenedOdeRows.exists_test sites recv d t short tame rp A B ay byDeg i
  have y : (2*t-1)*r+1≤r*max 1 (2*t) := by
    cases t with
    | zero=>simpa using rp
    | succ t=>
      rw [max_eq_right (by omega:1≤2*(t+1)),Nat.mul_comm r]
      have eq:2*(t+1)=(2*(t+1)-1)+1:=by omega
      calc _ ≤ (2*(t+1)-1)*r+r := by omega
        _ = (2*(t+1))*r := by
          rw [← Nat.succ_mul]
          exact congrArg (fun s=>s*r) (by omega)
  have seeds : (2*t-1)*u≤u*max 1 (2*t) :=
    (Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans (le_max_right 1 (2*t)))).trans_eq (Nat.mul_comm ..)
  have box:=mem_restrictBidegree_mono (poly_bound degree (axes _ _ az bz)) y seeds
  obtain ⟨cut,hcut,image⟩:=ScaledBidegree.exists_lift r u (max 1 (2*t)) (poly Q) box
  refine ⟨cut,hcut,?_⟩
  intro z S fixed deg common law regular
  rw [MvPolynomial.aeval_monomialPoint]
  rw [← bidegreeMap_eq_monomialMap r u, image, evaluate_poly]
  exact detect z S fixed deg common law regular

end
end Research6969.OdeEmbedding
end Z6969Source0541

-- Source: Research6969.KnownGraphShortening
section Z6969Source0542
set_option autoImplicit true
namespace Research6969.KnownGraphShortening
open _root_.Research6969
noncomputable section
open Polynomial Finset
open scoped Polynomial

variable {K I : Type*} [Field K] {nodes : I → K} (T : Finset I)

/-- Remove the evaluations shared with one fixed word on the chosen nodes. -/
def residual (nodes : I → K) (base word : K[X]) : K[X] :=
  (word-base) /ₘ Lagrange.nodal T nodes

theorem recover (inj : Function.Injective nodes) (base word : K[X])
    (same : ∀ i ∈ T, word.eval (nodes i) = base.eval (nodes i)) :
    word = base + Lagrange.nodal T nodes * residual T nodes base word := by
  let D := Lagrange.nodal T nodes
  have zero : (word-base) %ₘ D = 0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero T inj.injOn
    · simpa [D, Lagrange.degree_nodal] using
        (degree_modByMonic_lt (word-base) (Lagrange.nodal_monic (s:=T) (v:=nodes)))
    · intro i hi
      rw [modByMonic_eq_sub_mul_div, eval_sub, eval_mul]
      simp [D, Lagrange.eval_nodal_at_node hi, same i hi]
  have factor := modByMonic_add_div (word-base) D
  rw [zero, zero_add] at factor
  change word = base + D * ((word-base) /ₘ D)
  rw [factor]
  abel

theorem degree_bound (base word : K[X]) {d : ℕ}
    (hb : base.natDegree ≤ d) (hw : word.natDegree ≤ d) :
    (residual T nodes base word).natDegree ≤ d-T.card := by
  unfold residual
  rw [natDegree_divByMonic _ Lagrange.nodal_monic, Lagrange.natDegree_nodal]
  exact Nat.sub_le_sub_right ((natDegree_sub_le ..).trans (max_le hw hb)) _


theorem common_card_le (inj : Function.Injective nodes) {base word : K[X]}
    (distinct : word ≠ base) (same : ∀ i ∈ T, word.eval (nodes i) = base.eval (nodes i))
    {d : ℕ} (hb : base.natDegree ≤ d) (hw : word.natDegree ≤ d) : T.card ≤ d := by
  have dvd : Lagrange.nodal T nodes ∣ word-base := by
    refine ⟨residual T nodes base word, ?_⟩
    have h := recover T inj base word same
    exact sub_eq_iff_eq_add.mpr (h.trans (add_comm ..))
  have h := natDegree_le_of_dvd dvd (sub_ne_zero.mpr distinct)
  rw [Lagrange.natDegree_nodal] at h
  exact h.trans ((natDegree_sub_le ..).trans (max_le hw hb))



end
end Research6969.KnownGraphShortening
end Z6969Source0542

-- Source: Research6969.MarkedAdaptive
section Z6969Source0543
set_option autoImplicit true
namespace Research6969.MarkedAdaptive
open _root_.Research6969
noncomputable section
open K1 (K I node p)
open K1_14 (FX atX)
open _root_.Research6966 B2351.Research6966 _root_.Research6966.NonlinearMarkRows _root_.Research6966.NonlinearMarkDegrees
open MvPolynomial Finset
open scoped BigOperators Classical Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

def price (n d A:ℕ) : ℚ := 2*(n:ℚ)*d/A

theorem ratio {n d A l:ℕ} (dp:0<d) (gap:d<A) (ld:l≤d) :
    ((n-l:ℕ):ℚ)*(max 1 (2*(d-l)):ℕ)≤price n d A*(A-l:ℕ) := by
  have apos : (0:ℚ)<A := by exact_mod_cast dp.trans gap
  dsimp [price]
  rw [div_mul_eq_mul_div,le_div_iff₀ apos]
  suffices h:(n-l)*max 1 (2*(d-l))*A≤2*n*d*(A-l) by exact_mod_cast h
  by_cases atEnd:l=d
  · subst l
    simp only [Nat.sub_self,Nat.mul_zero,Nat.max_zero,mul_one]
    have rest : 0<A-d := by omega
    have left : d≤d*(A-d) := Nat.le_mul_of_pos_right _ rest
    have right : A-d≤d*(A-d) := Nat.le_mul_of_pos_left _ dp
    have bound : A≤2*d*(A-d) := by
      have id:=Nat.sub_add_cancel (Nat.le_of_lt gap)
      nlinarith only [left,right,id]
    calc (n-d)*A ≤ n*A := Nat.mul_le_mul_right _ (Nat.sub_le ..)
      _ ≤ n*(2*d*(A-d)) := Nat.mul_le_mul_left n bound
      _ = _ := by ring
  · have t:1≤2*(d-l):=by omega
    rw [max_eq_right t]
    have scaled : (d-l)*A≤d*(A-l) := by
      rw [Nat.sub_mul,Nat.mul_sub]
      apply Nat.sub_le_sub_left
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left l gap.le
    calc (n-l)*(2*(d-l))*A = 2*((n-l)*((d-l)*A)) := by ring
      _ ≤ 2*(n*(d*(A-l))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.sub_le ..) scaled)
      _ = _ := by ring

abbrev Coordinates (r u:ℕ) := bidegreeExponents (Fin 2) r u → FX

/-- Common-node counting for a bounded-degree readout in any one fixed embedding. -/
theorem supplies_from_nodes {σ:Type*} {d agreement:ℕ} (dp:0<d) (gap:d<agreement)
    (W:Finset (σ→FX)) (words:(σ→FX)→Polynomial K) (received:I→K)
    (distinct:Set.InjOn words (W:Set _)) (degree:∀ x∈W,(words x).natDegree≤d)
    (enough:∀ x∈W,agreement≤(univ.filter (fun i=>(words x).eval (node i)=received i)).card)
    (make:∀ (sites:Finset I) (t:ℕ), d≤sites.card+t → t≤d → ∀ i:I,
      ∃ cut:MvPolynomial σ FX, cut.totalDegree≤max 1 (2*t) ∧
        ∀ x∈W,(∀ k∈sites,(words x).eval (node k)=received k) →
        (aeval x cut=0 ↔ (words x).eval (node i)=received i)) :
    AdaptiveIncidence.Tests (ι:=I) W (price (Fintype.card I) d agreement) := by
  classical
  intro T sub large
  let sites:Finset I:=univ.filter (fun i=>∀ x∈T,(words x).eval (node i)=received i)
  have common {x} (hx:x∈T) (i) (hi:i∈sites) : (words x).eval (node i)=received i :=
    (mem_filter.mp hi).2 x hx
  obtain ⟨x,hx,y,hy,ne⟩:=Finset.one_lt_card.mp large
  have diff : words x ≠ words y := fun eq=>ne (distinct (sub hx) (sub hy) eq)
  have ld : sites.card≤d :=
    KnownGraphShortening.common_card_le sites ProximityPrize.Benchmark.IRSProfile.domain.injective diff
      (fun i hi=>(common hx i hi).trans (common hy i hi).symm) (degree y (sub hy)) (degree x (sub hx))
  let t:=d-sites.card
  have short : d≤sites.card+t := by dsimp [t];omega
  choose cut bound detect using fun i=>make sites t short (Nat.sub_le ..) i
  have actual {x} (hx:x∈T) (i:I) : aeval x (cut i)=0 ↔ (words x).eval (node i)=received i :=
    detect i x (sub hx) (common hx)
  refine ⟨sitesᶜ,agreement-sites.card,max 1 (2*t),cut,by omega,?_,?_,?_⟩
  · rw [card_compl]
    exact ratio dp gap ld
  · intro i hi
    have no:=mem_compl.mp hi
    have ex : ∃ x∈T,(words x).eval (node i)≠received i := by
      by_contra! same
      exact no (mem_filter.mpr ⟨mem_univ i,same⟩)
    obtain ⟨x,hx,miss⟩:=ex
    exact ⟨bound i,x,hx,fun zero=>miss ((actual hx i).mp zero)⟩
  · intro x hx
    let hits:Finset I:=univ.filter (fun i=>(words x).eval (node i)=received i)
    have required : agreement≤hits.card:=enough x (sub hx)
    have h : hits.card≤(hits \ sites).card+sites.card:=card_le_card_sdiff_add_card
    have left : agreement-sites.card≤(hits \ sites).card:=Nat.sub_le_of_le_add (required.trans h)
    apply left.trans
    apply card_le_card
    intro i hi
    obtain ⟨yes,no⟩:=mem_sdiff.mp hi
    apply (@Finset.mem_filter I (fun j=>aeval x (cut j)=0)
      (fun _=>Classical.propDecidable _) sitesᶜ i).mpr
    exact ⟨mem_compl.mpr no,(actual hx i).mpr (mem_filter.mp yes).2⟩

/-- Every finite subset of genuine regular marked words supplies the proper
cuts needed by the dimension induction, with price 2*n*d/agreement. -/
theorem supplies_tests {r u d agreement:ℕ} (rp:1≤r) (dp:0<d) (gap:d<agreement) (tame:d<p)
    (A B:Eqn (Fin 2) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (az:cap (fun _=>1) u A) (bz:cap (fun _=>1) u B)
    (W:Finset (Coordinates r u)) (words:Coordinates r u→Polynomial K)
    (params:Coordinates r u→Fin 2→FX) (received:I→K)
    (original:∀ x∈W,x=monomialPoint (bidegreeExponents (Fin 2) r u)
      (OdeEmbedding.point (params x) (atX (words x))))
    (distinct:Set.InjOn words (W:Set _)) (degree:∀ x∈W,(words x).natDegree≤d)
    (fixed:∀ x∈W,∀ j,Differential.deriv (params x j)=0)
    (law:∀ x∈W,evaluate (params x) (atX (words x)) A * atX (words x).derivative =
      evaluate (params x) (atX (words x)) B)
    (regular:∀ x∈W,evaluate (params x) (atX (words x)) A≠0)
    (enough:∀ x∈W,agreement≤(univ.filter (fun i=> (words x).eval (node i)=received i)).card) :
    AdaptiveIncidence.Tests (ι:=I) W (price (Fintype.card I) d agreement) := by
  apply supplies_from_nodes dp gap W words received distinct degree enough
  intro sites t short td i
  obtain ⟨cut,bound,detect⟩:=OdeEmbedding.exists_cut sites received d t short
    (td.trans_lt tame) rp A B ay byDeg az bz i
  refine ⟨cut,bound,?_⟩
  intro x hx common
  have eq:=detect (params x) (words x) (fixed x hx) (degree x hx) common (law x hx) (regular x hx)
  rwa [← original x hx] at eq

end
end Research6969.MarkedAdaptive
end Z6969Source0543

-- Source: Research6969.NonlinearSurface
section Z6969Source0544
set_option autoImplicit true
namespace Research6969.NonlinearSurface
open _root_.Research6969
noncomputable section
open K1 (K I p node)
open K1_14 (FX atX)
open _root_.Research6966 B2351.Research6966 _root_.Research6966.NonlinearMarkRows _root_.Research6966.NonlinearMarkDegrees
open Research6969.MarkedAdaptive
open MvPolynomial Finset
open scoped BigOperators Classical Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

/-- The coefficient of a hypersurface in the fixed embedding counts the
whole regular marked family, including constant-seed components of its cuts. -/
theorem count {r u d agreement g v:ℕ} (rp:1≤r) (up:0<u) (dp:0<d) (gap:d<agreement)
    (possible:agreement≤Fintype.card I) (tame:d<p)
    (A B H:Eqn (Fin 2) FX) (ay:A.natDegree≤r) (byDeg:B.natDegree≤r+1)
    (az:cap (fun _=>1) u A) (bz:cap (fun _=>1) u B)
    (nonzero:H≠0) (hy:H.natDegree≤g) (hz:cap (fun _=>1) v H)
    (W:Finset (Coordinates r u)) (words:Coordinates r u→Polynomial K)
    (params:Coordinates r u→Fin 2→FX) (received:I→K)
    (original:∀ x∈W,x=monomialPoint (bidegreeExponents (Fin 2) r u)
      (OdeEmbedding.point (params x) (atX (words x))))
    (distinct:Set.InjOn words (W:Set _)) (degree:∀ x∈W,(words x).natDegree≤d)
    (fixed:∀ x∈W,∀ j,Differential.deriv (params x j)=0)
    (law:∀ x∈W,evaluate (params x) (atX (words x)) A * atX (words x).derivative =
      evaluate (params x) (atX (words x)) B)
    (regular:∀ x∈W,evaluate (params x) (atX (words x)) A≠0)
    (surface:∀ x∈W,evaluate (params x) (atX (words x)) H=0)
    (enough:∀ x∈W,agreement≤(univ.filter (fun i=> (words x).eval (node i)=received i)).card) :
    (W.card:ℚ) ≤ ((g*u^2+2*v*r*u:ℕ):ℚ) * price (Fintype.card I) d agreement ^ 2 := by
  classical
  let R:=price (Fintype.card I) d agreement
  have apos : (0:ℚ)<agreement:=by exact_mod_cast dp.trans gap
  have one : 1≤R := by
    change 1≤2*(Fintype.card I:ℚ)*d/agreement
    rw [le_div_iff₀ apos,one_mul]
    exact_mod_cast (show agreement≤2*Fintype.card I*d from
      possible.trans ((Nat.le_mul_of_pos_left _ (by decide:0<2)).trans (Nat.le_mul_of_pos_right _ dp)))
  rcases W.eq_empty_or_nonempty with empty|⟨x₀,h₀⟩
  · rw [empty,card_empty,Nat.cast_zero]
    positivity
  let raw:=OdeEmbedding.poly H
  let J:Ideal (MvPolynomial (Option (Fin 2)) FX):=Ideal.span {raw}
  let M:=bidegreeMap (Fin 2) FX r u
  let D:=J.comap M
  have actual (x) (hx:x∈W) : OdeEmbedding.point (params x) (atX (words x))∈zeroLocus FX J := by
    apply mem_zeroLocus_iff_le_ker_aeval.mpr
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    exact RingHom.mem_ker.mpr ((OdeEmbedding.evaluate_poly H ..).trans (surface x hx))
  have proper : J≠⊤ := by
    intro top
    have zero:=actual x₀ h₀ (1:MvPolynomial (Option (Fin 2)) FX) (by simp [top])
    simpa using zero
  have nz : raw≠0 := fun eq=>nonzero ((optionEquivLeft FX (Fin 2)).symm.injective (by simpa [raw,OdeEmbedding.poly] using eq))
  have dims : (affineHilbertPolynomial D).natDegree=2 := by
    have h:=natDegree_affineHilbertPolynomial_comap_bidegreeMap_span_singleton (σ:=Fin 2) rp up nz proper
    simpa [D,J,M,Nat.card_eq_fintype_card] using h
  have sumBound : (∑ Q∈D.minimalPrimesFinset,affineDegree Q)≤((g*u^2+2*v*r*u:ℕ):ℚ) := by
    apply (sum_affineDegree_minimalPrimes_comap_bidegreeMap_span_singleton_le rp up raw).trans
    have bound:=affineDegree_comap_bidegreeMap_span_singleton_le rp up nz (OdeEmbedding.poly_bound hy hz)
    simpa [Nat.card_eq_fintype_card] using bound
  have tests:=supplies_tests rp dp gap tame A B ay byDeg az bz W words params received
    original distinct degree fixed law regular enough
  apply card_le_mul_pow_of_forall_mem_zeroLocus D.minimalPrimesFinset
    (fun Q hQ=>(natDegree_affineHilbertPolynomial_le_of_le (Ideal.mem_minimalPrimesFinset.mp hQ).le).trans_eq dims)
    sumBound one W
  · intro x hx
    have on : x∈zeroLocus FX D := by
      intro f hf
      rw [original x hx,aeval_monomialPoint,←bidegreeMap_eq_monomialMap r u]
      exact actual x hx _ hf
    obtain ⟨Q,hQ,yes⟩:=exists_retainedMinimalPrime_of_mem_zeroLocus D 1 x on (by simp)
    exact ⟨Q,Ideal.mem_minimalPrimesFinset.mpr (Ideal.mem_retainedMinimalPrimes.mp hQ).1,yes⟩
  · intro Q hQ
    have : Q.IsPrime := (Ideal.mem_minimalPrimesFinset.mp hQ).isPrime
    rw [K1_11.ncard_inter_filter]
    exact AdaptiveIncidence.prime_count W one tests Q _ (filter_subset _ _)
      (fun x hx=>(mem_filter.mp hx).2)

end
end Research6969.NonlinearSurface
end Z6969Source0544

end Merged_Z6969Pack0528

-- merged module Z6969Pack0534
section Merged_Z6969Pack0534

set_option Elab.async false

-- Source: Research6969.NativeSurfaceCount
section Z6969Source0550
set_option autoImplicit true
namespace Research6969.NativeSurfaceCount
open _root_.Research6969
noncomputable section
open K1 (K I node p)
open K1_14 (FX L Jet Equation atX liftPoly seedEmbedding graphEval jetAt)
open K1_14_3 (Surface ProjectedProduct SeedField)
open _root_.Research6966 B2351.Research6966
open _root_.Research6966.PadeNativeQuotient (Native)
open _root_.Research6966.NativeGraphExceptional (den rhs)
open _root_.Research6966.NonlinearMarkRows (evaluate)
open _root_.Research6966.NonlinearMarkDegrees (cap)
open Research6969.MarkedAdaptive (Coordinates price)
open Finset Polynomial
open scoped Classical BigOperators Differential
attribute [local instance] GenericPhysicalCentre.physical GenericPhysicalCentre.seeds
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

def label (t:K) : Fin 2→FX := ![seedEmbedding t,seedEmbedding t^p]
private theorem fixed_power {E:Type*} [Field E] [Differential E] (x:E)
    (constant:Differential.deriv x=0) (n:ℕ) : Differential.deriv (x^n)=0 := by
  induction n with
  | zero=>simp
  | succ n ih=>rw [pow_succ,Derivation.leibniz,constant,ih,smul_zero,smul_zero,add_zero]
private theorem fixed_pair (v:FX) (n:ℕ) (hv:Differential.deriv v=0) (j:Fin 2) :
    Differential.deriv ((![v,v^n]:Fin 2→FX) j)=0 := by
  fin_cases j
  · exact hv
  · exact fixed_power v hv n
theorem label_fixed (t:K) (j:Fin 2) : Differential.deriv (label t j)=0 := by
  apply fixed_pair _ p _ j
  change Differential.deriv (algebraMap (Polynomial L) FX (C (algebraMap K L t)))=0
  rw [GenericPhysicalCentre.physical_poly,derivative_C,map_zero]

private theorem total_cap {u:ℕ} {Q:Equation} (caps:∀ i,(Q.coeff i).totalDegree≤u) :
    cap (fun _=>1) u Q := by
  intro i
  apply MvPolynomial.mem_restrictWeightAtMost.mpr
  intro m hm
  have d: m.degree≤u := (MvPolynomial.le_totalDegree hm).trans (caps i)
  simpa [Finsupp.weight_apply,Finsupp.degree_apply,Finsupp.sum] using d

/-- Price regular words on any nonzero ordinate equation over the native seeds. -/
theorem regular_equation {a₀ : P1.Words} {deleted : Finset I} {maxHeight agreement d U V:ℕ}
    {M:P1.ModelAt maxHeight a₀ deleted} {Γ T:Finset K} (F:P1.FamilyAt agreement M Γ)
    (sub:T⊆Γ) {H:Equation} (hn:H≠0)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree) (up:0<U)
    (hU:∀ j i,((N.poly.coeff j).coeff i).totalDegree≤U)
    (hV:∀ i,(H.coeff i).totalDegree≤V)
    (physical:(131071:ℤ)+M.overhead≤d) (dp:0<d) (gap:d<agreement)
    (possible:agreement≤Fintype.card I) (tame:d<p)
    (ode:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) (den N)*atX (F.scalar z).derivative=
      evaluate (label (M.label z)) (atX (F.scalar z)) (rhs N))
    (on:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) H=0)
    (regular:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) (den N)≠0) :
    (T.card:ℚ) ≤ ((H.natDegree*U^2+2*V*(G.graphDegree-1)*U:ℕ):ℚ)*price (Fintype.card I) d agreement^2 := by
  classical
  let r:=G.graphDegree-1
  have rp:1≤r:=by dsimp [r];omega
  have li : Function.Injective M.label := fun x y same=>sub_left_injective (b:=M.shift) same
  let encode (z:K):Coordinates r U:=MvPolynomial.monomialPoint
    (MvPolynomial.bidegreeExponents (Fin 2) r U) (OdeEmbedding.point (label (M.label z)) (atX (F.scalar z)))
  have inject : Function.Injective encode := by
    intro z y same
    have eq:=MvPolynomial.monomialPoint_injective (fun i=>MvPolynomial.single_mem_bidegreeExponents rp up i)
      (show encode z=encode y from same)
    exact li (seedEmbedding.injective (congrFun eq (some 0)))
  let W:=T.image encode
  let back:=Function.invFun encode
  have inverse (z:K):back (encode z)=z:=Function.leftInverse_invFun inject z
  have membership {x} (hx:x∈W) : back x∈T ∧ encode (back x)=x := by
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hx
    rw [inverse]
    exact ⟨hz,rfl⟩
  have fam {x} (hx:x∈W):back x∈Γ:=sub ((membership hx).1)
  obtain ⟨dy,ny⟩:=NativeGraphMarks.equation_degrees N gp
  have hdeg {x} (hx:x∈W) : (F.scalar (back x)).natDegree≤d := by
    rcases (F.mark _ (fam hx)).scalar_degree with zero|bnd
    · simp [zero]
    · change ((F.scalar (back x)).natDegree:ℤ)≤131071+M.overhead at bnd
      omega
  have counted:=NonlinearSurface.count rp up dp gap possible tame (den N) (rhs N) H dy
    (ny.trans (by dsimp [r];omega)) (total_cap (hU 1)) (total_cap (fun i=>by
      simpa [rhs,coeff_neg] using hU 0 i)) hn le_rfl (total_cap hV)
    W (fun x=>F.scalar (back x)) (fun x=>label (M.label (back x))) M.word
    (fun _ hx=>(membership hx).2.symm) (by
      intro x hx y hy eq
      have same:=F.distinct (fam hx) (fam hy) eq
      exact (membership hx).2.symm.trans ((congrArg encode same).trans (membership hy).2))
    (fun _ hx=>hdeg hx) (fun _ _=>label_fixed _)
    (fun _ hx=>ode _ ((membership hx).1)) (fun _ hx=>regular _ (membership hx).1)
    (fun _ hx=>on _ ((membership hx).1)) (by
      intro x hx
      let mark:=F.mark _ (fam hx)
      refine mark.bad.agreement.trans (card_le_card ?_)
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,mark.scalar_hits i hi⟩)
  rwa [show W.card=T.card from card_image_of_injective _ inject] at counted

theorem price_equation {a₀ : P1.Words} {deleted : Finset I} {maxHeight agreement d U V:ℕ}
    {M:P1.ModelAt maxHeight a₀ deleted} {Γ T:Finset K} (F:P1.FamilyAt agreement M Γ)
    (sub:T⊆Γ) {H:Equation} (hn:H≠0)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree) (up:0<U)
    (hU:∀ j i,((N.poly.coeff j).coeff i).totalDegree≤U)
    (hV:∀ i,(H.coeff i).totalDegree≤V) (small:(2*G.graphDegree-1)*U<p)
    (physical:(131071:ℤ)+M.overhead≤d) (dp:0<d) (gap:d<agreement)
    (possible:agreement≤Fintype.card I) (tame:d<p)
    (ode:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) (den N)*atX (F.scalar z).derivative=
      evaluate (label (M.label z)) (atX (F.scalar z)) (rhs N))
    (on:∀ z∈T,evaluate (label (M.label z)) (atX (F.scalar z)) H=0) :
    (T.card:ℚ) ≤ ((2*G.graphDegree-1)*((p+1)*U):ℕ)+
      ((H.natDegree*U^2+2*V*(G.graphDegree-1)*U:ℕ):ℚ)*price (Fintype.card I) d agreement^2 := by
  classical
  let ev (z:K):=evaluate (label (M.label z)) (atX (F.scalar z))
  let bad:=T.filter (fun z=>ev z (den N)=0)
  let good:=T\bad
  have goodsub:good⊆T:=sdiff_subset
  have ordinary z (hz:z∈good) : ev z (den N)≠0 :=
    fun zero=>(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨goodsub hz,zero⟩)
  have li : Function.Injective M.label := fun x y same=>sub_left_injective (b:=M.shift) same
  have badcap:=NativeGraphExceptional.singular_count N gp (fun _=>U)
    (fun j i z=>(MvPolynomial.degreeOf_le_totalDegree ..).trans (hU j i)) small bad _ li.injOn
    (fun z=>atX (F.scalar z)) (fun z h=>(mem_filter.mp h).2) (by
      intro z hz
      have eq:=ode z (mem_filter.mp hz).1
      rw [(mem_filter.mp hz).2,zero_mul] at eq
      exact eq.symm)
  have counted:=regular_equation F (goodsub.trans sub) hn N gp nonlinear up hU hV physical dp gap possible tame
    (fun z hz=>ode z (goodsub hz)) (fun z hz=>on z (goodsub hz)) ordinary
  have total:good.card+bad.card=T.card:=card_sdiff_add_card_eq_card (filter_subset _ _)
  rw [←total,Nat.cast_add,add_comm (good.card:ℚ)]
  have singular : bad.card≤(2*G.graphDegree-1)*((p+1)*U) := by
    simpa only [Nat.add_mul,Nat.one_mul,Nat.add_comm U] using badcap
  exact add_le_add (by exact_mod_cast singular) counted

theorem price_owned {a₀ : P1.Words} {deleted : Finset I} {maxHeight agreement d U V:ℕ}
    {M:P1.ModelAt maxHeight a₀ deleted} {Γ T:Finset K} (F:P1.FamilyAt agreement M Γ)
    (sub:T⊆Γ) {S:Finset Surface} {H:Equation} (project:ProjectedProduct S H)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree) (up:0<U)
    (hU:∀ j i,((N.poly.coeff j).coeff i).totalDegree≤U)
    (hV:∀ i,(H.coeff i).totalDegree≤V) (small:(2*G.graphDegree-1)*U<p)
    (physical:(131071:ℤ)+M.overhead≤d) (dp:0<d) (gap:d<agreement)
    (possible:agreement≤Fintype.card I) (tame:d<p)
    (owned:∀ z∈T,∃ Q∈S,N.poly∈Q.asIdeal ∧ ∀ P∈Q.asIdeal,jetAt P (M.label z) (F.scalar z)=0) :
    (T.card:ℚ) ≤ ((2*G.graphDegree-1)*((p+1)*U):ℕ)+
      ((H.natDegree*U^2+2*V*(G.graphDegree-1)*U:ℕ):ℚ)*price (Fintype.card I) d agreement^2 := by
  apply price_equation F sub project.primitive.ne_zero N gp nonlinear up hU hV small physical dp gap possible tame
  · intro z hz
    obtain ⟨Q,_,owner,mark⟩:=owned z hz
    exact NativeGraphMarks.mark_law N gp owner mark
  · intro z hz
    obtain ⟨Q,hQ,_,mark⟩:=owned z hz
    have h:=mark (C H) (project.vanishes Q hQ)
    simpa [K1_14.jetAt,evaluate,label,graphEval] using h



/-- Convert the geometric bound to the two integer coefficients charged
by the retained-word ledgers. Each ceiling is rounded upwards once. -/
theorem round_price {marks bad g v r u n a d:ℕ}
    (count : (marks:ℚ) ≤ bad + ((g*u^2+2*v*r*u:ℕ):ℚ)*price n d a^2) :
    let seed:ℕ:=⌈price n d a*u⌉₊+4
    let ordinate:ℕ:=⌈price n d a*r+((n-d:ℕ):ℚ)/(a-d:ℕ)⌉₊+4
    marks≤bad+g*seed^2+2*v*seed*ordinate := by
  let R:=price n d a
  let seed:ℕ:=⌈R*u⌉₊+4
  let ordinate:ℕ:=⌈R*r+((n-d:ℕ):ℚ)/(a-d:ℕ)⌉₊+4
  have positive : 0≤R := by dsimp [R,MarkedAdaptive.price];positivity
  have hs : R*u≤(seed:ℚ) := (Nat.le_ceil _).trans (by dsimp [seed];push_cast;linarith)
  have ho : R*r≤(ordinate:ℚ) := by
    have mu : (0:ℚ)≤((n-d:ℕ):ℚ)/(a-d:ℕ) := by positivity
    calc R*r ≤ R*r+((n-d:ℕ):ℚ)/(a-d:ℕ) := le_add_of_nonneg_right mu
      _ ≤ (⌈R*r+((n-d:ℕ):ℚ)/(a-d:ℕ)⌉₊:ℚ) := Nat.le_ceil _
      _ ≤ _ := by dsimp [ordinate];push_cast;linarith
  have mult : R*u*(R*r) ≤ (seed:ℚ)*ordinate :=
    mul_le_mul hs ho (by positivity) (by positivity)
  have sq : (R*u)^2 ≤ (seed:ℚ)^2 := by
    rw [pow_two,pow_two];exact mul_le_mul hs hs (by positivity) (by positivity)
  have total : (marks:ℚ) ≤ (bad:ℚ)+g*(seed:ℚ)^2+2*v*seed*ordinate := calc
    _ ≤ (bad:ℚ)+((g*u^2+2*v*r*u:ℕ):ℚ)*R^2 := count
    _ = bad+g*(R*u)^2+(2*v:ℚ)*(R*u*(R*r)) := by push_cast;ring
    _ ≤ bad+g*(seed:ℚ)^2+(2*v:ℚ)*((seed:ℚ)*ordinate) :=
      add_le_add (add_le_add (le_refl (bad:ℚ)) (mul_le_mul_of_nonneg_left sq (Nat.cast_nonneg g)))
        (mul_le_mul_of_nonneg_left mult (by positivity))
    _ = _ := by ring
  exact_mod_cast total

end
end Research6969.NativeSurfaceCount
end Z6969Source0550

-- Source: Research6969.JointRouted
section Z6969Source0551
set_option autoImplicit true
namespace Research6969.JointRouted
open _root_.Research6969
noncomputable section
open K1 (K I p)
open K1_14 (FX Seeds Jet Equation graphEval jetAt atX)
open K1_14_3 (Surface ProjectedProduct SeedField)
open _root_.Research6966 B2351.Research6966
open _root_.Research6966.PadeNativeQuotient (Native)
open _root_.Research6966.NativeGraphExceptional (den rhs)
open _root_.Research6966.NonlinearMarkRows (evaluate)
open NativeSurfaceCount (label regular_equation round_price)
open Finset Polynomial
open scoped Classical Differential
set_option maxRecDepth 7000
set_option maxHeartbeats 1100000

abbrev seedWeight (d U:ℕ):ℕ:=⌈MarkedAdaptive.price (Fintype.card I) d 179662*U⌉₊+4
abbrev ordWeight (d r:ℕ):ℕ:=⌈MarkedAdaptive.price (Fintype.card I) d 179662*r+
  ((Fintype.card I-d:ℕ):ℚ)/(179662-d:ℕ)⌉₊+4

theorem natCeil_div (a b : ℕ) (hb : 0 < b) : ⌈(a : ℚ) / (b : ℚ)⌉₊ = (a + b - 1) / b := by
  have hbq : (0 : ℚ) < b := by exact_mod_cast hb
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hbq]
    have h1 : (a + b - 1) / b * b + (a + b - 1) % b = a + b - 1 := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
    have h2 : (a + b - 1) % b < b := Nat.mod_lt _ hb
    have : a ≤ (a + b - 1) / b * b := by
      generalize (a + b - 1) / b * b = m at h1 ⊢
      generalize (a + b - 1) % b = r at h1 h2
      omega
    exact_mod_cast this
  · have hc : (a : ℚ) / b ≤ (⌈(a : ℚ) / b⌉₊ : ℚ) := Nat.le_ceil _
    rw [div_le_iff₀ hbq] at hc
    have hc' : a ≤ ⌈(a : ℚ) / b⌉₊ * b := by exact_mod_cast hc
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hb, Nat.succ_mul]
    omega

theorem seedWeight_eq (d U : ℕ) :
    seedWeight d U = (2 * 262144 * d * U + 179662 - 1) / 179662 + 4 := by
  unfold seedWeight
  rw [show Fintype.card K1.I = 262144 from Fintype.card_fin (2^18)]
  unfold Research6969.MarkedAdaptive.price
  have : (2 * ((262144 : ℕ) : ℚ) * d / (179662 : ℕ) * U) = ((2 * 262144 * d * U : ℕ) : ℚ) / ((179662 : ℕ) : ℚ) := by
    push_cast; ring
  rw [this, natCeil_div _ _ (by norm_num)]


/-- At a regular rescue mark the exclusive polynomial and the graph law
hold on the same word. Either counting theorem applies to this same set. -/
theorem invoice_optional {u del} {M:P1.ModelAt 33911 u del} {Γ S:Finset K}
    (F:P1.FamilyAt 179662 M Γ) (sub:S⊆Γ) (hi:M.overhead.toNat≤2733)
    {A B:Finset Surface} {f g h:Equation} (main:JointProjection.Product A f)
    (rescue:JointProjection.Product B g) (union:JointProjection.Product (A∪B) h)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree)
    {degree U:ℕ} (pos:0<U) (dp:0<degree) (phys:131071+M.overhead≤(degree:ℤ))
    (gap:degree<179662) (tame:degree<p)
    (width:∀ j i,((N.poly.coeff j).coeff i).totalDegree≤U)
    (grade:h.natDegree<64)
    (smallF:(2*h.natDegree-1)*K1_14_4.seedDegree f<p)
    (smallG:(2*h.natDegree-1)*K1_14_4.seedDegree g<p)
    (owners:∀z∈S,∃Q∈A∪B,∀P∈Q.asIdeal,jetAt P (M.label z) (F.scalar z)=0)
    (law:∀ z∈S,jetAt (C f) (M.label z) (F.scalar z)≠0 →
      evaluate (label (M.label z)) (atX (F.scalar z)) (den N)*atX (F.scalar z).derivative=
      evaluate (label (M.label z)) (atX (F.scalar z)) (rhs N))
    (regular:∀ z∈S,jetAt (C f) (M.label z) (F.scalar z)≠0 →
      evaluate (label (M.label z)) (atX (F.scalar z)) (den N)≠0) :
    ∃ j w:ℕ,f.natDegree+j=h.natDegree ∧ j≤g.natDegree ∧ w≤K1_14_4.seedDegree g ∧
      S.card≤JointMarked.price f.natDegree (K1_14_4.seedDegree f)+
        min (JointMarked.price j w) (j*seedWeight degree U^2+
          2*w*seedWeight degree U*ordWeight degree (G.graphDegree-1)) := by
  classical
  obtain ⟨e,eq,dvd,enz,sum,sep⟩:=JointProjection.exclusive main rescue union
  obtain ⟨prim,seed⟩:=JointProjection.remainder rescue dvd
  let ev (z:K):Equation→+*FX:=eval₂RingHom (graphEval (M.label z)) (atX (F.scalar z))
  let P:=S.filter fun z=>ev z f=0
  let E:=S\P
  have psub:P⊆S:=filter_subset _ _
  have esub:E⊆S:=sdiff_subset
  have actual (z) (hz:z∈S):ev z h=0:=by
    obtain ⟨Q,hQ,hit⟩:=owners z hz
    simpa [ev,jetAt] using hit (C h) (union.vanishes hQ)
  have read (z) (q:Equation):ev z q=(q.map (graphEval (M.label z))).eval (atX (F.scalar z)):=by
    simp [ev,Polynomial.eval_map]
  have absent z (hz:z∈E):ev z f≠0:=fun zero=>(mem_sdiff.mp hz).2 (mem_filter.mpr ⟨esub hz,zero⟩)
  have outside z (hz:z∈E):jetAt (C f) (M.label z) (F.scalar z)≠0:=by simpa [jetAt,ev] using absent z hz
  have cell z (hz:z∈E):ev z e=0:=by
    have atZ:=actual z (esub hz)
    rw [eq,map_mul] at atZ
    exact (mul_eq_zero.mp atZ).resolve_left (absent z hz)
  have lp:f.natDegree≤h.natDegree:=by omega
  have le':e.natDegree≤h.natDegree:=by omega
  have priceP:=JointMarked.owned_count F (psub.trans sub) hi f main.primitive main.separable (lp.trans_lt grade) le_rfl
    ((Nat.mul_le_mul_right _ (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 lp) 1)).trans_lt smallF) (by
      intro z hz;rw [←read];exact (mem_filter.mp hz).2)
  have priceE:=JointMarked.owned_count F (esub.trans sub) hi e prim sep (le'.trans_lt grade) le_rfl
    ((Nat.mul_le_mul (Nat.sub_le_sub_right (Nat.mul_le_mul_left 2 le') 1) seed).trans_lt smallG)
    (fun z hz=>(read z e).symm.trans (cell z hz))
  have fit:179662≤Fintype.card I:=by rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)]; decide
  have charged:=regular_equation F (esub.trans sub) enz N gp nonlinear pos width
    ((K1_14_4.seedDegree_le_iff ..).mp le_rfl) phys dp gap fit tame
    (fun z hz=>law z (esub hz) (outside z hz)) (fun z hz=>cell z hz)
    (fun z hz=>regular z (esub hz) (outside z hz))
  have q:=round_price (bad:=0) (g:=e.natDegree) (v:=K1_14_4.seedDegree e) (r:=G.graphDegree-1) (u:=U)
    (n:=Fintype.card I) (a:=179662) (d:=degree) (by simpa using charged)
  simp only [Nat.zero_add] at q
  have priceBoth:=le_min priceE q
  refine ⟨_,_,sum,natDegree_le_of_dvd dvd rescue.primitive.ne_zero,seed,?_⟩
  have part:E.card+P.card=S.card:=card_sdiff_add_card_eq_card psub
  rw [←part,Nat.add_comm E.card]
  exact Nat.add_le_add priceP priceBoth

theorem invoice {u del} {M:P1.ModelAt 33911 u del} {Γ S:Finset K}
    (F:P1.FamilyAt 179662 M Γ) (sub:S⊆Γ) (hi:M.overhead.toNat≤2733)
    {A B:Finset Surface} {f g h:Equation} (main:ProjectedProduct A f)
    (rescue:ProjectedProduct B g) (union:ProjectedProduct (A∪B) h)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree)
    {degree U:ℕ} (pos:0<U) (dp:0<degree) (phys:131071+M.overhead≤(degree:ℤ))
    (gap:degree<179662) (tame:degree<p)
    (width:∀ j i,((N.poly.coeff j).coeff i).totalDegree≤U)
    (grade:h.natDegree<64)
    (smallF:(2*h.natDegree-1)*K1_14_4.seedDegree f<p)
    (smallG:(2*h.natDegree-1)*K1_14_4.seedDegree g<p)
    (owners:∀z∈S,∃Q∈A∪B,∀P∈Q.asIdeal,jetAt P (M.label z) (F.scalar z)=0)
    (law:∀ z∈S,jetAt (C f) (M.label z) (F.scalar z)≠0 →
      evaluate (label (M.label z)) (atX (F.scalar z)) (den N)*atX (F.scalar z).derivative=
      evaluate (label (M.label z)) (atX (F.scalar z)) (rhs N))
    (regular:∀ z∈S,jetAt (C f) (M.label z) (F.scalar z)≠0 →
      evaluate (label (M.label z)) (atX (F.scalar z)) (den N)≠0) :
    ∃ j w:ℕ,f.natDegree+j=h.natDegree ∧ w≤K1_14_4.seedDegree g ∧
      S.card≤JointMarked.price f.natDegree (K1_14_4.seedDegree f)+
        min (JointMarked.price j w) (j*seedWeight degree U^2+
          2*w*seedWeight degree U*ordWeight degree (G.graphDegree-1)) :=
  by
    obtain ⟨j,w,sum,_,wid,fee⟩:=invoice_optional F sub hi (Or.inl main) (Or.inl rescue) (Or.inl union)
      N gp nonlinear pos dp phys gap tame width grade smallF smallG owners law regular
    exact ⟨j,w,sum,wid,fee⟩

end
end Research6969.JointRouted
end Z6969Source0551

-- Source: Research6969.JointLedger
section Z6969Source0552
set_option autoImplicit true
namespace Research6969.JointLedger
open _root_.Research6969
noncomputable section
open K1 (p I)
open JointMarked (price)
open JointRouted (seedWeight ordWeight)

structure Book where
  fee : ℕ
  seedMass : ℕ
  ordinateCredit : ℕ
  seedCredit : ℕ

def coefficient (e:ℕ):ℕ:=(B2351.Research6969.Near6969FactorPrice.rate (max 3 e)+2*e-1)*p
def markedDebit (b:Book) (e:ℕ) : ℕ :=
  if e=0 then 0 else (coefficient e-b.seedCredit)*b.seedMass+(max 3 e-1)*e
def graphDebit (b:Book) (e x y:ℕ) : ℕ :=
  e*x^2+(2*x*y-b.seedCredit)*b.seedMass

private theorem with_credit (rate credit v cap:ℕ) (room:v≤cap):
    rate*v≤credit*v+(rate-credit)*cap := by
  have h:rate≤credit+(rate-credit):=by omega
  exact (Nat.mul_le_mul_right v h).trans (by rw [Nat.add_mul]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ room) _)

theorem marked_le (b:Book) (e v:ℕ) (room:v≤b.seedMass):
    price e v≤b.seedCredit*v+markedDebit b e := by
  by_cases zero:e=0
  · simp [zero,price,markedDebit]
  · simp only [price,markedDebit,ite_eq_right zero]
    rw [←Nat.mul_assoc]
    exact (Nat.add_le_add_right (with_credit (coefficient e) b.seedCredit v b.seedMass room) _).trans_eq (Nat.add_assoc ..)

theorem graph_le (b:Book) (e v x y:ℕ) (room:v≤b.seedMass) :
    e*x^2+2*v*x*y≤b.seedCredit*v+graphDebit b e x y := by
  have pay:=with_credit (2*x*y) b.seedCredit v b.seedMass room
  rw [show 2*v*x*y=(2*x*y)*v by ring]
  unfold graphDebit
  omega

def Pass (main rescue:Book) (x y limit i j:ℕ):Prop :=
  main.fee+rescue.fee+markedDebit main i+min (markedDebit rescue j) (graphDebit rescue j x y)
    ≤limit+main.ordinateCredit*i+rescue.ordinateCredit*j

instance (main rescue:Book) (x y limit i j:ℕ) : Decidable (Pass main rescue x y limit i j) := by
  unfold Pass
  infer_instance

/-- The same two credits are consumed by both sides of the minimum on
the exclusive rescue equation. Each surviving degree enters its own bill once. -/
theorem consume (main rescue:Book) {total paid surviving i j v w x y limit:ℕ}
    (cover:total≤surviving+paid)
    (paidPrefix:paid+main.ordinateCredit*i+main.seedCredit*v+rescue.ordinateCredit*j+rescue.seedCredit*w≤main.fee+rescue.fee)
    (routed:surviving≤price i v+min (price j w) (j*x^2+2*w*x*y))
    (mainCap:v≤main.seedMass) (rescueCap:w≤rescue.seedMass) (done:Pass main rescue x y limit i j) :
    total≤limit := by
  have mp:=marked_le main i v mainCap
  have ep:=marked_le rescue j w rescueCap
  have gp:=graph_le rescue j w x y rescueCap
  have mn:=min_le_min ep gp
  rw [Nat.add_min_add_left] at mn
  unfold Pass at done
  omega

end
end Research6969.JointLedger
end Z6969Source0552

-- Source: Research6969.GradeTable
section Z6969Source0553
set_option autoImplicit true
namespace Research6969.GradeTable
open _root_.Research6969
open JointLedger

def first (test:ℕ→Bool):ℕ→Bool
  | 0=>true
  | n+1=>test n && first test n

theorem entry {f:ℕ→Bool} {n:ℕ} (ok:first f n=true) {i:ℕ} (hi:i<n):f i=true:=by
  induction n with
  | zero=>omega
  | succ n ih=>
    have hs:=Bool.and_eq_true_iff.mp ok
    by_cases same:i=n
    · simpa [same] using hs.1
    · exact ih hs.2 (by omega)

def check (m r:Book) (x y limit n:ℕ):Bool :=
  first (fun i=>first (fun j=>decide (Pass m r x y limit i j)) (n+1-i)) (n+1)

theorem checked {m r:Book} {x y limit n:ℕ} (ok:check m r x y limit n=true) :
    ∀ i j:Fin (n+1),i.val+j.val≤n→Pass m r x y limit i.val j.val:=by
  intro i j sum
  let f:=fun i=>first (fun j=>decide (Pass m r x y limit i j)) (n+1-i)
  have row:=entry (show first f (n+1)=true from ok) i.isLt
  exact of_decide_eq_true (entry row (show j.val<n+1-i.val by omega))

end Research6969.GradeTable
end Z6969Source0553

-- Source: Research6969.JointSmallCertificates
section Z6969Source0554
set_option autoImplicit true
namespace Research6969.SmallCertificates
open _root_.Research6969
open JointLedger
open JointRouted (seedWeight ordWeight)
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

abbrev primary1 : Book := ⟨208977856217360018,5503,126979896095280,1816676828996⟩
abbrev rescue1 : Book := ⟨35396996860011896,24839,206646633540,208389551481⟩
theorem seed_price1 : seedWeight 133658 1=390022 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill1 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary1 rescue1 390022 390025 280000000000000000 i.val j.val := by decide +kernel

abbrev primary2 : Book := ⟨206784816902497533,5458,126881882836380,1816710589896⟩
abbrev rescue2 : Book := ⟨33555902789932755,21876,413291143800,215369846589⟩
theorem seed_price2 : seedWeight 133658 2=780040 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill2 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary2 rescue2 780040 390025 280000000000000000 i.val j.val := by decide +kernel

abbrev primary3 : Book := ⟨205163743704498632,5429,126684668343420,1816777241024⟩
abbrev rescue3 : Book := ⟨31562819567379330,20959,619935654060,216390639020⟩
theorem seed_price3 : seedWeight 133658 3=1170058 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill3 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary3 rescue3 1170058 390025 280000000000000000 i.val j.val := by decide +kernel

abbrev primary4 : Book := ⟨203620522385144268,5388,126469137375540,1816850271928⟩
abbrev rescue4 : Book := ⟨29656481824614350,20046,826579633500,217412440380⟩
theorem seed_price4 : seedWeight 133658 4=1560076 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill4 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary4 rescue4 1560076 390025 280000000000000000 i.val j.val := by decide +kernel

abbrev primary5 : Book := ⟨202265088232680479,5350,126245256078240,1816926490928⟩
abbrev rescue5 : Book := ⟨27933872574870577,17929,1033224143760,218435218305⟩
theorem seed_price5 : seedWeight 133658 5=1950094 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill5 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary5 rescue5 1950094 390025 280000000000000000 i.val j.val := by decide +kernel

abbrev primary6 : Book := ⟨200653590310844091,5312,126021374780940,1817002709928⟩
abbrev rescue6 : Book := ⟨26107760820581476,17082,1239868654020,219459008444⟩
theorem seed_price6 : seedWeight 133658 6=2340112 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill6 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary6 rescue6 2340112 390025 280000000000000000 i.val j.val := by decide +kernel

abbrev primary7 : Book := ⟨199457310941758426,5274,125801717218380,1817077186896⟩
abbrev rescue7 : Book := ⟨26485888317975189,16728,1446513164280,220786655515⟩
theorem seed_price7 : seedWeight 133658 7=2730129 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill7 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary7 rescue7 2730129 390025 280000000000000000 i.val j.val := by decide +kernel

abbrev primary8 : Book := ⟨198226275554221119,5237,125582060186640,1817151668048⟩
abbrev rescue8 : Book := ⟨22911978384408691,16463,1653157143720,221547035032⟩
theorem seed_price8 : seedWeight 133658 8=3120147 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill8 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary8 rescue8 3120147 390025 280000000000000000 i.val j.val := by decide +kernel

abbrev primary9 : Book := ⟨196332023333319050,5200,125364515287680,1817225811096⟩
abbrev rescue9 : Book := ⟨22784600830902022,16521,1859801653980,223132847495⟩
theorem seed_price9 : seedWeight 133658 9=3510165 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill9 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary9 rescue9 3510165 390025 280000000000000000 i.val j.val := by decide +kernel

abbrev primary10 : Book := ⟨194970629406290852,5164,125149081990680,1817299081036⟩
abbrev rescue10 : Book := ⟨20068502380277076,14832,2066446164240,225057901428⟩
theorem seed_price10 : seedWeight 133658 10=3900183 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill10 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary10 rescue10 3900183 390025 280000000000000000 i.val j.val := by decide +kernel

abbrev primary11 : Book := ⟨194175800408613277,5128,124935761357280,1817371486236⟩
abbrev rescue11 : Book := ⟨19815918910764527,13578,2273090674500,228059351000⟩
theorem seed_price11 : seedWeight 133658 11=4290201 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill11 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary11 rescue11 4290201 390025 280000000000000000 i.val j.val := by decide +kernel

abbrev primary12 : Book := ⟨192865260408534800,5092,124722440193060,1817443887252⟩
abbrev rescue12 : Book := ⟨17782596283218989,12216,2479734653940,230005811000⟩
theorem seed_price12 : seedWeight 133658 12=4680219 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill12 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary12 rescue12 4680219 390025 280000000000000000 i.val j.val := by decide +kernel

abbrev primary13 : Book := ⟨191629153276772064,5056,124511231692440,1817515423528⟩
abbrev rescue13 : Book := ⟨15526724547481043,12070,2686379164200,230580796490⟩
theorem seed_price13 : seedWeight 133658 13=5070236 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill13 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary13 rescue13 5070236 390025 280000000000000000 i.val j.val := by decide +kernel

abbrev primary14 : Book := ⟨189594582923435309,5028,124287098786460,1817591782592⟩
abbrev rescue14 : Book := ⟨15101750791743483,10854,2893023674460,233898741000⟩
theorem seed_price14 : seedWeight 133658 14=5460254 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill14 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary14 rescue14 5460254 390025 280000000000000000 i.val j.val := by decide +kernel

abbrev primary15 : Book := ⟨189230633966027911,4992,124198287823080,1817621639236⟩
abbrev rescue15 : Book := ⟨13318269756741691,9781,3099668184720,235845206000⟩
theorem seed_price15 : seedWeight 133658 15=5850272 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill15 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary15 rescue15 5850272 390025 280000000000000000 i.val j.val := by decide +kernel

abbrev primary16 : Book := ⟨188121540515564895,4956,124136252482140,1817642785728⟩
abbrev rescue16 : Book := ⟨11750256050379035,8833,3306312164160,237791666000⟩
theorem seed_price16 : seedWeight 133658 16=6240290 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill16 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary16 rescue16 6240290 390025 280000000000000000 i.val j.val := by decide +kernel

abbrev primary17 : Book := ⟨185836113627544027,4921,124074217672020,1817663936404⟩
abbrev rescue17 : Book := ⟨11148947267397639,7996,3512956674420,239738131000⟩
theorem seed_price17 : seedWeight 133658 17=6630308 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill17 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary17 rescue17 6630308 390025 280000000000000000 i.val j.val := by decide +kernel

abbrev primary18 : Book := ⟨185565066833688859,4886,124013461076460,1817684545752⟩
abbrev rescue18 : Book := ⟨9407689166113652,7257,3719601184680,241684596000⟩
theorem seed_price18 : seedWeight 133658 18=7020326 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill18 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary18 rescue18 7020326 390025 280000000000000000 i.val j.val := by decide +kernel

theorem ordinate_price : ordWeight 133658 1=390025 := by
  unfold ordWeight MarkedAdaptive.price
  rw [show Fintype.card K1.I=262144 from Fintype.card_fin (2^18)]
  decide +kernel
end Research6969.SmallCertificates
end Z6969Source0554

-- Source: Research6969.ExtendedJointBills
section Z6969Source0555
set_option autoImplicit true
namespace Research6969.ExtendedJointBills
open _root_.Research6969
open JointLedger
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem bill1:∀ i j:Fin 22,i.val+j.val≤21→Pass SmallCertificates.primary1 SmallCertificates.rescue1 390022 390025 280000000000000000 i.val j.val:=by
  exact GradeTable.checked (n:=21) (by decide +kernel)

theorem bill2:∀ i j:Fin 23,i.val+j.val≤22→Pass SmallCertificates.primary2 SmallCertificates.rescue2 780040 390025 280000000000000000 i.val j.val:=by
  exact GradeTable.checked (n:=22) (by decide +kernel)

theorem bill3:∀ i j:Fin 24,i.val+j.val≤23→Pass SmallCertificates.primary3 SmallCertificates.rescue3 1170058 390025 280000000000000000 i.val j.val:=by
  exact GradeTable.checked (n:=23) (by decide +kernel)

theorem bill4:∀ i j:Fin 24,i.val+j.val≤23→Pass SmallCertificates.primary4 SmallCertificates.rescue4 1560076 390025 280000000000000000 i.val j.val:=by
  exact GradeTable.checked (n:=23) (by decide +kernel)

theorem bill5:∀ i j:Fin 25,i.val+j.val≤24→Pass SmallCertificates.primary5 SmallCertificates.rescue5 1950094 390025 280000000000000000 i.val j.val:=by
  exact GradeTable.checked (n:=24) (by decide +kernel)

theorem bill6:∀ i j:Fin 26,i.val+j.val≤25→Pass SmallCertificates.primary6 SmallCertificates.rescue6 2340112 390025 280000000000000000 i.val j.val:=by
  exact GradeTable.checked (n:=25) (by decide +kernel)

theorem bill7:∀ i j:Fin 26,i.val+j.val≤25→Pass SmallCertificates.primary7 SmallCertificates.rescue7 2730129 390025 280000000000000000 i.val j.val:=by
  exact GradeTable.checked (n:=25) (by decide +kernel)

theorem bill8:∀ i j:Fin 27,i.val+j.val≤26→Pass SmallCertificates.primary8 SmallCertificates.rescue8 3120147 390025 280000000000000000 i.val j.val:=by
  exact GradeTable.checked (n:=26) (by decide +kernel)

theorem bill9:∀ i j:Fin 28,i.val+j.val≤27→Pass SmallCertificates.primary9 SmallCertificates.rescue9 3510165 390025 280000000000000000 i.val j.val:=by
  exact GradeTable.checked (n:=27) (by decide +kernel)

theorem bill10:∀ i j:Fin 28,i.val+j.val≤27→Pass SmallCertificates.primary10 SmallCertificates.rescue10 3900183 390025 280000000000000000 i.val j.val:=by
  exact GradeTable.checked (n:=27) (by decide +kernel)

theorem bill11:∀ i j:Fin 29,i.val+j.val≤28→Pass SmallCertificates.primary11 SmallCertificates.rescue11 4290201 390025 280000000000000000 i.val j.val:=by
  exact GradeTable.checked (n:=28) (by decide +kernel)

theorem bill12:∀ i j:Fin 29,i.val+j.val≤28→Pass SmallCertificates.primary12 SmallCertificates.rescue12 4680219 390025 280000000000000000 i.val j.val:=by
  exact GradeTable.checked (n:=28) (by decide +kernel)

theorem bill13:∀ i j:Fin 30,i.val+j.val≤29→Pass SmallCertificates.primary13 SmallCertificates.rescue13 5070236 390025 280000000000000000 i.val j.val:=by
  exact GradeTable.checked (n:=29) (by decide +kernel)

theorem bill14:∀ i j:Fin 31,i.val+j.val≤30→Pass SmallCertificates.primary14 SmallCertificates.rescue14 5460254 390025 280000000000000000 i.val j.val:=by
  exact GradeTable.checked (n:=30) (by decide +kernel)

theorem bill15:∀ i j:Fin 31,i.val+j.val≤30→Pass SmallCertificates.primary15 SmallCertificates.rescue15 5850272 390025 280000000000000000 i.val j.val:=by
  exact GradeTable.checked (n:=30) (by decide +kernel)

theorem bill16:∀ i j:Fin 32,i.val+j.val≤31→Pass SmallCertificates.primary16 SmallCertificates.rescue16 6240290 390025 280000000000000000 i.val j.val:=by
  exact GradeTable.checked (n:=31) (by decide +kernel)

theorem bill17:∀ i j:Fin 32,i.val+j.val≤31→Pass SmallCertificates.primary17 SmallCertificates.rescue17 6630308 390025 280000000000000000 i.val j.val:=by
  exact GradeTable.checked (n:=31) (by decide +kernel)

theorem bill18:∀ i j:Fin 33,i.val+j.val≤32→Pass SmallCertificates.primary18 SmallCertificates.rescue18 7020326 390025 280000000000000000 i.val j.val:=by
  exact GradeTable.checked (n:=32) (by decide +kernel)

end Research6969.ExtendedJointBills
end Z6969Source0555

end Merged_Z6969Pack0534

end B2351
