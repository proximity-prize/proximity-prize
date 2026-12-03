import ProximityPrize.SubmissionLower.Z6969Pack0096
import ProximityPrize.SubmissionLower.R6966ProofNearTerminalFacts
import ProximityPrize.SubmissionLower.R6966ProofNativeSeedDegree
import ProximityPrize.SubmissionLower.Fast070
import ProximityPrize.SubmissionLower.Z6969Pack0526
import ProximityPrize.SubmissionLower.Z6969Pack0527
import ArkLib.ToMathlib.RingTheory.MvPolynomial.CappedBidegree
import Mathlib.LinearAlgebra.Lagrange
import ArkLib.ToMathlib.RingTheory.MvPolynomial.AffineHilbertBidegree
import ProximityPrize.SubmissionLower.Z6969MomFast
import ProximityPrize.SubmissionLower.Z6969PoleFast
import ProximityPrize.SubmissionLower.HighCore82258PrefixProcess
import ProximityPrize.SubmissionLower.R6960HelperPrefix
set_option Elab.async false

-- merge9 module Z6969Pack0520
section Merged_Z6969Pack0520

set_option Elab.async false

-- Source: Research6969.JointProjection
section Z6969Source0532
set_option autoImplicit true
namespace Research6969.JointProjection
noncomputable section
open Finset Polynomial
open K1_14 (Equation Seeds)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (Active mass)
open K1_14_3 (Surface Parent ProjectedProduct SeedField)
open Research6966
open scoped Classical

/-- An empty collection contributes the unit ordinate to both the degree
sum and the marked-word invoice. -/
def Product (S:Finset Surface) (f:Equation):Prop:=ProjectedProduct S f ∨ S=∅ ∧ f=1

theorem exists_product (S:Finset Surface) (geo:∀q∈S, Parent q):∃ f,Product S f:=by
  by_cases live:S.Nonempty
  · obtain ⟨f,p⟩:=K1_14_3_7.proof S live geo
    exact ⟨f,Or.inl p⟩
  · exact ⟨1,Or.inr ⟨not_nonempty_iff_eq_empty.mp live,rfl⟩⟩

theorem Product.primitive {S f} (a:Product S f):f.IsPrimitive:=by
  rcases a with a|⟨_,rfl⟩
  · exact a.primitive
  · simp

theorem Product.separable {S f} (a:Product S f):(f.map (algebraMap Seeds SeedField)).Separable:=by
  rcases a with a|⟨_,rfl⟩
  · exact a.separable
  · simp

theorem Product.vanishes {S f} (a:Product S f) {q} (m:q∈S):C f∈q.asIdeal:=by
  rcases a with a|⟨rfl,_⟩
  · exact a.vanishes q m
  · simp at m

theorem Product.divides {S f} (a:Product S f) {D:Equation} (vanish:∀q∈S,C D∈q.asIdeal) : f∣D:=by
  rcases a with a|⟨_,rfl⟩
  · exact NativeOrdinateMass.divides_of_member a vanish
  · exact one_dvd _

theorem exclusive {A B f g h} (a:Product A f) (b:Product B g) (c:Product (A∪B) h) :
    ∃e:Equation,h=f*e ∧ e∣g ∧ e≠0 ∧ f.natDegree+e.natDegree=h.natDegree ∧
      (e.map (algebraMap Seeds SeedField)).Separable := by
  obtain ⟨e,eq⟩:=a.divides (fun q hq=>c.vanishes (mem_union_left B hq))
  have dvd:h∣f*g:=c.divides (by
    intro q hq
    rw [map_mul]
    rcases mem_union.mp hq with left|right
    · exact q.asIdeal.mul_mem_right _ (a.vanishes left)
    · exact q.asIdeal.mul_mem_left _ (b.vanishes right))
  obtain ⟨x,hx⟩:=dvd
  rw [eq,mul_assoc] at hx
  have ne:e≠0:=right_ne_zero_of_mul (eq ▸ c.primitive.ne_zero)
  have sp:=c.separable
  rw [eq,Polynomial.map_mul] at sp
  refine ⟨e,eq,⟨_,mul_left_cancel₀ a.primitive.ne_zero hx⟩,ne,?_,sp.of_mul_right⟩
  rw [eq,natDegree_mul a.primitive.ne_zero ne]

theorem remainder {f g:Equation} {S} (b:Product S g) (dvd:f∣g):
    f.IsPrimitive ∧ K1_14_4.seedDegree f≤K1_14_4.seedDegree g := by
  obtain ⟨q,eq⟩:=dvd
  have ne:f*q≠0:=eq ▸ b.primitive.ne_zero
  refine ⟨Polynomial.isPrimitive_of_dvd b.primitive ⟨q,eq⟩,?_⟩
  rw [eq,K1_14_4.seedDegree_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne)]
  omega

theorem measures {S f} (project:Product S f) (sources:Finset (Ideal Ambient))
    (active:∀J∈sources,Active J) (origin:∀q∈S,∃J∈sources,q.asIdeal=J.comap toJet) :
    f.natDegree≤mass sources 0 ∧ K1_14_4.seedDegree f≤mass sources 1 := by
  rcases project with project|⟨rfl,rfl⟩
  · exact ⟨NativeOrdinateMass.projected_degree project sources active origin,
      (K1_14_4.seedDegree_le_iff ..).mpr (NativeSeedDegree.projected_seed project sources active origin)⟩
  · simp [K1_14_4.seedDegree]

theorem credit {S f} (project:Product S f) (sources:Finset (Ideal Ambient))
    (active:∀J∈sources,Active J) (origin:∀q∈S,∃J∈sources,q.asIdeal=J.comap toJet)
    (weights:Fin 4→ℕ) {e v:ℕ} (deg:e≤f.natDegree) (seed:v≤K1_14_4.seedDegree f) :
    weights 0*e+(weights 1+weights 2)*v≤∑k,weights k*mass sources k := by
  obtain ⟨d,s⟩:=measures project sources active origin
  have m1:=seed.trans s
  have m2:=m1.trans (MixedSectionCredit.mass_le sources active)
  have d0:=Nat.mul_le_mul_left (weights 0) (deg.trans d)
  have d1:=Nat.mul_le_mul_left (weights 1) m1
  have d2:=Nat.mul_le_mul_left (weights 2) m2
  rw [Nat.add_mul]
  simp only [Fin.sum_univ_succ]
  change _ ≤ weights 0*mass sources 0+(weights 1*mass sources 1+
    (weights 2*mass sources 2+(weights 3*mass sources 3+0)))
  omega

end
end Research6969.JointProjection
end Z6969Source0532

-- Source: Research6969.AdaptiveIncidence
section Z6969Source0533
set_option autoImplicit true
namespace Research6969.AdaptiveIncidence
noncomputable section
open Finset MvPolynomial
open scoped BigOperators Classical

variable {F σ ι : Type*} [Field F] [Finite σ]

/-- Node tests may be rebuilt on each subset of words. The test fee is
measured per surviving agreement node after shortening at that subset. -/
def Tests (W:Finset (σ→F)) (R:ℚ) : Prop :=
  ∀ T:Finset (σ→F), T⊆W → 1<T.card →
    ∃ (nodes:Finset ι) (required b:ℕ) (row:ι→MvPolynomial σ F),
      0<required ∧ (nodes.card:ℚ)*b≤R*required ∧
      (∀ i∈nodes, (row i).totalDegree≤b ∧ ∃ x∈T, aeval x (row i)≠0) ∧
      ∀ x∈T, required≤(nodes.filter (fun i=>aeval x (row i)=0)).card

/-- Each proper cut spends one factor of R. This holds at every dimension
and includes the components on which the seed coordinates are constant. -/
theorem prime_count (W : Finset (σ→F)) {R:ℚ} (one:1≤R) (tests:Tests (ι:=ι) W R)
    (P:Ideal (MvPolynomial σ F)) [P.IsPrime] (T:Finset (σ→F)) (sub:T⊆W)
    (on:∀ x∈T,x∈zeroLocus F P) :
    (T.card:ℚ)≤affineDegree P*R^(affineHilbertPolynomial P).natDegree := by
  classical
  have nonneg : 0≤R:=zero_le_one.trans one
  generalize dim : (affineHilbertPolynomial P).natDegree = d
  induction d using Nat.strong_induction_on generalizing P T with
  | ind d ih =>
    rcases T.eq_empty_or_nonempty with rfl|⟨x₀,hx₀⟩
    · simpa using mul_nonneg (affineDegree_nonneg P) (pow_nonneg nonneg d)
    by_cases small : T.card≤1
    · calc (T.card:ℚ)≤1 := by exact_mod_cast small
        _ ≤ affineDegree P * R^d := by
          simpa using mul_le_mul (K1_11.one_le_degree_of_point P x₀ (on x₀ hx₀))
            (one_le_pow₀ one (n:=d)) (by positivity) (affineDegree_nonneg P)
    cases d with
    | zero =>
      have bound:=finite_zeroLocus_and_ncard_le_affineDegree (K:=F) P dim
      have size:=Set.ncard_le_ncard (show (T:Set (σ→F))⊆_ from fun _ hx=>on _ hx) bound.1
      rw [Set.ncard_coe_finset] at size
      simpa using (show (T.card:ℚ)≤_ by exact_mod_cast size).trans bound.2
    | succ d =>
      obtain ⟨nodes,h,b,rows,hpos,ratio,source,enough⟩:=tests T sub (by omega)
      let hit (i:ι):=T.filter (fun x=>aeval x (rows i)=0)
      have per (i:ι) (hi:i∈nodes) : ((hit i).card:ℚ)≤b*affineDegree P*R^d := by
        obtain ⟨bound,x,hx,miss⟩:=source i hi
        have proper : rows i ∉ P := fun hmem=>miss (on x hx _ hmem)
        have size : ((T:Set (σ→F))∩{x|aeval x (rows i)=0}).ncard=(hit i).card := by
          rw [← Set.ncard_coe_finset,Finset.coe_filter]
          rfl
        rw [← size]
        apply ncard_inter_cut_le_of_retained_le (1:MvPolynomial σ F) proper bound T
          (fun x hx=>⟨on x hx,by simp⟩) (pow_nonneg nonneg d)
        intro Q hQ
        have minimal := (Ideal.mem_retainedMinimalPrimes.mp hQ).1
        have : Q.IsPrime := minimal.isPrime
        have reduced := principalCut_natDegree_affineHilbertPolynomial_add_one proper minimal
        rw [K1_11.ncard_inter_filter]
        exact ih d (by omega) Q (T.filter (·∈zeroLocus F Q))
          (fun _ hx=>sub (mem_filter.mp hx).1) (fun _ hx=>(mem_filter.mp hx).2) (by omega)
      have tally : T.card*h ≤ ∑ i∈nodes,(hit i).card := by
        calc T.card*h = ∑ _x∈T,h := by simp
          _ ≤ ∑ x∈T,(nodes.filter (fun i=>aeval x (rows i)=0)).card := sum_le_sum enough
          _ = _ := by simp only [hit,card_filter];rw [sum_comm]
      have start : (T.card:ℚ)*h≤∑ i∈nodes,((hit i).card:ℚ) := by exact_mod_cast tally
      have step := start.trans (sum_le_sum per)
      simp only [sum_const,nsmul_eq_mul] at step
      have hcalc : (T.card:ℚ)*h ≤ (affineDegree P*R^(d+1))*h := calc
        _ ≤ (nodes.card:ℚ)*(b*affineDegree P*R^d) := step
        _ = ((nodes.card:ℚ)*b)*(affineDegree P*R^d) := by ring
        _ ≤ R*h*(affineDegree P*R^d) := mul_le_mul_of_nonneg_right ratio
          (mul_nonneg (affineDegree_nonneg _) (pow_nonneg nonneg _))
        _ = _ := by ring
      exact le_of_mul_le_mul_right hcalc (by exact_mod_cast hpos : (0:ℚ)<h)

end
end Research6969.AdaptiveIncidence
end Z6969Source0533

end Merged_Z6969Pack0520

-- merge9 module Z6969Pack0534
section Merged_Z6969Pack0534
set_option Elab.async false

-- merged module Z6969Pack0528
section Merged_Z6969Pack0528

set_option Elab.async false

-- Source: Research6969.OdeEmbedding
section Z6969Source0541
set_option autoImplicit true
namespace Research6969.OdeEmbedding
noncomputable section
open K1 (K I p node)
open K1_14 (FX atX)
open Research6966 Research6966.NonlinearMarkRows Research6966.NonlinearMarkDegrees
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
noncomputable section
open K1 (K I node p)
open K1_14 (FX atX)
open Research6966 Research6966.NonlinearMarkRows Research6966.NonlinearMarkDegrees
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
noncomputable section
open K1 (K I p node)
open K1_14 (FX atX)
open Research6966 Research6966.NonlinearMarkRows Research6966.NonlinearMarkDegrees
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
noncomputable section
open K1 (K I node p)
open K1_14 (FX L Jet Equation atX liftPoly seedEmbedding graphEval jetAt)
open K1_14_3 (Surface ProjectedProduct SeedField)
open Research6966
open Research6966.PadeNativeQuotient (Native)
open Research6966.NativeGraphExceptional (den rhs)
open Research6966.NonlinearMarkRows (evaluate)
open Research6966.NonlinearMarkDegrees (cap)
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
noncomputable section
open K1 (K I p)
open K1_14 (FX Seeds Jet Equation graphEval jetAt atX)
open K1_14_3 (Surface ProjectedProduct SeedField)
open Research6966
open Research6966.PadeNativeQuotient (Native)
open Research6966.NativeGraphExceptional (den rhs)
open Research6966.NonlinearMarkRows (evaluate)
open NativeSurfaceCount (label regular_equation round_price)
open Finset Polynomial
open scoped Classical Differential
set_option maxRecDepth 7000
set_option maxHeartbeats 1100000

abbrev seedWeight (d U:ℕ):ℕ:=⌈MarkedAdaptive.price (Fintype.card I) d 179730*U⌉₊+4
abbrev ordWeight (d r:ℕ):ℕ:=⌈MarkedAdaptive.price (Fintype.card I) d 179730*r+
  ((Fintype.card I-d:ℕ):ℚ)/(179730-d:ℕ)⌉₊+4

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
    seedWeight d U = (2 * 262144 * d * U + 179730 - 1) / 179730 + 4 := by
  unfold seedWeight
  rw [show Fintype.card K1.I = 262144 from Fintype.card_fin (2^18)]
  unfold Research6969.MarkedAdaptive.price
  have : (2 * ((262144 : ℕ) : ℚ) * d / (179730 : ℕ) * U) = ((2 * 262144 * d * U : ℕ) : ℚ) / ((179730 : ℕ) : ℚ) := by
    push_cast; ring
  rw [this, natCeil_div _ _ (by norm_num)]


/-- At a regular rescue mark the exclusive polynomial and the graph law
hold on the same word. Either counting theorem applies to this same set. -/
theorem invoice_optional {u del} {M:P1.ModelAt 33755 u del} {Γ S:Finset K}
    (F:P1.FamilyAt 179730 M Γ) (sub:S⊆Γ) (hi:M.overhead.toNat≤2557)
    {A B:Finset Surface} {f g h:Equation} (main:JointProjection.Product A f)
    (rescue:JointProjection.Product B g) (union:JointProjection.Product (A∪B) h)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree)
    {degree U:ℕ} (pos:0<U) (dp:0<degree) (phys:131071+M.overhead≤(degree:ℤ))
    (gap:degree<179730) (tame:degree<p)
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
  have fit:179730≤Fintype.card I:=by rw [show Fintype.card I=262144 from Fintype.card_fin (2^18)]; decide
  have charged:=regular_equation F (esub.trans sub) enz N gp nonlinear pos width
    ((K1_14_4.seedDegree_le_iff ..).mp le_rfl) phys dp gap fit tame
    (fun z hz=>law z (esub hz) (outside z hz)) (fun z hz=>cell z hz)
    (fun z hz=>regular z (esub hz) (outside z hz))
  have q:=round_price (bad:=0) (g:=e.natDegree) (v:=K1_14_4.seedDegree e) (r:=G.graphDegree-1) (u:=U)
    (n:=Fintype.card I) (a:=179730) (d:=degree) (by simpa using charged)
  simp only [Nat.zero_add] at q
  have priceBoth:=le_min priceE q
  refine ⟨_,_,sum,natDegree_le_of_dvd dvd rescue.primitive.ne_zero,seed,?_⟩
  have part:E.card+P.card=S.card:=card_sdiff_add_card_eq_card psub
  rw [←part,Nat.add_comm E.card]
  exact Nat.add_le_add priceP priceBoth

theorem invoice {u del} {M:P1.ModelAt 33755 u del} {Γ S:Finset K}
    (F:P1.FamilyAt 179730 M Γ) (sub:S⊆Γ) (hi:M.overhead.toNat≤2557)
    {A B:Finset Surface} {f g h:Equation} (main:ProjectedProduct A f)
    (rescue:ProjectedProduct B g) (union:ProjectedProduct (A∪B) h)
    {G:Pade.Row SeedField} (N:Native G) (gp:G.primitive) (nonlinear:2≤G.graphDegree)
    {degree U:ℕ} (pos:0<U) (dp:0<degree) (phys:131071+M.overhead≤(degree:ℤ))
    (gap:degree<179730) (tame:degree<p)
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
noncomputable section
open K1 (p I)
open JointMarked (price)
open JointRouted (seedWeight ordWeight)

structure Book where
  fee : ℕ
  seedMass : ℕ
  ordinateCredit : ℕ
  seedCredit : ℕ

def coefficient (e:ℕ):ℕ:=(Near6969FactorPrice.rate (max 3 e)+2*e-1)*p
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
open JointLedger
open JointRouted (seedWeight ordWeight)
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

abbrev primary1 : Book := ⟨205786607349302799,5503,126979896095280,1816676828996⟩
abbrev rescue1 : Book := ⟨34856458124440570,24839,206646633540,208389551481⟩
theorem seed_price1 : seedWeight 133482 1=389383 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill1 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary1 rescue1 389383 389386 274779381266040419 i.val j.val := by decide +kernel

abbrev primary2 : Book := ⟨203627057392393535,5458,126881882836380,1816710589896⟩
abbrev rescue2 : Book := ⟨33043478944012779,21876,413291143800,215369846589⟩
theorem seed_price2 : seedWeight 133482 2=778762 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill2 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary2 rescue2 778762 389386 274779381266040419 i.val j.val := by decide +kernel

abbrev primary3 : Book := ⟨202030739200029160,5429,126684668343420,1816777241024⟩
abbrev rescue3 : Book := ⟨31080831599657387,20959,619935654060,216390639020⟩
theorem seed_price3 : seedWeight 133482 3=1168140 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill3 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary3 rescue3 1168140 389386 274779381266040419 i.val j.val := by decide +kernel

abbrev primary4 : Book := ⟨200511084029632841,5388,126469137375540,1816850271928⟩
abbrev rescue4 : Book := ⟨29203605066442791,20046,826579633500,217412440380⟩
theorem seed_price4 : seedWeight 133482 4=1557519 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill4 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary4 rescue4 1557519 389386 274779381266040419 i.val j.val := by decide +kernel

abbrev primary5 : Book := ⟨199176348375005480,5350,126245256078240,1816926490928⟩
abbrev rescue5 : Book := ⟨27507301354127021,17929,1033224143760,218435218305⟩
theorem seed_price5 : seedWeight 133482 5=1946897 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill5 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary5 rescue5 1946897 389386 274779381266040419 i.val j.val := by decide +kernel

abbrev primary6 : Book := ⟨197589459237142777,5312,126021374780940,1817002709928⟩
abbrev rescue6 : Book := ⟨25709075698271047,17082,1239868654020,219459008444⟩
theorem seed_price6 : seedWeight 133482 6=2336276 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill6 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary6 rescue6 2336276 389386 274779381266040419 i.val j.val := by decide +kernel

abbrev primary7 : Book := ⟨196411447952779468,5274,125801717218380,1817077186896⟩
abbrev rescue7 : Book := ⟨26081428904694984,16728,1446513164280,220786655515⟩
theorem seed_price7 : seedWeight 133482 7=2725655 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill7 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary7 rescue7 2725655 389386 274779381266040419 i.val j.val := by decide +kernel

abbrev primary8 : Book := ⟨195199211400478228,5237,125582060186640,1817151668048⟩
abbrev rescue8 : Book := ⟨22562095260867864,16463,1653157143720,221547035032⟩
theorem seed_price8 : seedWeight 133482 8=3115033 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill8 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary8 rescue8 3115033 389386 274779381266040419 i.val j.val := by decide +kernel

abbrev primary9 : Book := ⟨193333885834127928,5200,125364515287680,1817225811096⟩
abbrev rescue9 : Book := ⟨22436662858301116,16521,1859801653980,223132847495⟩
theorem seed_price9 : seedWeight 133482 9=3504412 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill9 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary9 rescue9 3504412 389386 274779381266040419 i.val j.val := by decide +kernel

abbrev primary10 : Book := ⟨191993281415171292,5164,125149081990680,1817299081036⟩
abbrev rescue10 : Book := ⟨19762041271603195,14832,2066446164240,225057901428⟩
theorem seed_price10 : seedWeight 133482 10=3893790 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill10 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary10 rescue10 3893790 389386 274779381266040419 i.val j.val := by decide +kernel

abbrev primary11 : Book := ⟨191210590053437783,5128,124935761357280,1817371486236⟩
abbrev rescue11 : Book := ⟨19513314941434316,13578,2273090674500,228059351000⟩
theorem seed_price11 : seedWeight 133482 11=4283169 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill11 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary11 rescue11 4283169 389386 274779381266040419 i.val j.val := by decide +kernel

abbrev primary12 : Book := ⟨189920062983760142,5092,124722440193060,1817443887252⟩
abbrev rescue12 : Book := ⟨17511042678032626,12216,2479734653940,230005811000⟩
theorem seed_price12 : seedWeight 133482 12=4672547 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill12 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary12 rescue12 4672547 389386 274779381266040419 i.val j.val := by decide +kernel

abbrev primary13 : Book := ⟨188702832136578163,5056,124511231692440,1817515423528⟩
abbrev rescue13 : Book := ⟨15289619798520233,12070,2686379164200,230580796490⟩
theorem seed_price13 : seedWeight 133482 13=5061926 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill13 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary13 rescue13 5061926 389386 274779381266040419 i.val j.val := by decide +kernel

abbrev primary14 : Book := ⟨186699331201095497,5028,124287098786460,1817591782592⟩
abbrev rescue14 : Book := ⟨14871135711312628,10854,2893023674460,233898741000⟩
theorem seed_price14 : seedWeight 133482 14=5451305 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill14 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary14 rescue14 5451305 389386 274779381266040419 i.val j.val := by decide +kernel

abbrev primary15 : Book := ⟨186340940017700043,4992,124198287823080,1817621639236⟩
abbrev rescue15 : Book := ⟨13114889771632282,9781,3099668184720,235845206000⟩
theorem seed_price15 : seedWeight 133482 15=5840683 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill15 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary15 rescue15 5840683 389386 274779381266040419 i.val j.val := by decide +kernel

abbrev primary16 : Book := ⟨185248783257479838,4956,124136252482140,1817642785728⟩
abbrev rescue16 : Book := ⟨11570820812603638,8833,3306312164160,237791666000⟩
theorem seed_price16 : seedWeight 133482 16=6230062 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill16 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary16 rescue16 6230062 389386 274779381266040419 i.val j.val := by decide +kernel

abbrev primary17 : Book := ⟨182998256555064463,4921,124074217672020,1817663936404⟩
abbrev rescue17 : Book := ⟨10978694466497497,7996,3512956674420,239738131000⟩
theorem seed_price17 : seedWeight 133482 17=6619440 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill17 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary17 rescue17 6619440 389386 274779381266040419 i.val j.val := by decide +kernel

abbrev primary18 : Book := ⟨182731348849387046,4886,124013461076460,1817684545752⟩
abbrev rescue18 : Book := ⟨9264026684615287,7257,3719601184680,241684596000⟩
theorem seed_price18 : seedWeight 133482 18=7008819 := by
  rw [Research6969.JointRouted.seedWeight_eq]
theorem bill18 : ∀ i j:Fin 22,i.val+j.val≤21 → Pass primary18 rescue18 7008819 389386 274779381266040419 i.val j.val := by decide +kernel

theorem ordinate_price : ordWeight 133482 1=389386 := by
  unfold ordWeight MarkedAdaptive.price
  rw [show Fintype.card K1.I=262144 from Fintype.card_fin (2^18)]
  decide +kernel
end Research6969.SmallCertificates
end Z6969Source0554

-- Source: Research6969.ExtendedJointBills
section Z6969Source0555
set_option autoImplicit true
namespace Research6969.ExtendedJointBills
open JointLedger
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem bill1:∀ i j:Fin 22,i.val+j.val≤21→Pass SmallCertificates.primary1 SmallCertificates.rescue1 389383 389386 274779381266040419 i.val j.val:=by
  exact GradeTable.checked (n:=21) (by decide +kernel)

theorem bill2:∀ i j:Fin 23,i.val+j.val≤22→Pass SmallCertificates.primary2 SmallCertificates.rescue2 778762 389386 274779381266040419 i.val j.val:=by
  exact GradeTable.checked (n:=22) (by decide +kernel)

theorem bill3:∀ i j:Fin 24,i.val+j.val≤23→Pass SmallCertificates.primary3 SmallCertificates.rescue3 1168140 389386 274779381266040419 i.val j.val:=by
  exact GradeTable.checked (n:=23) (by decide +kernel)

theorem bill4:∀ i j:Fin 24,i.val+j.val≤23→Pass SmallCertificates.primary4 SmallCertificates.rescue4 1557519 389386 274779381266040419 i.val j.val:=by
  exact GradeTable.checked (n:=23) (by decide +kernel)

theorem bill5:∀ i j:Fin 25,i.val+j.val≤24→Pass SmallCertificates.primary5 SmallCertificates.rescue5 1946897 389386 274779381266040419 i.val j.val:=by
  exact GradeTable.checked (n:=24) (by decide +kernel)

theorem bill6:∀ i j:Fin 26,i.val+j.val≤25→Pass SmallCertificates.primary6 SmallCertificates.rescue6 2336276 389386 274779381266040419 i.val j.val:=by
  exact GradeTable.checked (n:=25) (by decide +kernel)

theorem bill7:∀ i j:Fin 26,i.val+j.val≤25→Pass SmallCertificates.primary7 SmallCertificates.rescue7 2725655 389386 274779381266040419 i.val j.val:=by
  exact GradeTable.checked (n:=25) (by decide +kernel)

theorem bill8:∀ i j:Fin 27,i.val+j.val≤26→Pass SmallCertificates.primary8 SmallCertificates.rescue8 3115033 389386 274779381266040419 i.val j.val:=by
  exact GradeTable.checked (n:=26) (by decide +kernel)

theorem bill9:∀ i j:Fin 28,i.val+j.val≤27→Pass SmallCertificates.primary9 SmallCertificates.rescue9 3504412 389386 274779381266040419 i.val j.val:=by
  exact GradeTable.checked (n:=27) (by decide +kernel)

theorem bill10:∀ i j:Fin 28,i.val+j.val≤27→Pass SmallCertificates.primary10 SmallCertificates.rescue10 3893790 389386 274779381266040419 i.val j.val:=by
  exact GradeTable.checked (n:=27) (by decide +kernel)

theorem bill11:∀ i j:Fin 29,i.val+j.val≤28→Pass SmallCertificates.primary11 SmallCertificates.rescue11 4283169 389386 274779381266040419 i.val j.val:=by
  exact GradeTable.checked (n:=28) (by decide +kernel)

theorem bill12:∀ i j:Fin 29,i.val+j.val≤28→Pass SmallCertificates.primary12 SmallCertificates.rescue12 4672547 389386 274779381266040419 i.val j.val:=by
  exact GradeTable.checked (n:=28) (by decide +kernel)

theorem bill13:∀ i j:Fin 30,i.val+j.val≤29→Pass SmallCertificates.primary13 SmallCertificates.rescue13 5061926 389386 274779381266040419 i.val j.val:=by
  exact GradeTable.checked (n:=29) (by decide +kernel)

theorem bill14:∀ i j:Fin 31,i.val+j.val≤30→Pass SmallCertificates.primary14 SmallCertificates.rescue14 5451305 389386 274779381266040419 i.val j.val:=by
  exact GradeTable.checked (n:=30) (by decide +kernel)

theorem bill15:∀ i j:Fin 31,i.val+j.val≤30→Pass SmallCertificates.primary15 SmallCertificates.rescue15 5840683 389386 274779381266040419 i.val j.val:=by
  exact GradeTable.checked (n:=30) (by decide +kernel)

theorem bill16:∀ i j:Fin 32,i.val+j.val≤31→Pass SmallCertificates.primary16 SmallCertificates.rescue16 6230062 389386 274779381266040419 i.val j.val:=by
  exact GradeTable.checked (n:=31) (by decide +kernel)

theorem bill17:∀ i j:Fin 32,i.val+j.val≤31→Pass SmallCertificates.primary17 SmallCertificates.rescue17 6619440 389386 274779381266040419 i.val j.val:=by
  exact GradeTable.checked (n:=31) (by decide +kernel)

theorem bill18:∀ i j:Fin 33,i.val+j.val≤32→Pass SmallCertificates.primary18 SmallCertificates.rescue18 7008819 389386 274779381266040419 i.val j.val:=by
  exact GradeTable.checked (n:=32) (by decide +kernel)

end Research6969.ExtendedJointBills
end Z6969Source0555

end Merged_Z6969Pack0534

end Merged_Z6969Pack0534

-- merge9 module Z6969Pack0559
section Merged_Z6969Pack0559

set_option Elab.async false

-- Source: Research6969.TransitionBankChecks08
section Z6969Source0596
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 0
namespace Research6969.TransitionBanks
open P1_7_1_3 (momentEstimate)
open P1_7_1_3_2 (moment_from_blocks)

private theorem pole144 : momentEstimate 665 149 = 5571898574 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank144 (u : ℕ) : P3_7_1.BankOK (bank144 u) :=
  P3_7_1.checked (bank144 u) (m:=480) (B:=665) (J:=149) (N:=3425114521600) (M:=5571898574) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole144
theorem free144_0 : TransitionSources.Free 2314 30 (bank144 4704) := by
  have left : TransitionArithmetic.value (TransitionSources.request 30 (bank144 4704)) 2314 = 553866487513365 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 30 (bank144 4704)) 2315 = 804133959218775 := by decide +kernel
  refine ⟨rank144 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free144_1 : TransitionSources.Free 2412 30 (bank144 3940) := by
  have left : TransitionArithmetic.value (TransitionSources.request 30 (bank144 3940)) 2412 = 399846584515959 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 30 (bank144 3940)) 2413 = 568313245732141 := by decide +kernel
  refine ⟨rank144 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole145 : momentEstimate 670 149 = 5707728199 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank145 (u : ℕ) : P3_7_1.BankOK (bank145 u) :=
  P3_7_1.checked (bank145 u) (m:=483) (B:=670) (J:=149) (N:=3473185177600) (M:=5707728199) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole145
theorem free145_0 : TransitionSources.Free 2314 41 (bank145 7920) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank145 7920)) 2314 = 1572029925122138 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank145 7920)) 2315 = 2292010749683080 := by decide +kernel
  refine ⟨rank145 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free145_1 : TransitionSources.Free 2412 41 (bank145 5985) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank145 5985)) 2412 = 937213286951514 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank145 5985)) 2413 = 1331721525937586 := by decide +kernel
  refine ⟨rank145 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole146 : momentEstimate 701 157 = 6873381450 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank146 (u : ℕ) : P3_7_1.BankOK (bank146 u) :=
  P3_7_1.checked (bank146 u) (m:=506) (B:=701) (J:=157) (N:=4009024552960) (M:=6873381450) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole146
private theorem pole147 : momentEstimate 740 166 = 8540674317 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank147 (u : ℕ) : P3_7_1.BankOK (bank147 u) :=
  P3_7_1.checked (bank147 u) (m:=534) (B:=740) (J:=166) (N:=4716471779328) (M:=8540674317) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole147
theorem free147_0 : TransitionSources.Free 2314 40 (bank147 6388) := by
  have left : TransitionArithmetic.value (TransitionSources.request 40 (bank147 6388)) 2314 = 1283120435207421 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 40 (bank147 6388)) 2315 = 1913609837992320 := by decide +kernel
  refine ⟨rank147 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free147_1 : TransitionSources.Free 2412 40 (bank147 5174) := by
  have left : TransitionArithmetic.value (TransitionSources.request 40 (bank147 5174)) 2412 = 874243960569900 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 40 (bank147 5174)) 2413 = 1271115002988450 := by decide +kernel
  refine ⟨rank147 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free147_2 : TransitionSources.Free 2412 40 (bank147 6388) := by
  have left : TransitionArithmetic.value (TransitionSources.request 40 (bank147 6388)) 2412 = 63071081908127523 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 40 (bank147 6388)) 2413 = 63701571310912422 := by decide +kernel
  refine ⟨rank147 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole148 : momentEstimate 741 166 = 8577852024 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank148 (u : ℕ) : P3_7_1.BankOK (bank148 u) :=
  P3_7_1.checked (bank148 u) (m:=534) (B:=741) (J:=166) (N:=4716471779328) (M:=8577852024) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole148
theorem free148_0 : TransitionSources.Free 2314 41 (bank148 6656) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank148 6656)) 2314 = 1409218078422861 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank148 6656)) 2315 = 2095549548657033 := by decide +kernel
  refine ⟨rank148 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free148_1 : TransitionSources.Free 2412 41 (bank148 5351) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank148 5351)) 2412 = 979148024281572 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank148 5351)) 2413 = 1404785478998484 := by decide +kernel
  refine ⟨rank148 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole149 : momentEstimate 751 169 = 9080555850 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank149 (u : ℕ) : P3_7_1.BankOK (bank149 u) :=
  P3_7_1.checked (bank149 u) (m:=542) (B:=751) (J:=169) (N:=4942312243200) (M:=9080555850) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole149
theorem free149_0 : TransitionSources.Free 2314 40 (bank149 6281) := by
  have left : TransitionArithmetic.value (TransitionSources.request 40 (bank149 6281)) 2314 = 1278000122794425 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 40 (bank149 6281)) 2315 = 1916235729111465 := by decide +kernel
  refine ⟨rank149 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free149_1 : TransitionSources.Free 2412 40 (bank149 5119) := by
  have left : TransitionArithmetic.value (TransitionSources.request 40 (bank149 5119)) 2412 = 919520643110400 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 40 (bank149 5119)) 2413 = 1326299204851200 := by decide +kernel
  refine ⟨rank149 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole150 : momentEstimate 755 169 = 9237048500 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank150 (u : ℕ) : P3_7_1.BankOK (bank150 u) :=
  P3_7_1.checked (bank150 u) (m:=544) (B:=755) (J:=169) (N:=4983222435840) (M:=9237048500) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole150
theorem free150_0 : TransitionSources.Free 2314 41 (bank150 6517) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank150 6517)) 2314 = 1390581399572395 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank150 6517)) 2315 = 2084953562910545 := by decide +kernel
  refine ⟨rank150 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free150_1 : TransitionSources.Free 2412 41 (bank150 5281) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank150 5281)) 2412 = 977562030528585 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank150 5281)) 2413 = 1415072550488035 := by decide +kernel
  refine ⟨rank150 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole151 : momentEstimate 765 172 = 9768274947 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank151 (u : ℕ) : P3_7_1.BankOK (bank151 u) :=
  P3_7_1.checked (bank151 u) (m:=552) (B:=765) (J:=172) (N:=5217441021952) (M:=9768274947) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole151
theorem free151_0 : TransitionSources.Free 2314 40 (bank151 6174) := by
  have left : TransitionArithmetic.value (TransitionSources.request 40 (bank151 6174)) 2314 = 1303947501873900 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 40 (bank151 6174)) 2315 = 1954223533286050 := by decide +kernel
  refine ⟨rank151 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free151_1 : TransitionSources.Free 2412 40 (bank151 5065) := by
  have left : TransitionArithmetic.value (TransitionSources.request 40 (bank151 5065)) 2412 = 905420281769577 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 40 (bank151 5065)) 2413 = 1325341226372652 := by decide +kernel
  refine ⟨rank151 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole152 : momentEstimate 769 173 = 9978111377 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank152 (u : ℕ) : P3_7_1.BankOK (bank152 u) :=
  P3_7_1.checked (bank152 u) (m:=555) (B:=769) (J:=173) (N:=5304235851776) (M:=9978111377) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole152
theorem free152_0 : TransitionSources.Free 2314 41 (bank152 6378) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank152 6378)) 2314 = 1377638514686986 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank152 6378)) 2315 = 2082616511333300 := by decide +kernel
  refine ⟨rank152 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free152_1 : TransitionSources.Free 2412 41 (bank152 5208) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank152 5208)) 2412 = 1008236014396143 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank152 5208)) 2413 = 1459277173015117 := by decide +kernel
  refine ⟨rank152 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole153 : momentEstimate 769 174 = 10022613078 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank153 (u : ℕ) : P3_7_1.BankOK (bank153 u) :=
  P3_7_1.checked (bank153 u) (m:=555) (B:=769) (J:=174) (N:=5327303475200) (M:=10022613078) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole153
theorem free153_0 : TransitionSources.Free 2314 41 (bank153 6368) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank153 6368)) 2314 = 1384909390465029 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank153 6368)) 2315 = 2091621964900215 := by decide +kernel
  refine ⟨rank153 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free153_1 : TransitionSources.Free 2412 41 (bank153 5200) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank153 5200)) 2412 = 1001866181124753 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank153 5200)) 2413 = 1454041205349747 := by decide +kernel
  refine ⟨rank153 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole154 : momentEstimate 772 170 = 9968090926 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank154 (u : ℕ) : P3_7_1.BankOK (bank154 u) :=
  P3_7_1.checked (bank154 u) (m:=556) (B:=772) (J:=170) (N:=5255817068544) (M:=9968090926) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole154
private theorem pole155 : momentEstimate 781 169 = 10299257375 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank155 (u : ℕ) : P3_7_1.BankOK (bank155 u) :=
  P3_7_1.checked (bank155 u) (m:=560) (B:=781) (J:=169) (N:=5316921262080) (M:=10299257375) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole155
private theorem pole156 : momentEstimate 781 172 = 10440670587 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank156 (u : ℕ) : P3_7_1.BankOK (bank156 u) :=
  P3_7_1.checked (bank156 u) (m:=560) (B:=781) (J:=172) (N:=5388141854720) (M:=10440670587) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole156
private theorem pole157 : momentEstimate 781 176 = 10627925923 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank157 (u : ℕ) : P3_7_1.BankOK (bank157 u) :=
  P3_7_1.checked (bank157 u) (m:=560) (B:=781) (J:=176) (N:=5482316038144) (M:=10627925923) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole157
private theorem pole158 : momentEstimate 780 179 = 10723114255 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank158 (u : ℕ) : P3_7_1.BankOK (bank158 u) :=
  P3_7_1.checked (bank158 u) (m:=563) (B:=780) (J:=179) (N:=5619261112320) (M:=10723114255) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole158
theorem free158_0 : TransitionSources.Free 2314 65 (bank158 51722) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank158 51722)) 2314 = 98083957134090060 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank158 51722)) 2315 = 147390091153035570 := by decide +kernel
  refine ⟨rank158 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free158_1 : TransitionSources.Free 2412 65 (bank158 18445) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank158 18445)) 2412 = 13177722499784280 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank158 18445)) 2413 = 19194447571701260 := by decide +kernel
  refine ⟨rank158 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole159 : momentEstimate 781 175 = 10581248240 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank159 (u : ℕ) : P3_7_1.BankOK (bank159 u) :=
  P3_7_1.checked (bank159 u) (m:=563) (B:=781) (J:=175) (N:=5524531707904) (M:=10581248240) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole159
theorem free159_0 : TransitionSources.Free 2314 40 (bank159 6076) := by
  have left : TransitionArithmetic.value (TransitionSources.request 40 (bank159 6076)) 2314 = 1295631553461352 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 40 (bank159 6076)) 2315 = 1962509254421000 := by decide +kernel
  refine ⟨rank159 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free159_1 : TransitionSources.Free 2412 40 (bank159 5020) := by
  have left : TransitionArithmetic.value (TransitionSources.request 40 (bank159 5020)) 2412 = 971904420637992 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 40 (bank159 5020)) 2413 = 1408707080918728 := by decide +kernel
  refine ⟨rank159 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole160 : momentEstimate 786 178 = 10943454095 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank160 (u : ℕ) : P3_7_1.BankOK (bank160 u) :=
  P3_7_1.checked (bank160 u) (m:=568) (B:=786) (J:=178) (N:=5707573493760) (M:=10943454095) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole160
theorem free160_0 : TransitionSources.Free 2314 65 (bank160 43523) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank160 43523)) 2314 = 67279153645861560 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank160 43523)) 2315 = 102490965176535000 := by decide +kernel
  refine ⟨rank160 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free160_1 : TransitionSources.Free 2412 65 (bank160 17407) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank160 17407)) 2412 = 11386934697105408 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank160 17407)) 2413 = 16791370065369088 := by decide +kernel
  refine ⟨rank160 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole161 : momentEstimate 787 177 = 10940615189 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank161 (u : ℕ) : P3_7_1.BankOK (bank161 u) :=
  P3_7_1.checked (bank161 u) (m:=568) (B:=787) (J:=177) (N:=5683410108416) (M:=10940615189) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole161
theorem free161_0 : TransitionSources.Free 2314 41 (bank161 6246) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank161 6246)) 2314 = 1400592373959048 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank161 6246)) 2315 = 2123755111435850 := by decide +kernel
  refine ⟨rank161 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free161_1 : TransitionSources.Free 2412 41 (bank161 5142) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank161 5142)) 2412 = 1023759980445604 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank161 5142)) 2413 = 1494038938179126 := by decide +kernel
  refine ⟨rank161 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
end Research6969.TransitionBanks
end Z6969Source0596

-- Source: Research6969.PrefixHelper
section Z6969Source0597
set_option autoImplicit true
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
namespace Lower6960.Prefix6969Helper
open Research6969.TransitionArithmetic (value value_eq)
open Research6966.FarSourceArithmetic (Request)
open Research6969.TransitionBanks (bank154 rank154)
open HelperSource
open Finset Polynomial
open K1_14 (FX L Jet)
open K1_14_1 (PoleData CRTLift evaluated evaluated_mono evaluated_shape)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (seedDegree jetDegree jetDegree_le)
open P1_7 (Bank debit)
abbrev bankAt (u : ℕ) : Bank := bank154 u
abbrev helperBank := bankAt 10007

theorem checked (u : ℕ) : P3_7_1.BankOK (bankAt u) := rank154 u

theorem helper_bank_checked : P3_7_1.BankOK helperBank := checked 10007

inductive HelperTest where
  | twoSlopes | seedBoundary | mixedBoundary | jetBoundary
def HelperTest.slope : HelperTest → ℕ
  | .twoSlopes => 2
  | _ => 1
def HelperTest.excess : HelperTest → ℕ
  | .mixedBoundary => 1
  | .jetBoundary => 7
  | _ => 0
def HelperTest.seed : HelperTest → ℕ
  | .seedBoundary => 62
  | .mixedBoundary => 57
  | _ => 1
abbrev HelperTest.cap (_ : HelperTest) : ℕ := 10007

private def helperRequest (test : HelperTest) : Request :=
  ⟨bankAt test.cap, 10, test.slope, test.excess, test.seed⟩

private abbrev compressedSurplus (h : ℕ) (test : HelperTest) : ℤ :=
  value (helperRequest test) h

private theorem compressedSurplus_eq (h : ℕ) (test : HelperTest) (hi : h ≤ 2315) :
    compressedSurplus h test = surplus (bankAt test.cap) 179730 h 10 test.slope test.excess test.seed :=
  value_eq (helperRequest test) h (by cases test <;> decide)
    (by change 170 < 131071 - h; omega)

private theorem twoSlopes_first : compressedSurplus 2314 .twoSlopes = 3434011552521952 := by decide +kernel
private theorem twoSlopes_next : compressedSurplus 2315 .twoSlopes = 5156731638383558 := by decide +kernel
private theorem seedBoundary_first : compressedSurplus 2314 .seedBoundary = 20467603127518077 := by decide +kernel
private theorem seedBoundary_next : compressedSurplus 2315 .seedBoundary = 22197436231097673 := by decide +kernel
private theorem mixedBoundary_first : compressedSurplus 2314 .mixedBoundary = 18367732056534912 := by decide +kernel
private theorem mixedBoundary_next : compressedSurplus 2315 .mixedBoundary = 20096905781335158 := by decide +kernel
private theorem jetBoundary_first : compressedSurplus 2314 .jetBoundary = 92550435822446432 := by decide +kernel
private theorem jetBoundary_next : compressedSurplus 2315 .jetBoundary = 94311667759764358 := by decide +kernel

theorem helper_surplus (test : HelperTest) {h : ℕ} (lo : 2314≤h) (hi : h≤33755) :
    debit h (bankAt test.cap) < gain (bankAt test.cap).shape 179730 h 10 test.slope test.excess test.seed := by
  apply surplus_positive _ _ 2314 _ _ _ _ _ lo (by omega)
  · rw [← compressedSurplus_eq _ _ (by decide)]
    cases test
    · rw [twoSlopes_first]; decide
    · rw [seedBoundary_first]; decide
    · rw [mixedBoundary_first]; decide
    · rw [jetBoundary_first]; decide
  · change surplus (bankAt test.cap) 179730 2314 10 test.slope test.excess test.seed ≤
      surplus (bankAt test.cap) 179730 2315 10 test.slope test.excess test.seed
    rw [← compressedSurplus_eq 2314 test (by decide), ← compressedSurplus_eq 2315 test (by decide)]
    cases test
    · rw [twoSlopes_first, twoSlopes_next]; decide
    · rw [seedBoundary_first, seedBoundary_next]; decide
    · rw [mixedBoundary_first, mixedBoundary_next]; decide
    · rw [jetBoundary_first, jetBoundary_next]; decide
theorem helper_width {h : ℕ} (lo : 2314≤h) (hi : h≤33755) :
    WidthGuard helperBank 179730 h 10 :=
  width_at_height _ _ 2314 _ _ lo (by omega) (by decide) (by unfold WidthGuard; decide +kernel)
def helperCutoff (h : ℕ) : ℕ := cutoffCount helperBank.shape 179730 h 10-1
theorem helper_avoids {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2314≤h) (hi : h≤33755) (test : HelperTest) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : test.slope≤G.natDegree) (seed : test.seed≤seedDegree G)
    (excess : G.natDegree+test.excess≤jetDegree G) :
    ∃ Q ∈ evaluated Crt word helperBank.shape (helperCutoff h), ¬ G∣Q := by
  obtain ⟨Q,inside,avoids⟩ := crt_avoiding_row Crt word (bankAt test.cap) 179730 10 test.slope test.excess test.seed
    (by omega) (by omega) (by cases test <;> decide)
    (checked test.cap).nodes (checked test.cap).moment.1 (checked test.cap).moment.2
    (by cases test <;> decide) (helper_width lo hi) (helper_surplus test lo hi) irr seeded slope seed excess
  exact ⟨Q, K1_14_1.evaluated_mono Crt word (s:=(bankAt test.cap).shape) (s':=helperBank.shape)
    rfl rfl rfl (by cases test <;> decide) le_rfl inside, avoids⟩
theorem helper_nonzero {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2314≤h) (hi : h≤33755) :
    ∃ P ∈ evaluated Crt word helperBank.shape (helperCutoff h), P≠0 := by
  have sup := crt_supply Crt word helperBank 179730 10 2 0 1 (by omega) (by omega) (by decide)
    helper_bank_checked.nodes helper_bank_checked.moment.1 helper_bank_checked.moment.2
    (helper_width lo hi) (helper_surplus .twoSlopes lo hi)
  exact nonzero_of_supply Crt word helperBank.shape _ (lt_of_le_of_lt (Nat.zero_le _) sup)
private theorem shape_lower_bound {G : Jet} (nz : G≠0) : G.natDegree≤jetDegree G := by
  have coeff : ((G.coeff G.natDegree).coeff G.leadingCoeff.natDegree) ≠ 0 := by
    rw [coeff_natDegree,coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
  have cap := (jetDegree_le G _).1 le_rfl _ _ coeff
  omega
theorem helper_common_caps {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2314≤h) (hi : h≤33755) {G : Jet} (irr : Irreducible G)
    (seeded : UsesSeed G) (slope : 0<G.natDegree)
    (common : ∀ Q ∈ evaluated Crt word helperBank.shape (helperCutoff h), G∣Q) :
    G.natDegree=1 ∧ 1≤jetDegree G ∧ jetDegree G≤7 ∧
      1≤seedDegree G ∧ seedDegree G≤61 ∧ (2≤jetDegree G → seedDegree G≤56) := by
  have sb : 1≤seedDegree G := by
    obtain ⟨j,i,hs⟩ := seeded
    have ge := (K1_14_2_2_2_1.seedDegree_le G _).1 le_rfl j i
    omega
  have jb := shape_lower_bound irr.ne_zero
  have not_test (test : HelperTest) (a : test.slope≤G.natDegree)
      (b : test.seed≤seedDegree G) (c : G.natDegree+test.excess≤jetDegree G) : False := by
    obtain ⟨Q,hQ,avoid⟩ := helper_avoids Crt word lo hi test irr seeded a b c
    exact avoid (common Q hQ)
  have linear : G.natDegree=1 := by
    by_contra! bad
    exact not_test .twoSlopes (by change 2≤G.natDegree; omega) sb (by simpa [HelperTest.excess] using jb)
  refine ⟨linear, by omega, ?_, sb, ?_, ?_⟩
  · by_contra! bad
    exact not_test .jetBoundary (by change 1≤G.natDegree; omega) sb
      (by change G.natDegree+7≤jetDegree G; omega)
  · by_contra! bad
    exact not_test .seedBoundary (by change 1≤G.natDegree; omega) (by change 62≤seedDegree G; omega)
      (by simpa [HelperTest.excess] using jb)
  · intro j
    by_contra! bad
    exact not_test .mixedBoundary (by change 1≤G.natDegree; omega) (by change 57≤seedDegree G; omega)
      (by change G.natDegree+1≤jetDegree G; omega)
theorem helper_not_two {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : 2314≤h) (hi : h≤33755) {G H : Jet} (g : Irreducible G) (i : Irreducible H)
    (cop : IsRelPrime G H) (gs : 0<G.natDegree) (hs : 0<H.natDegree)
    (gu : UsesSeed G) (hu : UsesSeed H)
    (allG : ∀ Q ∈ evaluated Crt word helperBank.shape (helperCutoff h), G∣Q)
    (allH : ∀ Q ∈ evaluated Crt word helperBank.shape (helperCutoff h), H∣Q) : False := by
  have supply := crt_supply Crt word helperBank 179730 10 2 0 1 (by omega) (by omega) (by decide)
    helper_bank_checked.nodes helper_bank_checked.moment.1 helper_bank_checked.moment.2
    (helper_width lo hi) (helper_surplus .twoSlopes lo hi)
  obtain ⟨P,hP,np⟩ := helper_nonzero Crt word lo hi
  have hpc (j i : ℕ) : ((P.coeff j).coeff i).totalDegree ≤ helperBank.shape.U := by
    by_cases zero : ((P.coeff j).coeff i)=0
    · simp [zero]
    · exact (evaluated_shape Crt word hP j i zero).2.2
  exact HelperPrefix.not_two_common helperBank.shape h (cutoffCount helperBank.shape 179730 h 10)
    (by omega) (evaluated Crt word helperBank.shape) G H P g i cop gs hs gu hu np hP
    (by decide) hpc (fun _ _ _ hR => evaluated_shape Crt word hR)
    (fun W _ R hR hnR => P0_10_1.leading_bound (by omega) (by omega) Crt word helperBank.shape W R hR hnR)
    (fun _ _ _ hR j a hshift => evaluated_mono Crt word rfl rfl rfl le_rfl hshift
      (P0_10_1.evaluated_shift Crt word hR j a))
    supply allG allH
end Lower6960.Prefix6969Helper
end Z6969Source0597

-- Source: Research6969.TransitionBankChecks09
section Z6969Source0598
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 0
namespace Research6969.TransitionBanks
open P1_7_1_3 (momentEstimate)
open P1_7_1_3_2 (moment_from_blocks)

private theorem pole162 : momentEstimate 789 179 = 11126431075 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank162 (u : ℕ) : P3_7_1.BankOK (bank162 u) :=
  P3_7_1.checked (bank162 u) (m:=570) (B:=789) (J:=179) (N:=5776980049920) (M:=11126431075) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole162
theorem free162_0 : TransitionSources.Free 2314 65 (bank162 40650) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank162 40650)) 2314 = 59572348106185720 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank162 40650)) 2315 = 90686076696982910 := by decide +kernel
  refine ⟨rank162 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free162_1 : TransitionSources.Free 2412 65 (bank162 16965) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank162 16965)) 2412 = 10958185319283990 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank162 16965)) 2413 = 16158020810357830 := by decide +kernel
  refine ⟨rank162 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole163 : momentEstimate 792 174 = 11019070253 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank163 (u : ℕ) : P3_7_1.BankOK (bank163 u) :=
  P3_7_1.checked (bank163 u) (m:=570) (B:=792) (J:=174) (N:=5654852403200) (M:=11019070253) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole163
private theorem pole164 : momentEstimate 804 181 = 11923349975 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank164 (u : ℕ) : P3_7_1.BankOK (bank164 u) :=
  P3_7_1.checked (bank164 u) (m:=580) (B:=804) (J:=181) (N:=6056834760704) (M:=11923349975) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole164
theorem free164_0 : TransitionSources.Free 2314 41 (bank164 6138) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank164 6138)) 2314 = 1447307799604940 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank164 6138)) 2315 = 2191337259324150 := by decide +kernel
  refine ⟨rank164 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free164_1 : TransitionSources.Free 2412 41 (bank164 5088) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank164 5088)) 2412 = 1045501231457620 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank164 5088)) 2413 = 1536046507882880 := by decide +kernel
  refine ⟨rank164 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole165 : momentEstimate 804 182 = 11974188965 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank165 (u : ℕ) : P3_7_1.BankOK (bank165 u) :=
  P3_7_1.checked (bank165 u) (m:=580) (B:=804) (J:=182) (N:=6082014740480) (M:=11974188965) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole165
theorem free165_0 : TransitionSources.Free 2314 41 (bank165 6130) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank165 6130)) 2314 = 1426119200105926 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank165 6130)) 2315 = 2172210238215386 := by decide +kernel
  refine ⟨rank165 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free165_1 : TransitionSources.Free 2412 41 (bank165 5082) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank165 5082)) 2412 = 1058610064922826 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank165 5082)) 2413 = 1550648162297026 := by decide +kernel
  refine ⟨rank165 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole166 : momentEstimate 818 185 = 12818954657 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank166 (u : ℕ) : P3_7_1.BankOK (bank166 u) :=
  P3_7_1.checked (bank166 u) (m:=590) (B:=818) (J:=185) (N:=6397599416320) (M:=12818954657) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole166
theorem free166_0 : TransitionSources.Free 2314 41 (bank166 6058) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank166 6058)) 2314 = 1498871811768556 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank166 6058)) 2315 = 2264568959305790 := by decide +kernel
  refine ⟨rank166 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free166_1 : TransitionSources.Free 2412 41 (bank166 5048) := by
  have left : TransitionArithmetic.value (TransitionSources.request 41 (bank166 5048)) 2412 = 1111860264510468 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 41 (bank166 5048)) 2413 = 1622002542179382 := by decide +kernel
  refine ⟨rank166 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole167 : momentEstimate 823 185 = 13072778317 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank167 (u : ℕ) : P3_7_1.BankOK (bank167 u) :=
  P3_7_1.checked (bank167 u) (m:=594) (B:=823) (J:=185) (N:=6495116984320) (M:=13072778317) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole167
theorem free167_0 : TransitionSources.Free 2314 65 (bank167 24691) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank167 24691)) 2314 = 23853279836398262 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank167 24691)) 2315 = 36720672310151362 := by decide +kernel
  refine ⟨rank167 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free167_1 : TransitionSources.Free 2412 65 (bank167 13649) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank167 13649)) 2412 = 7734884639698125 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank167 13649)) 2413 = 11507693772003975 := by decide +kernel
  refine ⟨rank167 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole168 : momentEstimate 824 185 = 13123950482 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank168 (u : ℕ) : P3_7_1.BankOK (bank168 u) :=
  P3_7_1.checked (bank168 u) (m:=594) (B:=824) (J:=185) (N:=6495116984320) (M:=13123950482) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole168
theorem free168_0 : TransitionSources.Free 2314 30 (bank168 4492) := by
  have left : TransitionArithmetic.value (TransitionSources.request 30 (bank168 4492)) 2314 = 852501478549972 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 30 (bank168 4492)) 2315 = 1279655075634380 := by decide +kernel
  refine ⟨rank168 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free168_1 : TransitionSources.Free 2412 30 (bank168 3916) := by
  have left : TransitionArithmetic.value (TransitionSources.request 30 (bank168 3916)) 2412 = 680449310588484 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 30 (bank168 3916)) 2413 = 991934513650876 := by decide +kernel
  refine ⟨rank168 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole169 : momentEstimate 867 191 = 15843358730 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank169 (u : ℕ) : P3_7_1.BankOK (bank169 u) :=
  P3_7_1.checked (bank169 u) (m:=626) (B:=867) (J:=191) (N:=7482311180288) (M:=15843358730) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole169
theorem free169_0 : TransitionSources.Free 2314 76 (bank169 292467) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank169 292467)) 2314 = 3690743505958344352 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank169 292467)) 2315 = 5757455864939103248 := by decide +kernel
  refine ⟨rank169 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free169_1 : TransitionSources.Free 2412 76 (bank169 29097) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank169 29097)) 2412 = 38771510737676160 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank169 29097)) 2413 = 58399220301990136 := by decide +kernel
  refine ⟨rank169 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole170 : momentEstimate 870 191 = 16020316298 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank170 (u : ℕ) : P3_7_1.BankOK (bank170 u) :=
  P3_7_1.checked (bank170 u) (m:=626) (B:=870) (J:=191) (N:=7482311180288) (M:=16020316298) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole170
theorem free170_0 : TransitionSources.Free 2314 76 (bank170 227095) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank170 227095)) 2314 = 2320470307615420480 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank170 227095)) 2315 = 3575501910383661152 := by decide +kernel
  refine ⟨rank170 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free170_1 : TransitionSources.Free 2412 76 (bank170 28384) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank170 28384)) 2412 = 38354560490650320 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank170 28384)) 2413 = 57166476885773500 := by decide +kernel
  refine ⟨rank170 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole171 : momentEstimate 869 188 = 15766391116 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank171 (u : ℕ) : P3_7_1.BankOK (bank171 u) :=
  P3_7_1.checked (bank171 u) (m:=627) (B:=869) (J:=188) (N:=7419528216576) (M:=15766391116) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole171
theorem free171_0 : TransitionSources.Free 2314 75 (bank171 201573) := by
  have left : TransitionArithmetic.value (TransitionSources.request 75 (bank171 201573)) 2314 = 1806942944864287573 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 75 (bank171 201573)) 2315 = 2782624671589129430 := by decide +kernel
  refine ⟨rank171 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free171_1 : TransitionSources.Free 2412 75 (bank171 27879) := by
  have left : TransitionArithmetic.value (TransitionSources.request 75 (bank171 27879)) 2412 = 36604044407696220 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 75 (bank171 27879)) 2413 = 54511943054044000 := by decide +kernel
  refine ⟨rank171 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free171_2 : TransitionSources.Free 2412 75 (bank171 201573) := by
  have left : TransitionArithmetic.value (TransitionSources.request 75 (bank171 201573)) 2412 = 97423752163898789559 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 75 (bank171 201573)) 2413 = 98399433890623631416 := by decide +kernel
  refine ⟨rank171 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole172 : momentEstimate 869 199 = 16475620761 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank172 (u : ℕ) : P3_7_1.BankOK (bank172 u) :=
  P3_7_1.checked (bank172 u) (m:=627) (B:=869) (J:=199) (N:=7745044480000) (M:=16475620761) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole172
theorem free172_0 : TransitionSources.Free 2314 75 (bank172 88577) := by
  have left : TransitionArithmetic.value (TransitionSources.request 75 (bank172 88577)) 2314 = 364264421860146276 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 75 (bank172 88577)) 2315 = 562107477622403160 := by decide +kernel
  refine ⟨rank172 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free172_1 : TransitionSources.Free 2412 75 (bank172 23613) := by
  have left : TransitionArithmetic.value (TransitionSources.request 75 (bank172 23613)) 2412 = 27433891570099204 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 75 (bank172 23613)) 2413 = 40924400882251696 := by decide +kernel
  refine ⟨rank172 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole173 : momentEstimate 872 192 = 16204478458 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank173 (u : ℕ) : P3_7_1.BankOK (bank173 u) :=
  P3_7_1.checked (bank173 u) (m:=630) (B:=872) (J:=192) (N:=7619678044160) (M:=16204478458) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole173
theorem free173_0 : TransitionSources.Free 2314 76 (bank173 184768) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank173 184768)) 2314 = 1487119985761580144 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank173 184768)) 2315 = 2325877975986000280 := by decide +kernel
  refine ⟨rank173 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free173_1 : TransitionSources.Free 2412 76 (bank173 27639) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank173 27639)) 2412 = 35348219422745280 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank173 27639)) 2413 = 53356598672814960 := by decide +kernel
  refine ⟨rank173 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole174 : momentEstimate 876 192 = 16444710190 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank174 (u : ℕ) : P3_7_1.BankOK (bank174 u) :=
  P3_7_1.checked (bank174 u) (m:=630) (B:=876) (J:=192) (N:=7619678044160) (M:=16444710190) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole174
theorem free174_0 : TransitionSources.Free 2314 76 (bank174 148759) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank174 148759)) 2314 = 1018495765073874440 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank174 148759)) 2315 = 1567346376386395120 := by decide +kernel
  refine ⟨rank174 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free174_1 : TransitionSources.Free 2412 76 (bank174 26788) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank174 26788)) 2412 = 34943830990118190 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank174 26788)) 2413 = 52020939424888700 := by decide +kernel
  refine ⟨rank174 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole175 : momentEstimate 878 193 = 16632572003 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank175 (u : ℕ) : P3_7_1.BankOK (bank175 u) :=
  P3_7_1.checked (bank175 u) (m:=634) (B:=878) (J:=193) (N:=7758708736000) (M:=16632572003) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole175
theorem free175_0 : TransitionSources.Free 2314 76 (bank175 125592) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank175 125592)) 2314 = 700315260210648108 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank175 125592)) 2315 = 1095121281452735160 := by decide +kernel
  refine ⟨rank175 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free175_1 : TransitionSources.Free 2412 76 (bank175 25973) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank175 25973)) 2412 = 31824121910339772 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank175 25973)) 2413 = 48025451965331178 := by decide +kernel
  refine ⟨rank175 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole176 : momentEstimate 882 194 = 16945191716 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank176 (u : ℕ) : P3_7_1.BankOK (bank176 u) :=
  P3_7_1.checked (bank176 u) (m:=636) (B:=882) (J:=194) (N:=7844154572800) (M:=16945191716) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole176
theorem free176_0 : TransitionSources.Free 2314 76 (bank176 98699) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank176 98699)) 2314 = 441280066107917400 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank176 98699)) 2315 = 688394914053987000 := by decide +kernel
  refine ⟨rank176 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free176_1 : TransitionSources.Free 2412 76 (bank176 24684) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank176 24684)) 2412 = 29293831414953660 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank176 24684)) 2413 = 44124153026209140 := by decide +kernel
  refine ⟨rank176 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole177 : momentEstimate 885 194 = 17131221716 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank177 (u : ℕ) : P3_7_1.BankOK (bank177 u) :=
  P3_7_1.checked (bank177 u) (m:=638) (B:=885) (J:=194) (N:=7899413217280) (M:=17131221716) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole177
theorem free177_0 : TransitionSources.Free 2314 76 (bank177 92547) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank177 92547)) 2314 = 392617995661021026 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank177 92547)) 2315 = 611491535848281690 := by decide +kernel
  refine ⟨rank177 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free177_1 : TransitionSources.Free 2412 76 (bank177 24344) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank177 24344)) 2412 = 28811034706419945 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank177 24344)) 2413 = 43342128049779405 := by decide +kernel
  refine ⟨rank177 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole178 : momentEstimate 888 195 = 17387809020 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank178 (u : ℕ) : P3_7_1.BankOK (bank178 u) :=
  P3_7_1.checked (bank178 u) (m:=640) (B:=888) (J:=195) (N:=7985899765760) (M:=17387809020) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole178
theorem free178_0 : TransitionSources.Free 2314 76 (bank178 80371) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank178 80371)) 2314 = 298722728167658328 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank178 80371)) 2315 = 465651525485134512 := by decide +kernel
  refine ⟨rank178 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free178_1 : TransitionSources.Free 2412 76 (bank178 23472) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank178 23472)) 2412 = 27031173992764100 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank178 23472)) 2413 = 40692048382348168 := by decide +kernel
  refine ⟨rank178 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole179 : momentEstimate 891 195 = 17577396586 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank179 (u : ℕ) : P3_7_1.BankOK (bank179 u) :=
  P3_7_1.checked (bank179 u) (m:=642) (B:=891) (J:=195) (N:=8041801449472) (M:=17577396586) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole179
theorem free179_0 : TransitionSources.Free 2314 76 (bank179 76613) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank179 76613)) 2314 = 274796539404230838 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank179 76613)) 2315 = 427599962116247490 := by decide +kernel
  refine ⟨rank179 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free179_1 : TransitionSources.Free 2412 76 (bank179 23197) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank179 23197)) 2412 = 26733637520501814 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank179 23197)) 2413 = 40174824267126290 := by decide +kernel
  refine ⟨rank179 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
end Research6969.TransitionBanks
end Z6969Source0598

-- Source: Research6969.TransitionBankChecks10
section Z6969Source0599
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 0
namespace Research6969.TransitionBanks
open P1_7_1_3 (momentEstimate)
open P1_7_1_3_2 (moment_from_blocks)

private theorem pole180 : momentEstimate 896 197 = 18038668599 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank180 (u : ℕ) : P3_7_1.BankOK (bank180 u) :=
  P3_7_1.checked (bank180 u) (m:=646) (B:=896) (J:=197) (N:=8217479086080) (M:=18038668599) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole180
theorem free180_0 : TransitionSources.Free 2314 76 (bank180 62680) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank180 62680)) 2314 = 184675267226131956 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank180 62680)) 2315 = 289010085642505674 := by decide +kernel
  refine ⟨rank180 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free180_1 : TransitionSources.Free 2412 76 (bank180 21819) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank180 21819)) 2412 = 23729622991341840 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank180 21819)) 2413 = 35860326360073440 := by decide +kernel
  refine ⟨rank180 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole181 : momentEstimate 897 197 = 18103487397 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank181 (u : ℕ) : P3_7_1.BankOK (bank181 u) :=
  P3_7_1.checked (bank181 u) (m:=646) (B:=897) (J:=197) (N:=8217479086080) (M:=18103487397) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole181
theorem free181_0 : TransitionSources.Free 2314 76 (bank181 61748) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank181 61748)) 2314 = 181792256979179691 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank181 61748)) 2315 = 283287569745054735 := by decide +kernel
  refine ⟨rank181 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free181_1 : TransitionSources.Free 2412 76 (bank181 21723) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank181 21723)) 2412 = 23920831072923678 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank181 21723)) 2413 = 35973575077683522 := by decide +kernel
  refine ⟨rank181 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole182 : momentEstimate 900 198 = 18370859424 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank182 (u : ℕ) : P3_7_1.BankOK (bank182 u) :=
  P3_7_1.checked (bank182 u) (m:=650) (B:=900) (J:=198) (N:=8363671289856) (M:=18370859424) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole182
theorem free182_0 : TransitionSources.Free 2314 76 (bank182 57760) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank182 57760)) 2314 = 156312460452798903 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank182 57760)) 2315 = 246161098014836730 := by decide +kernel
  refine ⟨rank182 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free182_1 : TransitionSources.Free 2412 76 (bank182 21248) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank182 21248)) 2412 = 22497196364499501 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank182 21248)) 2413 = 34163647518520224 := by decide +kernel
  refine ⟨rank182 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole183 : momentEstimate 903 198 = 18568500055 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank183 (u : ℕ) : P3_7_1.BankOK (bank183 u) :=
  P3_7_1.checked (bank183 u) (m:=650) (B:=903) (J:=198) (N:=8363671289856) (M:=18568500055) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole183
theorem free183_0 : TransitionSources.Free 2314 76 (bank183 54742) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank183 54742)) 2314 = 145986068653269884 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank183 54742)) 2315 = 227235119330436334 := by decide +kernel
  refine ⟨rank183 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free183_1 : TransitionSources.Free 2412 76 (bank183 20877) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank183 20877)) 2412 = 22541360463767574 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank183 20877)) 2413 = 33879937744466099 := by decide +kernel
  refine ⟨rank183 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole184 : momentEstimate 906 199 = 18841034461 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank184 (u : ℕ) : P3_7_1.BankOK (bank184 u) :=
  P3_7_1.checked (bank184 u) (m:=654) (B:=906) (J:=199) (N:=8511579750400) (M:=18841034461) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole184
theorem free184_0 : TransitionSources.Free 2314 76 (bank184 51224) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank184 51224)) 2314 = 125308478763107700 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank184 51224)) 2315 = 197262068291918250 := by decide +kernel
  refine ⟨rank184 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free184_1 : TransitionSources.Free 2412 76 (bank184 20384) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank184 20384)) 2412 = 21135530590767360 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank184 20384)) 2413 = 32068297626396390 := by decide +kernel
  refine ⟨rank184 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole185 : momentEstimate 908 200 = 19048970063 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank185 (u : ℕ) : P3_7_1.BankOK (bank185 u) :=
  P3_7_1.checked (bank185 u) (m:=656) (B:=908) (J:=200) (N:=8602464026624) (M:=19048970063) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole185
theorem free185_0 : TransitionSources.Free 2314 76 (bank185 48641) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank185 48641)) 2314 = 112802642221981338 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank185 48641)) 2315 = 178264843843907700 := by decide +kernel
  refine ⟨rank185 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free185_1 : TransitionSources.Free 2412 76 (bank185 19986) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank185 19986)) 2412 = 20280885815012724 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank185 19986)) 2413 = 30885205319415766 := by decide +kernel
  refine ⟨rank185 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole186 : momentEstimate 910 200 = 19184229663 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank186 (u : ℕ) : P3_7_1.BankOK (bank186 u) :=
  P3_7_1.checked (bank186 u) (m:=656) (B:=910) (J:=200) (N:=8602464026624) (M:=19184229663) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole186
theorem free186_0 : TransitionSources.Free 2314 76 (bank186 46700) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank186 46700)) 2314 = 106315544665596249 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank186 46700)) 2315 = 166906103468538906 := by decide +kernel
  refine ⟨rank186 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free186_1 : TransitionSources.Free 2412 76 (bank186 19684) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank186 19684)) 2412 = 20078589186422415 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank186 19684)) 2413 = 30407225202199620 := by decide +kernel
  refine ⟨rank186 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole187 : momentEstimate 918 206 = 20188806092 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank187 (u : ℕ) : P3_7_1.BankOK (bank187 u) :=
  P3_7_1.checked (bank187 u) (m:=662) (B:=918) (J:=206) (N:=8977766154240) (M:=20188806092) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole187
theorem free187_0 : TransitionSources.Free 2314 75 (bank187 32183) := by
  have left : TransitionArithmetic.value (TransitionSources.request 75 (bank187 32183)) 2314 = 51858108490465296 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 75 (bank187 32183)) 2315 = 81904839112651680 := by decide +kernel
  refine ⟨rank187 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free187_1 : TransitionSources.Free 2412 75 (bank187 16602) := by
  have left : TransitionArithmetic.value (TransitionSources.request 75 (bank187 16602)) 2412 = 14671974844970856 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 75 (bank187 16602)) 2413 = 22343990260996376 := by decide +kernel
  refine ⟨rank187 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole188 : momentEstimate 920 202 = 20024299600 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank188 (u : ℕ) : P3_7_1.BankOK (bank188 u) :=
  P3_7_1.checked (bank188 u) (m:=664) (B:=920) (J:=202) (N:=8905622290432) (M:=20024299600) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole188
theorem free188_0 : TransitionSources.Free 2314 76 (bank188 40375) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank188 40375)) 2314 = 80696527971010868 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank188 40375)) 2315 = 127439087842148152 := by decide +kernel
  refine ⟨rank188 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free188_1 : TransitionSources.Free 2412 76 (bank188 18578) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank188 18578)) 2412 = 18202214904573150 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank188 18578)) 2413 = 27697989476615040 := by decide +kernel
  refine ⟨rank188 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole189 : momentEstimate 924 203 = 20383503144 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank189 (u : ℕ) : P3_7_1.BankOK (bank189 u) :=
  P3_7_1.checked (bank189 u) (m:=666) (B:=924) (J:=203) (N:=8999288700928) (M:=20383503144) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole189
theorem free189_0 : TransitionSources.Free 2314 76 (bank189 37687) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank189 37687)) 2314 = 71763206795855568 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank189 37687)) 2315 = 113017100404717152 := by decide +kernel
  refine ⟨rank189 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free189_1 : TransitionSources.Free 2412 76 (bank189 18034) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank189 18034)) 2412 = 17527237569001080 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank189 18034)) 2413 = 26591059883177040 := by decide +kernel
  refine ⟨rank189 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole190 : momentEstimate 927 203 = 20597080434 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank190 (u : ℕ) : P3_7_1.BankOK (bank190 u) :=
  P3_7_1.checked (bank190 u) (m:=668) (B:=927) (J:=203) (N:=9059825090560) (M:=20597080434) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole190
theorem free190_0 : TransitionSources.Free 2314 76 (bank190 37026) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank190 37026)) 2314 = 70055785505692276 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank190 37026)) 2315 = 110157737089257728 := by decide +kernel
  refine ⟨rank190 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free190_1 : TransitionSources.Free 2412 76 (bank190 17912) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank190 17912)) 2412 = 17457351250229730 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank190 17912)) 2413 = 26462375415950082 := by decide +kernel
  refine ⟨rank190 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole191 : momentEstimate 930 204 = 20891646965 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank191 (u : ℕ) : P3_7_1.BankOK (bank191 u) :=
  P3_7_1.checked (bank191 u) (m:=670) (B:=930) (J:=204) (N:=9154580971520) (M:=20891646965) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole191
theorem free191_0 : TransitionSources.Free 2314 76 (bank191 35220) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank191 35220)) 2314 = 63956696373771525 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank191 35220)) 2315 = 100632720168719770 := by decide +kernel
  refine ⟨rank191 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free191_1 : TransitionSources.Free 2412 76 (bank191 17509) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank191 17509)) 2412 = 16818646341667125 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank191 17509)) 2413 = 25515669513977950 := by decide +kernel
  refine ⟨rank191 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole192 : momentEstimate 962 208 = 23645774460 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank192 (u : ℕ) : P3_7_1.BankOK (bank192 u) :=
  P3_7_1.checked (bank192 u) (m:=690) (B:=962) (J:=208) (N:=9921631092736) (M:=23645774460) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole192
private theorem pole193 : momentEstimate 962 212 = 23997864317 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank193 (u : ℕ) : P3_7_1.BankOK (bank193 u) :=
  P3_7_1.checked (bank193 u) (m:=690) (B:=962) (J:=212) (N:=10065769922560) (M:=23997864317) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole193
private theorem pole194 : momentEstimate 962 217 = 24434817260 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank194 (u : ℕ) : P3_7_1.BankOK (bank194 u) :=
  P3_7_1.checked (bank194 u) (m:=690) (B:=962) (J:=217) (N:=10244384358400) (M:=24434817260) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole194
private theorem pole195 : momentEstimate 963 208 = 23724874690 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank195 (u : ℕ) : P3_7_1.BankOK (bank195 u) :=
  P3_7_1.checked (bank195 u) (m:=690) (B:=963) (J:=208) (N:=9921631092736) (M:=23724874690) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole195
private theorem pole196 : momentEstimate 963 212 = 24078187611 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank196 (u : ℕ) : P3_7_1.BankOK (bank196 u) :=
  P3_7_1.checked (bank196 u) (m:=690) (B:=963) (J:=212) (N:=10065769922560) (M:=24078187611) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole196
private theorem pole197 : momentEstimate 963 217 = 24516657294 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank197 (u : ℕ) : P3_7_1.BankOK (bank197 u) :=
  P3_7_1.checked (bank197 u) (m:=690) (B:=963) (J:=217) (N:=10244384358400) (M:=24516657294) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole197
end Research6969.TransitionBanks
end Z6969Source0599

-- Source: Research6969.TransitionBankChecks11
section Z6969Source0600
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 0
namespace Research6969.TransitionBanks
open P1_7_1_3 (momentEstimate)
open P1_7_1_3_2 (moment_from_blocks)

private theorem pole198 : momentEstimate 1079 242 = 38464827595 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank198 (u : ℕ) : P3_7_1.BankOK (bank198 u) :=
  P3_7_1.checked (bank198 u) (m:=777) (B:=1079) (J:=242) (N:=14510937341952) (M:=38464827595) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole198
theorem free198_0 : TransitionSources.Free 2314 65 (bank198 9780) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank198 9780)) 2314 = 7116163751166850 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank198 9780)) 2315 = 11574780479675219 := by decide +kernel
  refine ⟨rank198 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free198_1 : TransitionSources.Free 2412 65 (bank198 7884) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank198 7884)) 2412 = 5010526608663060 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank198 7884)) 2413 = 7790615789988505 := by decide +kernel
  refine ⟨rank198 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole199 : momentEstimate 1139 255 = 47675541672 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank199 (u : ℕ) : P3_7_1.BankOK (bank199 u) :=
  P3_7_1.checked (bank199 u) (m:=820) (B:=1139) (J:=255) (N:=17030719733760) (M:=47675541672) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole199
theorem free199_0 : TransitionSources.Free 2314 65 (bank199 9241) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank199 9241)) 2314 = 7185028796682048 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank199 9241)) 2315 = 11845379891630880 := by decide +kernel
  refine ⟨rank199 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free199_1 : TransitionSources.Free 2412 65 (bank199 7608) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank199 7608)) 2412 = 5279472691226048 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank199 7608)) 2413 = 8310307843904752 := by decide +kernel
  refine ⟨rank199 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole200 : momentEstimate 1150 248 = 48121815022 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank200 (u : ℕ) : P3_7_1.BankOK (bank200 u) :=
  P3_7_1.checked (bank200 u) (m:=825) (B:=1150) (J:=248) (N:=16903818182656) (M:=48121815022) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole200
private theorem pole201 : momentEstimate 1150 253 = 48873782027 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank201 (u : ℕ) : P3_7_1.BankOK (bank201 u) :=
  P3_7_1.checked (bank201 u) (m:=825) (B:=1150) (J:=253) (N:=17161575202816) (M:=48873782027) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole201
private theorem pole202 : momentEstimate 1150 260 = 49918096074 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank202 (u : ℕ) : P3_7_1.BankOK (bank202 u) :=
  P3_7_1.checked (bank202 u) (m:=825) (B:=1150) (J:=260) (N:=17518948515840) (M:=49918096074) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole202
private theorem pole203 : momentEstimate 1151 248 = 48256472894 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank203 (u : ℕ) : P3_7_1.BankOK (bank203 u) :=
  P3_7_1.checked (bank203 u) (m:=825) (B:=1151) (J:=248) (N:=16903818182656) (M:=48256472894) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole203
private theorem pole204 : momentEstimate 1151 253 = 49010625289 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank204 (u : ℕ) : P3_7_1.BankOK (bank204 u) :=
  P3_7_1.checked (bank204 u) (m:=825) (B:=1151) (J:=253) (N:=17161575202816) (M:=49010625289) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole204
private theorem pole205 : momentEstimate 1151 260 = 50057971890 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank205 (u : ℕ) : P3_7_1.BankOK (bank205 u) :=
  P3_7_1.checked (bank205 u) (m:=825) (B:=1151) (J:=260) (N:=17518948515840) (M:=50057971890) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole205
private theorem pole206 : momentEstimate 1201 269 = 58933082332 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank206 (u : ℕ) : P3_7_1.BankOK (bank206 u) :=
  P3_7_1.checked (bank206 u) (m:=865) (B:=1201) (J:=269) (N:=19985667194880) (M:=58933082332) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole206
theorem free206_0 : TransitionSources.Free 2314 65 (bank206 8864) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank206 8864)) 2314 = 7563352287927735 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank206 8864)) 2315 = 12577238600640975 := by decide +kernel
  refine ⟨rank206 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free206_1 : TransitionSources.Free 2412 65 (bank206 7419) := by
  have left : TransitionArithmetic.value (TransitionSources.request 65 (bank206 7419)) 2412 = 5734393785529290 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 65 (bank206 7419)) 2413 = 9104500700323210 := by decide +kernel
  refine ⟨rank206 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole207 : momentEstimate 1217 272 = 62028176139 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank207 (u : ℕ) : P3_7_1.BankOK (bank207 u) :=
  P3_7_1.checked (bank207 u) (m:=877) (B:=1217) (J:=272) (N:=20785262231552) (M:=62028176139) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole207
theorem free207_0 : TransitionSources.Free 2314 76 (bank207 11435) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank207 11435)) 2314 = 12449253482181906 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank207 11435)) 2315 = 21107022681092664 := by decide +kernel
  refine ⟨rank207 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free207_1 : TransitionSources.Free 2412 76 (bank207 9165) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank207 9165)) 2412 = 8703825346348905 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank207 9165)) 2413 = 14040081873455318 := by decide +kernel
  refine ⟨rank207 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole208 : momentEstimate 1229 274 = 64382650838 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank208 (u : ℕ) : P3_7_1.BankOK (bank208 u) :=
  P3_7_1.checked (bank208 u) (m:=886) (B:=1229) (J:=274) (N:=21383938048000) (M:=64382650838) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole208
theorem free208_0 : TransitionSources.Free 2314 76 (bank208 11310) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank208 11310)) 2314 = 12354573879638496 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank208 11310)) 2315 = 21053426822202060 := by decide +kernel
  refine ⟨rank208 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free208_1 : TransitionSources.Free 2412 76 (bank208 9103) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank208 9103)) 2412 = 8624757977455752 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank208 9103)) 2413 = 14031560626245448 := by decide +kernel
  refine ⟨rank208 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole209 : momentEstimate 1229 276 = 64746366769 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank209 (u : ℕ) : P3_7_1.BankOK (bank209 u) :=
  P3_7_1.checked (bank209 u) (m:=886) (B:=1229) (J:=276) (N:=21501770989568) (M:=64746366769) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole209
theorem free209_0 : TransitionSources.Free 2314 76 (bank209 11249) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank209 11249)) 2314 = 12290915925984375 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank209 11249)) 2315 = 20952724241396250 := by decide +kernel
  refine ⟨rank209 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free209_1 : TransitionSources.Free 2412 76 (bank209 9062) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank209 9062)) 2412 = 8649452683216332 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank209 9062)) 2413 = 14042885878075770 := by decide +kernel
  refine ⟨rank209 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole210 : momentEstimate 1250 280 = 69141668633 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank210 (u : ℕ) : P3_7_1.BankOK (bank210 u) :=
  P3_7_1.checked (bank210 u) (m:=901) (B:=1250) (J:=280) (N:=22569516007424) (M:=69141668633) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole210
theorem free210_0 : TransitionSources.Free 2314 76 (bank210 11036) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank210 11036)) 2314 = 12472671945033261 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank210 11036)) 2315 = 21216113795057688 := by decide +kernel
  refine ⟨rank210 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free210_1 : TransitionSources.Free 2412 76 (bank210 8954) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank210 8954)) 2412 = 8916732912766770 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank210 8954)) 2413 = 14439156681509010 := by decide +kernel
  refine ⟨rank210 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole211 : momentEstimate 1267 284 = 73012155113 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank211 (u : ℕ) : P3_7_1.BankOK (bank211 u) :=
  P3_7_1.checked (bank211 u) (m:=912) (B:=1267) (J:=284) (N:=23441086873600) (M:=73012155113) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole211
theorem free211_0 : TransitionSources.Free 2314 75 (bank211 10626) := by
  have left : TransitionArithmetic.value (TransitionSources.request 75 (bank211 10626)) 2314 = 12079983092071512 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 75 (bank211 10626)) 2315 = 20522579104052490 := by decide +kernel
  refine ⟨rank211 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free211_1 : TransitionSources.Free 2412 75 (bank211 8704) := by
  have left : TransitionArithmetic.value (TransitionSources.request 75 (bank211 8704)) 2412 = 8813737939220190 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 75 (bank211 8704)) 2413 = 14248877839974760 := by decide +kernel
  refine ⟨rank211 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free211_2 : TransitionSources.Free 2412 75 (bank211 10626) := by
  have left : TransitionArithmetic.value (TransitionSources.request 75 (bank211 10626)) 2412 = 839454392266207356 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 75 (bank211 10626)) 2413 = 847896988278188334 := by decide +kernel
  refine ⟨rank211 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole212 : momentEstimate 1275 287 = 75115353358 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank212 (u : ℕ) : P3_7_1.BankOK (bank212 u) :=
  P3_7_1.checked (bank212 u) (m:=919) (B:=1275) (J:=287) (N:=24035953999872) (M:=75115353358) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole212
theorem free212_0 : TransitionSources.Free 2314 76 (bank212 10770) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank212 10770)) 2314 = 12343714370352664 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank212 10770)) 2315 = 21211784007393092 := by decide +kernel
  refine ⟨rank212 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free212_1 : TransitionSources.Free 2412 76 (bank212 8810) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank212 8810)) 2412 = 8904741025937328 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank212 8810)) 2413 = 14598287201940156 := by decide +kernel
  refine ⟨rank212 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole213 : momentEstimate 1288 286 = 77398939333 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank213 (u : ℕ) : P3_7_1.BankOK (bank213 u) :=
  P3_7_1.checked (bank213 u) (m:=928) (B:=1288) (J:=286) (N:=24501513093120) (M:=77398939333) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole213
theorem free213_0 : TransitionSources.Free 2314 76 (bank213 10766) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank213 10766)) 2314 = 12516282270699996 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank213 10766)) 2315 = 21536330952502878 := by decide +kernel
  refine ⟨rank213 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free213_1 : TransitionSources.Free 2412 76 (bank213 8827) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank213 8827)) 2412 = 9141353045667666 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank213 8827)) 2413 = 14959189588673576 := by decide +kernel
  refine ⟨rank213 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole214 : momentEstimate 1317 296 = 85393696802 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank214 (u : ℕ) : P3_7_1.BankOK (bank214 u) :=
  P3_7_1.checked (bank214 u) (m:=949) (B:=1317) (J:=296) (N:=26438419611648) (M:=85393696802) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole214
theorem free214_0 : TransitionSources.Free 2314 76 (bank214 10456) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank214 10456)) 2314 = 12824325926407549 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank214 10456)) 2315 = 22008582500419784 := by decide +kernel
  refine ⟨rank214 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free214_1 : TransitionSources.Free 2412 76 (bank214 8650) := by
  have left : TransitionArithmetic.value (TransitionSources.request 76 (bank214 8650)) 2412 = 9384996755026782 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 76 (bank214 8650)) 2413 = 15415801662822424 := by decide +kernel
  refine ⟨rank214 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
private theorem pole215 : momentEstimate 1337 299 = 90341964896 := _root_.ZMom.moment_of_fast _ _ _ (by decide +kernel)
theorem rank215 (u : ℕ) : P3_7_1.BankOK (bank215 u) :=
  P3_7_1.checked (bank215 u) (m:=962) (B:=1337) (J:=299) (N:=27464892416000) (M:=90341964896) rfl rfl rfl rfl rfl
    (by decide) (by decide) (by decide +kernel) (by decide) pole215
theorem free215_0 : TransitionSources.Free 2314 75 (bank215 10166) := by
  have left : TransitionArithmetic.value (TransitionSources.request 75 (bank215 10166)) 2314 = 12858246034787304 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 75 (bank215 10166)) 2315 = 21896516140444440 := by decide +kernel
  refine ⟨rank215 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
theorem free215_1 : TransitionSources.Free 2412 75 (bank215 8473) := by
  have left : TransitionArithmetic.value (TransitionSources.request 75 (bank215 8473)) 2412 = 9363937391760654 := by decide +kernel
  have right : TransitionArithmetic.value (TransitionSources.request 75 (bank215 8473)) 2413 = 15387924906125746 := by decide +kernel
  refine ⟨rank215 _,by decide,by decide,by unfold Lower6960.HelperSource.WidthGuard; decide +kernel,?_,?_⟩
  · rw [left]; decide
  · rw [left,right]; decide
end Research6969.TransitionBanks
end Z6969Source0600

-- Source: Research6969.PrefixWideSchedule
section Z6969Source0601
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 16000

namespace Lower6960.Prefix6969Wide

open Research6969
open Research6969.TransitionBanks
open K1_14 (L)
open K1_14_1 (PoleData CRTLift evaluated)
open Lower6960.HelperSource
open P1_7_4 (Mass)

abbrev count : ℕ := 21
abbrev firstHeight : ℕ := 2314
abbrev lastHeight : ℕ := 2411
abbrev agreement : ℕ := 179730

def reserve (i : Fin count) : ℕ := ![0, 1, 2, 3, 5, 8, 10, 8, 10, 20, 14, 21, 21, 36, 41, 41, 65, 76, 76, 76, 76] i
def bank (i : Fin count) : P1_7.Bank :=
  ![bank2 1529, bank8 1694, bank14 1831, bank21 1963, bank32 2243, bank41 2989, bank42 4552, bank48 2482, bank61 2536, bank73 5660, bank85 2903, bank74 6544, bank116 3644, bank132 9317, bank148 6656, bank117 49199, bank198 9780, bank207 11435, bank179 76613, bank173 184768, bank169 292467] i

theorem free_checked (i : Fin count) : TransitionSources.Free firstHeight (reserve i) (bank i) := by
  fin_cases i
  · exact free2_0
  · exact free8_0
  · exact free14_0
  · exact free21_0
  · exact free32_0
  · exact free41_0
  · exact free42_2
  · exact free48_0
  · exact free61_0
  · exact free73_0
  · exact free85_0
  · exact free74_2
  · exact free116_1
  · exact free132_0
  · exact free148_0
  · exact free117_0
  · exact free198_0
  · exact free207_0
  · exact free179_0
  · exact free173_0
  · exact free169_0

def cutoff (h : ℕ) (i : Fin count) : ℕ :=
  cutoffCount (bank i).shape agreement h (reserve i) - 1

theorem cutoff_fit {h : ℕ} (lo : firstHeight ≤ h) (hi : h ≤ lastHeight) (i : Fin count) :
    cutoff h i + 2 * h * reserve i < (bank i).shape.m * agreement := by
  have cert := free_checked i
  have hw := width_at_height _ _ _ _ _ lo (hi.trans (by decide)) cert.reserve_fit cert.width
  exact Lower6960.FreeSource.buffered_fit (bank i) agreement h (reserve i) hw

theorem free_rows {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : firstHeight ≤ h) (hi : h ≤ lastHeight) (i : Fin count) :
    ∃ P ∈ evaluated Crt word (bank i).shape (cutoff h i), P ≠ 0 :=
  (free_checked i).row Crt word ((by decide : 0 < firstHeight).trans_le lo) lo (hi.trans (by decide))

def suppliedHistory : List Mass :=
  [![13965, 178234, 835524, 4738040],
   ![23965/2, 638225/4, 1444437/2, 8475929/2],
   ![17372/3, 230512/3, 629864, 3352561],
   ![7059/2, 743997/16, 376305, 19643741/9],
   ![16211/9, 851639/36, 482245/2, 5031049/4],
   ![24292/27, 12821, 524355/4, 29910923/36],
   ![73478/121, 1314218/121, 5925831/49, 29910923/36],
   ![73478/121, 1314218/121, 5925831/49, 6160324/9],
   ![73478/121, 1141617/121, 99855, 401956],
   ![77324/147, 3687442/441, 8102131/98, 401956],
   ![77324/147, 3687442/441, 8102131/98, 401956],
   ![61324/121, 3687442/441, 5856386/75, 401956],
   ![61324/121, 923839/121, 1790408/25, 9116377/32],
   ![61324/121, 923839/121, 1790408/25, 9116377/32],
   ![61324/121, 11170728/1681, 58368, 9116377/32],
   ![1322245/3362, 11170728/1681, 58368, 9116377/32],
   ![1322245/3362, 8168588/1323, 55043139/1058, 95648400/361],
   ![1322245/3362, 16330489/2738, 49014791/972, 160202063/605],
   ![470505/1369, 16330489/2738, 49014791/972, 160202063/605],
   ![461692/1369, 16330489/2738, 49014791/972, 160202063/605],
   ![459151/1369, 16330489/2738, 49014791/972, 160202063/605]]

def suppliedDegreeRates : List ℕ := [389083703, 388126102, 388260904, 388304270, 386845787, 389010179, 388311592, 388691591, 162716559, 163566869, 163638726, 163457698, 87370845, 87370845, 80626634, 107152128, 115478646, 115428840, 148643765, 183775545, 243003640]
def suppliedHeightRates : List ℕ := [880343, 882968, 882599, 882480, 886478, 880545, 882460, 881418, 2355968, 2341827, 2340632, 2343643, 4548914, 4548914, 4945860, 3677691, 3390643, 3392036, 2589998, 2066608, 1506053]
def retainedCredit (i : Fin 4) : ℕ := ![128991192184800, 1597290774980, 218703276000, 4035632720] i
abbrev prefixCap : ℕ := 222678544403927220

end Lower6960.Prefix6969Wide
end Z6969Source0601

-- Source: Research6969.PrefixWideGeometry
section Z6969Source0602
set_option autoImplicit true
set_option Elab.async false

section Merged_R6960MainGeometry

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

namespace Lower6960.Prefix6969Wide
open Finset Polynomial
open K1 (I K)
open K1_14 (L Shape Jet jetAt seedHasse)
open K1_14_1 (PoleData CRTLift evaluated evaluated_shape MarkResidues nodeL)
open K1_14_2 (Ambient toJet jetMarkHom)
open K1_14_2_2 (RowCaps Active dual orderOn FixedPart)
open K1_14_2_2R (chainCompatible)
open HelperPrefix (timesShape)
open Prefix6969Helper (helperBank helperCutoff)
open MainPrefixSource (hasse_at_mark)
open Far6969RescueGeometry (Model Family word OnMark contact_at_mark zero_of_contact)
open DifferentialContact (Native)
open PrefixRows (Prepared)
open P1_7_4 (ODEGuard degreeVector introJump introWeight)
open scoped Classical

def terminalShape : Shape := ⟨3000, 4184, 900, 530820⟩

def copies (i : Fin count) : ℕ := (reserve i + 11) / 11

theorem reserve_small (i : Fin count) : reserve i < K1.p := by
  fin_cases i <;> decide +kernel

def freeShape (i : Fin 21) : Shape := (bank i).shape

def movingShape (i : Fin 21) : Shape := timesShape (copies i) helperBank.shape

def stage (i : Fin 21) : P1_7.Stage := ⟨reserve i,bank i,⟨movingShape i,0,0⟩⟩

def cutShape (i : ℕ) : Shape :=
  if hi : i+1<21 then HighCore82258_3.envelope (stage ⟨i+1,hi⟩) else terminalShape

theorem cutShape_fit (i : ℕ) : (cutShape i).J≤(cutShape i).B := by
  unfold cutShape
  split
  · exact Nat.le_add_left _ _
  · decide

def introIndices : List (Fin 21) := [1,2,3,4,5,6,7,8,9,10,11,12,13,14]

def introAccount (k : Fin 4) : List (Fin 21) → (Fin 3→ℕ) → (Fin 3→ℕ) → ℕ
  | [], cap, old =>
      introJump cap old (movingShape 0) k +
        K1_14_2_2_2.ordinaryBudget (cap 2) (cap 0) k
  | i::rest, cap, old =>
      let s := freeShape i
      introJump cap old s k + introAccount k rest
        (fun j=>min (cap j) (degreeVector s j/(reserve i+1)))
        (fun j=>max (old j) (introWeight s k j))

def initialCap (k : Fin 4) : ℕ :=
  introAccount k introIndices (degreeVector (freeShape 0)) (fun _=>0)

theorem initial_small (k : Fin 4) : initialCap k < K1.p := by
  fin_cases k <;> decide +kernel

theorem free_ode_guard (i : Fin 21) : ODEGuard (freeShape i).B (freeShape i).J := by
  fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩

theorem moving_ode_guard (i : Fin 21) : ODEGuard (movingShape i).B (movingShape i).J := by
  fin_cases i <;> exact ⟨by decide,by decide,by decide,by decide +kernel⟩

theorem free_seed_small (i : Fin 21) : (freeShape i).U<K1.p := by
  fin_cases i <;> decide +kernel

theorem moving_seed_small (i : Fin 21) : (movingShape i).U<K1.p := by
  fin_cases i <;> decide +kernel

theorem reserve_pos {i : Fin 21} (hi : 0 < i.val) : 0<reserve i := by
  have checks (j : Fin 21) : (j.val=0) ∨ 0<reserve j := by
    fin_cases j <;> decide +kernel
  exact (checks i).resolve_left (by omega)

/-- The main branch retains the single preparation object, including the
original helper, its one possible exception, and the 21 stripped free rows. -/
structure Rows {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D) where
  source : Fin 21→Jet
  out : Prepared source freeShape copies
    (evaluated Crt (word M) helperBank.shape (helperCutoff M.overhead.toNat)) helperBank.shape
  contact : ∀ i γ, γ∈Γ → jetAt out.exception (M.label γ) (F.scalar γ)≠0 →
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (reserve i+1) (out.free i) ∧
    Native (RingHom.ker (jetMarkHom (M.label γ) (F.scalar γ))) (reserve i+1) (out.helper^copies i)
  fixedFree : ∀ i, FixedPart (out.free i) (freeShape i)
  fixedMoving : ∀ i, FixedPart (out.helper^copies i) (movingShape i)

theorem rows {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2314≤M.overhead.toNat) (hi : M.overhead.toNat≤2411)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) :
    Nonempty (Rows F Crt) := by
  have hiAll : M.overhead.toNat ≤ 33755 := hi.trans (by decide)
  choose P inside nz using free_rows Crt (word M) lo hi
  obtain ⟨out⟩ := PrefixRows.prepare P freeShape copies _ _ nz
    (fun i => evaluated_shape Crt (word M) (inside i))
    (Prefix6969Helper.helper_nonzero Crt (word M) lo hiAll)
    (fun Q hQ => evaluated_shape Crt (word M) hQ)
    (fun _ _ g h cop => Prefix6969Helper.helper_not_two Crt (word M) lo hiAll
      g.1 h.1 cop g.2.1 h.2.1 g.2.2.1 h.2.2.1 g.2.2.2 h.2.2.2)
  refine ⟨⟨P,out,?_,?_,?_⟩⟩
  · intro i γ mem regular
    have fit : reserve i+1 ≤ copies i*11 := by
      change reserve i+1≤((reserve i+11)/11)*11
      omega
    refine out.contacts i _ (RingHom.ker_isPrime _) ?_ (reserve i+1) 11 fit ?_ ?_
    · intro van
      apply regular
      simpa only [K1_14_2.eval_toJet] using RingHom.mem_ker.mp van
    · exact contact_at_mark F Crt noPole residues (inside i) (cutoff_fit lo hi i) γ mem
    · intro H hm
      have wh := Prefix6969Helper.helper_width lo hiAll
      have width : helperCutoff M.overhead.toNat+2*M.overhead.toNat*10 < helperBank.shape.m*179730 :=
        FreeSource.buffered_fit helperBank 179730 _ 10 wh
      exact contact_at_mark F Crt noPole residues hm width γ mem
  · intro i
    exact Classical.choice (K1_14_2_2_1.proof _ _ (out.free_ne i) (out.free_caps i))
  · intro i
    exact Classical.choice (K1_14_2_2_1.proof _ _ (pow_ne_zero _ out.helper_ne) (out.moving_caps i))

def Rows.marks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt) : Finset K :=
  Γ.filter (fun γ=>jetAt R.out.exception (M.label γ) (F.scalar γ)≠0)

def Rows.family {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt) : Family M R.marks :=
  ⟨F.scalar,fun γ hγ=>F.mark γ (mem_filter.mp hγ).1,F.distinct.mono (filter_subset _ _)⟩

theorem Rows.main_contact {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt)
    (i : Fin 21) (γ : K) (mem : γ∈R.marks) :
    Native (RingHom.ker (jetMarkHom (M.label γ) (R.family.scalar γ))) (reserve i+1) (R.out.free i) ∧
    Native (RingHom.ker (jetMarkHom (M.label γ) (R.family.scalar γ))) (reserve i+1) (R.out.helper^copies i) :=
  R.contact i γ (mem_filter.mp mem).1 (mem_filter.mp mem).2

theorem Rows.intro_tests {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt)
    (i : Fin 21) (j : Fin 2) (a : ℕ) (ha : a≤reserve i) (γ : K) (mem : γ∈R.marks) :
    jetAt (seedHasse j a (R.out.free i)) (M.label γ) (R.family.scalar γ)=0 :=
  hasse_at_mark (R.main_contact i γ mem).1 j a ha (ha.trans_lt (reserve_small i))

def Rows.Passes {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt)
    (i : Fin 21) (J : Ideal Ambient) : Prop :=
  orderOn J (R.out.free i) (reserve i+1) ∧
  orderOn J (R.out.helper^copies i) (reserve i+1) ∧ chainCompatible (R.out.free i) (R.out.helper^copies i) J

theorem Rows.failed_cut {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt)
    (i : Fin 21) {J : Ideal Ambient} (active : Active J) (dualJ : dual J) (fail : ¬R.Passes i J) :
    ∃ C : Jet,(RowCaps C (freeShape i) ∨ RowCaps C (movingShape i)) ∧ toJet C∉J ∧
      ∀ γ∈R.marks,OnMark R.family J γ → jetAt C (M.label γ) (R.family.scalar γ)=0 := by
  rcases PrefixStage.order_or_cut active dualJ (reserve_small i) (R.out.free_caps i) (R.out.moving_caps i)
    (pow_ne_zero _ R.out.helper_ne) (moving_ode_guard i).jpos with passes | ⟨C,cap,proper,zero⟩
  · exact (fail passes).elim
  · refine ⟨C,cap,proper,?_⟩
    intro γ hγ on
    obtain ⟨free,moving⟩ := R.main_contact i γ hγ
    exact zero _ _ on free moving

end Lower6960.Prefix6969Wide

end
end Merged_R6960MainGeometry

section Merged_R6960MainGeometryIntro

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Lower6960.Prefix6969Wide
open Finset Polynomial
open K1 (K)
open K1_14 (Shape Jet Seeds FX jetAt graphEval seedHasse atX)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (Ambient OnJet ODE fixedAt)
open K1_14_2_2 (RowCaps Active dual Fits FixedPart fixedOn mass sectionDegree sum_union_le ordinateIncl ODECaps)
open K1_14_2_2_2 (ordinaryBudget ordinate_eq length_le_mass)
open K1_14_3 (NoMovingCommon SeedCover joinCovers joinCovers_covers joinCovers_degree joinCovers_points)
open P1_7_4 (degreeVector introJump introWeight)
open P1_7_4_1 (SectionGeometry IntroFactors factorDegree factorMass factorMass_mono factorTariff
  weightedDegree tariff_step ordinary_charge residual_tariff collect proper_cover own_J_le_B own_caps retained_mass
  Stripped initial_factors strip)
open Far6969RescueGeometry (Model Family OnMark label_injective zero_of_contact)
open P1_7_4_1 (irreducible_cut terminal_piece)
open P0_10R_1 (seed_projection)
open scoped Classical BigOperators

private theorem intro_components
    {P Q : Jet} (hQ : Q ≠ 0) (hnc : NoMovingCommon P Q)
    (hQc : RowCaps Q (movingShape 0)) (later : Fin 21 → Jet)
    (rows : ∀ i, later i ≠ 0 ∧ RowCaps (later i) (freeShape i)) :
    ∀ (is : List (Fin 21)),
    ∀ (D : Finset Jet) (cap : Fin 3 → ℕ), IntroFactors P D → (∀ j, factorMass D j ≤ cap j) →
    ∃ S : Finset (Ideal Ambient), SectionGeometry S ∧
      (∀ k old, mass S k ≤ introAccount k is cap old + weightedDegree old D) ∧
      ∀ z R, (∀ i ∈ is, ∀ j a, a ≤ reserve i →
        jetAt (seedHasse j a (later i)) z R = 0) →
        jetAt Q z R = 0 → (∃ f ∈ D, jetAt f z R = 0) → ∃ I ∈ S, OnJet I z R := by
  classical
  intro is
  induction is with
  | nil =>
    intro D cap hD hcap
    let t := movingShape 0
    have gt := moving_ode_guard 0
    obtain ⟨S, hG, hS, hC⟩ := collect D
      (fun f k => factorTariff t k f + ordinaryBudget (factorDegree f 2) (factorDegree f 0) k)
      (fun f z R => jetAt f z R = 0 ∧ jetAt Q z R = 0)
      (terminal_piece hD hnc hQc gt.jb gt.small hQ)
    refine ⟨S, hG, ?_, ?_⟩
    · intro k old
      have hstep := tariff_step (Finset.empty_subset D) cap old t k hcap
      simp only [Finset.sdiff_empty, weightedDegree, factorMass, Finset.sum_empty,
        mul_zero, Finset.sum_const_zero, Nat.add_zero] at hstep
      have hsum := Nat.add_le_add hstep (ordinary_charge D cap hcap k)
      calc
        _ ≤ ∑ f ∈ D, (factorTariff t k f +
            ordinaryBudget (factorDegree f 2) (factorDegree f 0) k) := hS k
        _ ≤ (weightedDegree old D + introJump cap old t k) +
            ordinaryBudget (cap 2) (cap 0) k := by
          rw [Finset.sum_add_distrib]
          exact hsum
        _ = _ := by
          simp only [introAccount]
          ac_rfl
    · intro z R _ hq ⟨f, hf, hz⟩
      exact hC f hf z R ⟨hz, hq⟩
  | cons i is ih =>
    intro D cap hD hcap
    let s := freeShape i
    let r := reserve i
    let T := D.filter fun f => ∀ j a, a ≤ r → f ∣ seedHasse j a (later i)
    have hT : T ⊆ D := Finset.filter_subset _ _
    have gt := free_ode_guard i
    obtain ⟨hrow, hc⟩ := rows i
    have hTcap (j : Fin 3) :
        factorMass T j ≤ min (cap j) (degreeVector s j / (r+1)) :=
      le_min ((factorMass_mono hT j).trans (hcap j))
        (retained_mass (hD.mono hT) hrow hc (free_seed_small i) r
          (fun f hf => (Finset.mem_filter.mp hf).2) j)
    obtain ⟨laterCover, hLaterGeom, hLaterCap, hLater⟩ :=
      ih T _ (hD.mono hT) hTcap
    obtain ⟨discard, hDiscardGeom, hDiscardCap, hDiscard⟩ :=
      collect (D \ T) (fun f k => factorTariff s k f)
        (fun f z R => jetAt f z R = 0 ∧
          ∀ j a, a ≤ r → jetAt (seedHasse j a (later i)) z R = 0) (by
        intro f hf
        obtain ⟨hfD, hfT⟩ := Finset.mem_sdiff.mp hf
        have hn : ¬ ∀ j a, a ≤ r → f ∣ seedHasse j a (later i) :=
          fun hall => hfT (Finset.mem_filter.mpr ⟨hfD, hall⟩)
        push Not at hn
        obtain ⟨j, a, ha, hd⟩ := hn
        have hirr := (hD.factors f hfD).1
        obtain ⟨S, hG, hF, hC⟩ := proper_cover (irreducible_cut hirr hd)
          (own_J_le_B hirr.ne_zero) gt.jb (own_caps f) (P1_7_4_1_2.proof s (later i) hc j a)
        exact ⟨S, hG, fun k => (hF k).trans_eq (residual_tariff f s gt.jb k),
          fun z R hr => hC z R hr.1 (hr.2 j a ha)⟩)
    refine ⟨discard ∪ laterCover, ?_, ?_, ?_⟩
    · intro I hI
      exact (Finset.mem_union.mp hI).elim (hDiscardGeom I) (hLaterGeom I)
    · intro k old
      let w := fun j => max (old j) (introWeight s k j)
      let newCap := fun j => min (cap j) (degreeVector s j / (r+1))
      have hstep := tariff_step hT cap old s k hcap
      calc
        _ ≤ mass discard k + mass laterCover k := sum_union_le (fun I => sectionDegree I k) _ _
        _ ≤ (∑ f ∈ D \ T, factorTariff s k f) +
            (introAccount k is newCap w + weightedDegree w T) :=
          Nat.add_le_add (hDiscardCap k) (hLaterCap k w)
        _ = introAccount k is newCap w +
            ((∑ f ∈ D \ T, factorTariff s k f) + weightedDegree w T) := by ac_rfl
        _ ≤ introAccount k is newCap w + (weightedDegree old D + introJump cap old s k) :=
          Nat.add_le_add_left hstep _
        _ = _ := by
          change _ = (introJump cap old s k + introAccount k is newCap w) + weightedDegree old D
          ac_rfl
    · intro z R hder hq ⟨f, hf, hz⟩
      by_cases h : f ∈ T
      · obtain ⟨I, hI, hMark⟩ := hLater z R
          (fun l hl => hder l (List.mem_cons_of_mem _ hl)) hq ⟨f, h, hz⟩
        exact ⟨I, Finset.mem_union_right _ hI, hMark⟩
      · obtain ⟨I, hI, hMark⟩ := hDiscard f (Finset.mem_sdiff.mpr ⟨hf, h⟩) z R
          ⟨hz, hder i (List.mem_cons_self ..)⟩
        exact ⟨I, Finset.mem_union_left _ hI, hMark⟩

def Rows.fixedMarksOf {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt) (G : ODE) : Finset K :=
  R.marks.filter (fun γ=>fixedAt G (R.family.scalar γ)=0)

def Rows.fixedMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt) : Finset K :=
  (univ : Finset (Fin 21)).biUnion (fun i=>
    R.fixedMarksOf (R.fixedFree i).equation ∪ R.fixedMarksOf (R.fixedMoving i).equation)

theorem Rows.mem_fixed_free {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt)
    {γ : K} (mark : γ∈R.marks) (i : Fin 21)
    (root : fixedAt (R.fixedFree i).equation (R.family.scalar γ)=0) : γ∈R.fixedMarks :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_union_left _ (mem_filter.mpr ⟨mark,root⟩)⟩

theorem Rows.mem_fixed_moving {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt)
    {γ : K} (mark : γ∈R.marks) (i : Fin 21)
    (root : fixedAt (R.fixedMoving i).equation (R.family.scalar γ)=0) : γ∈R.fixedMarks :=
  mem_biUnion.mpr ⟨i,mem_univ _,mem_union_right _ (mem_filter.mpr ⟨mark,root⟩)⟩

def Rows.Clean {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt) (J : Ideal Ambient) : Prop :=
  ∀ i, ¬ fixedOn (R.fixedFree i).equation J ∧ ¬ fixedOn (R.fixedMoving i).equation J

private theorem Rows.fixed_of_not_clean {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt)
    {J : Ideal Ambient} {γ : K} (mark : γ∈R.marks) (on : OnMark R.family J γ)
    (bad : ¬R.Clean J) : γ∈R.fixedMarks := by
  by_contra absent
  apply bad
  intro i
  constructor
  · intro h
    apply absent (R.mem_fixed_free mark i ?_)
    simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp (on h)
  · intro h
    apply absent (R.mem_fixed_moving mark i ?_)
    simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp (on h)

private theorem Rows.sections {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt) :
    ∃ S : Finset (Ideal Ambient),SectionGeometry S ∧ Fits S initialCap ∧
      ∃ content : Seeds, content≠0 ∧ content.totalDegree≤(freeShape 0).U ∧
      ∀ γ∈R.marks,γ∈R.fixedMarks ∨ graphEval (M.label γ) content=0 ∨ ∃ J∈S,OnMark R.family J γ := by
  obtain ⟨a⟩ := strip (R.out.free_ne 0) (R.out.free_caps 0) (R.fixedFree 0)
  obtain ⟨A,hA,hcap,hroot⟩ := initial_factors a
  obtain ⟨S,geom,fit,cover⟩ := intro_components (pow_ne_zero _ R.out.helper_ne)
    (R.out.no_moving 0) (R.out.moving_caps 0) R.out.free
    (fun i=>⟨R.out.free_ne i,R.out.free_caps i⟩) introIndices A _ hA hcap
  refine ⟨S,geom,?_,a.content,a.content_ne,a.content_le,?_⟩
  · intro k
    simpa only [initialCap,weightedDegree,zero_mul,Finset.sum_const_zero,Nat.add_zero] using fit k (fun _=>0)
  · intro γ hγ
    obtain ⟨p,q⟩ := R.main_contact 0 γ hγ
    rcases a.covers _ _ (zero_of_contact p) with hs | hf | hp
    · exact Or.inr (Or.inl hs)
    · exact Or.inl (R.mem_fixed_free hγ 0 hf)
    · exact Or.inr (Or.inr (cover _ _ (fun i _ j r hr=>R.intro_tests i j r hr γ hγ)
        (zero_of_contact q) (hroot _ _ hp)))

structure Initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt) where
  seed : SeedCover
  seed_cap : seed.curve.totalDegree ≤ initialCap 2
  seed_points : seed.points.card ≤ initialCap 3
  ordinates : Finset FX
  ordinate_cap : ordinates.card ≤ initialCap 0
  content : Seeds
  content_ne : content≠0
  content_cap : content.totalDegree≤(freeShape 0).U
  rankExit : Finset (Ideal Ambient)
  parents : Finset (Ideal Ambient)
  fits : Fits (rankExit∪parents) initialCap
  disjoint : Disjoint rankExit parents
  rank_geom : ∀ J∈rankExit,Active J ∧ ¬dual J
  parent_geom : ∀ J∈parents,Active J ∧ dual J ∧ J.height=2 ∧ R.Clean J
  covers : ∀ γ∈R.marks,γ∈R.fixedMarks ∨ graphEval (M.label γ) content=0 ∨
    seed.Covers (M.label γ) ∨ atX (R.family.scalar γ)∈ordinates ∨
      (∃ J∈rankExit,OnMark R.family J γ) ∨ ∃ J∈parents,OnMark R.family J γ

/-- Form the initial affine section cover, remove fixed-factor marks, and
split the remaining active parents at the actual rank-exit index zero. -/
theorem Rows.initial_cover {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt) :
    Nonempty (Initial R) := by
  obtain ⟨S,geom,fit,content,cn,cc,cover⟩ := R.sections
  let noSeeds := S.filter (fun J=>sectionDegree J 0=0)
  let constY := S.filter (fun J=>0<sectionDegree J 0 ∧
    ¬Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl))
  let active := S.filter (fun J=>0<sectionDegree J 0 ∧
    Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl))
  let rank := active.filter (fun J=>R.Clean J ∧ ¬dual J)
  let parents := active.filter (fun J=>R.Clean J ∧ dual J)
  have geomActive (J : Ideal Ambient) (mem : J∈active) : Active J ∧ J.height=2 := by
    obtain ⟨hin,seedPos,ord⟩ := mem_filter.mp mem
    obtain ⟨prime,dim,height,finite⟩ := geom J hin
    have small (k : Fin 4) := (length_le_mass hin k).trans_lt ((fit k).trans_lt (initial_small k))
    exact ⟨⟨prime,dim,finite.seeds,finite.ordinate,finite.mixed,finite.jets,
      ⟨seedPos,small 0⟩,small 2,small 3,ord⟩,height⟩
  have seed_exists (J : Ideal Ambient) (mem : J∈noSeeds) :
      ∃ C : SeedCover,C.curve.totalDegree≤sectionDegree J 2 ∧ C.points.card≤sectionDegree J 3 ∧
        ∀ z T,OnJet J z T → C.Covers z := by
    obtain ⟨hin,zero⟩ := mem_filter.mp mem
    obtain ⟨prime,dim,_,finite⟩ := geom J hin
    exact seed_projection J prime dim finite zero
  let seedImage (J : Ideal Ambient) : SeedCover :=
    if mem : J∈noSeeds then Classical.choose (seed_exists J mem) else ⟨1,one_ne_zero,∅⟩
  have seed_spec (J : Ideal Ambient) (mem : J∈noSeeds) :
      (seedImage J).curve.totalDegree≤sectionDegree J 2 ∧
        (seedImage J).points.card≤sectionDegree J 3 ∧
        ∀ z T,OnJet J z T → (seedImage J).Covers z := by
    simpa only [seedImage,dite_eq_left mem] using Classical.choose_spec (seed_exists J mem)
  let onY (J : Ideal Ambient) :=
    (R.marks.filter (OnMark R.family J)).image fun γ=>atX (R.family.scalar γ)
  have ordinate_bound (J : Ideal Ambient) (mem : J∈constY) : (onY J).card≤sectionDegree J 0 := by
    obtain ⟨hin,seedPos,ord⟩ := mem_filter.mp mem
    apply le_trans (b:=1) _ seedPos
    apply card_le_one.mpr
    intro y hy z hz
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hy
    obtain ⟨δ,hδ,rfl⟩ := mem_image.mp hz
    exact ordinate_eq (geom J hin).1 ord (mem_filter.mp hγ).2 (mem_filter.mp hδ).2
  refine ⟨⟨joinCovers noSeeds seedImage,?_,?_,constY.biUnion onY,?_,content,cn,cc,
    rank,parents,?_,?_,?_,?_,?_⟩⟩
  · exact (joinCovers_degree _ _).trans ((sum_le_sum fun J mem=>(seed_spec J mem).1).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 2).trans (fit 2)))
  · exact (joinCovers_points _ _).trans ((sum_le_sum fun J mem=>(seed_spec J mem).2.1).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 3).trans (fit 3)))
  · exact card_biUnion_le.trans ((sum_le_sum ordinate_bound).trans
      ((K1_14_2_2.mass_mono (filter_subset _ _) 0).trans (fit 0)))
  · apply K1_14_2_2.fits_mono _ fit
    exact union_subset ((filter_subset _ _).trans (filter_subset _ _))
      ((filter_subset _ _).trans (filter_subset _ _))
  · exact disjoint_left.mpr fun _ a b=>(mem_filter.mp a).2.2 (mem_filter.mp b).2.2
  · intro J mem
    exact ⟨(geomActive J (mem_filter.mp mem).1).1,(mem_filter.mp mem).2.2⟩
  · intro J mem
    obtain ⟨hin,c,d⟩ := mem_filter.mp mem
    obtain ⟨act,ht⟩ := geomActive J hin
    exact ⟨act,d,ht,c⟩
  · intro γ hγ
    rcases cover γ hγ with fixed | seed | ⟨J,hin,on⟩
    · exact Or.inl fixed
    · exact Or.inr (Or.inl seed)
    · by_cases z : sectionDegree J 0=0
      · have mem : J∈noSeeds := mem_filter.mpr ⟨hin,z⟩
        exact Or.inr (Or.inr (Or.inl (joinCovers_covers mem ((seed_spec J mem).2.2 _ _ on))))
      · by_cases ord : Function.Injective ((Ideal.Quotient.mk J).comp ordinateIncl)
        · have mem : J∈active := mem_filter.mpr ⟨hin,Nat.pos_of_ne_zero z,ord⟩
          by_cases clean : R.Clean J
          · by_cases d : dual J
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨J,mem_filter.mpr ⟨mem,clean,d⟩,on⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨J,mem_filter.mpr ⟨mem,clean,d⟩,on⟩))))
          · exact Or.inl (R.fixed_of_not_clean hγ on clean)
        · have mem : J∈constY := mem_filter.mpr ⟨hin,Nat.pos_of_ne_zero z,ord⟩
          exact Or.inr (Or.inr (Or.inr (Or.inl (mem_biUnion.mpr ⟨J,mem,
            mem_image.mpr ⟨γ,mem_filter.mpr ⟨hγ,on⟩,rfl⟩⟩))))

theorem Initial.rank_ode {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    ∃ E : ODE, ODECaps E (mass ini.rankExit 2) (mass ini.rankExit 1) ∧
      ∀ γ∈R.marks,(∃ J∈ini.rankExit,OnMark R.family J γ) → fixedAt E (R.family.scalar γ)=0 := by
  obtain ⟨E,caps,roots⟩ := P1_7_4.rank_equation ini.rankExit ini.rank_geom le_rfl le_rfl
  refine ⟨E,caps,?_⟩
  rintro γ _ ⟨J,hJ,on⟩
  simpa only [K1_14_2_2.eval_fixed] using RingHom.mem_ker.mp (on (roots J hJ))

end Lower6960.Prefix6969Wide

end
end Merged_R6960MainGeometryIntro

section Merged_R6960MainGeometryProcess

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Lower6960.Prefix6969Wide
open Finset Polynomial
open K1 (K I)
open K1_14 (L Shape Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues evaluated evaluated_shape nodeL)
open K1_14_2 (Ambient toJet)
open K1_14_2_2 (RowCaps Active dual mass mass_mono sectionDegree CutCover weight dot
  emptyCut joinCuts joinCuts_cost sum_dot)
open K1_14_3 (Surface Parent)
open P0_10R.Bridge (surfaceOf parent_of_dual)
open P1_7_4 (Mass massQ massQ_mono pairedCap)
open Far6969RescueGeometry (Model Family OnMark OnSurface word contact_at_mark zero_of_contact)
open HighCore82258_3 (envelope_caps)
open Lower6960.Far6969RescueGeometry (proper_cut)
open scoped Classical BigOperators

def terminalCutoff : ℕ := terminalShape.m*179730-1
def TerminalFits (s : Shape) : Prop :=
  0<s.m ∧ s.B≤terminalShape.B ∧ s.J≤terminalShape.J ∧ s.U≤terminalShape.U
def TerminalPass {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I→L) (J : Ideal Ambient) : Prop :=
  ∀ s, TerminalFits s → ∀ P∈evaluated Crt w s (s.m*179730-1),toJet P∈J

/-- A parent that fails any terminal bank provides a proper row inside
the single envelope used by the geometric cut bill. -/
theorem terminal_failure {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I→L)
    {J : Ideal Ambient} (failed : ¬ TerminalPass Crt w J) :
    ∃ (s : Shape) (P : Jet), 0<s.m ∧ P∈evaluated Crt w s (s.m*179730-1) ∧
      RowCaps P terminalShape ∧ toJet P∉J := by
  classical
  unfold TerminalPass at failed
  push Not at failed
  obtain ⟨s,⟨sm,sb,sj,su⟩,P,inside,proper⟩ := failed
  refine ⟨s,P,sm,inside,?_,proper⟩
  intro j i nz
  obtain ⟨b,v,u⟩ := evaluated_shape Crt w inside j i nz
  exact ⟨b.trans sb,v.trans sj,u.trans su⟩

def SurfacePass {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (w : I→L) (q : Surface) : Prop :=
  ∀ s, TerminalFits s → ∀ P∈evaluated Crt w s (s.m*179730-1),P∈q.asIdeal

theorem SurfacePass.original {h : ℕ} {D : PoleData h} {Crt : CRTLift D} {w : I→L}
    {q : Surface} (pass : SurfacePass Crt w q) :
    ∀ P∈evaluated Crt w terminalShape terminalCutoff,P∈q.asIdeal :=
  pass terminalShape ⟨by decide,le_rfl,le_rfl,le_rfl⟩
def Initial.kept {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (n : ℕ) : Finset (Ideal Ambient) :=
  ini.parents.filter (fun J=>∀ i : Fin 21,0 < i.val → i.val≤n → R.Passes i J)

theorem Initial.kept_zero {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    ini.kept 0=ini.parents := by
  ext J
  constructor
  · exact fun h=>(mem_filter.mp h).1
  · intro h
    apply mem_filter.mpr
    refine ⟨h,fun i pos zero=>?_⟩
    omega

theorem Initial.kept_anti {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    Antitone ini.kept := by
  intro m n le J mem
  obtain ⟨p,pass⟩ := mem_filter.mp mem
  exact mem_filter.mpr ⟨p,fun i hi hm=>pass i hi (hm.trans le)⟩

theorem Initial.kept_geom {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    {n : ℕ} {J : Ideal Ambient} (mem : J∈ini.kept n) :
    Active J ∧ dual J ∧ J.height=2 ∧ R.Clean J :=
  ini.parent_geom J (mem_filter.mp mem).1

def Initial.final {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    Finset (Ideal Ambient) :=
  (ini.kept 20).filter (TerminalPass Crt (word M))

def Initial.live {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (n : ℕ) : Finset (Ideal Ambient) := if n<21 then ini.kept n else ini.final

def Initial.lost {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (n : ℕ) : Finset (Ideal Ambient) := ini.live n \ ini.live (n+1)

theorem Initial.live_zero {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    ini.live 0=ini.parents := by
  rw [Initial.live,ite_eq_left (by decide : 0<21),ini.kept_zero]

theorem Initial.next_sub {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<21) : ini.live (i+1)⊆ini.live i := by
  by_cases hn : i+1<21
  · simp only [Initial.live,ite_eq_left hi,ite_eq_left hn]
    exact ini.kept_anti (Nat.le_succ _)
  · have eq : i=20 := by omega
    subst i
    exact filter_subset _ _

theorem Initial.stage_mass {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (i : Fin 21) (hi : 0 < i.val) {n : ℕ} (step : i.val≤n) (k : Fin 4) :
    massQ (ini.kept n) k≤pairedCap (freeShape i) (movingShape i) (reserve i) true k := by
  have s := free_ode_guard i
  have t := moving_ode_guard i
  apply P1_7_4_2.proof (freeShape i) (movingShape i) (reserve i) true (R.out.free i)
    (R.out.helper^copies i) (reserve_pos hi) (reserve_small i) s.small t.small
    (free_seed_small i) (moving_seed_small i) s.jb t.jb (R.out.free_ne i)
    (pow_ne_zero _ R.out.helper_ne) (R.out.free_caps i) (R.out.moving_caps i)
    (R.out.no_moving i) (R.fixedFree i) (R.fixedMoving i)
  · intro _ J mem
    exact (ini.kept_geom mem).2.1
  · intro J mem
    have geom := ini.kept_geom mem
    have pass := (mem_filter.mp mem).2 i hi step
    have clean := geom.2.2.2 i
    exact ⟨geom.1,pass.2.2,clean.1,clean.2,pass.1,pass.2.1⟩

/-- Every failing parent has a marked cutter with the exact stage envelope.
The terminal failure uses a row of the common full bank. -/
theorem Initial.marked_cutter {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {i : ℕ} {J : Ideal Ambient} (hi : i<21) (mem : J∈ini.lost i) :
    ∃ C : Jet,RowCaps C (cutShape i) ∧ toJet C∉J ∧
      ∀ γ∈R.marks,OnMark R.family J γ → jetAt C (M.label γ) (R.family.scalar γ)=0 := by
  obtain ⟨prev,lost⟩ := mem_sdiff.mp mem
  rw [Initial.live,ite_eq_left hi] at prev
  by_cases hn : i+1<21
  · let j : Fin 21 := ⟨i+1,hn⟩
    have hf : ¬R.Passes j J := by
      intro p
      apply lost
      rw [Initial.live,ite_eq_left hn]
      apply mem_filter.mpr
      refine ⟨(mem_filter.mp prev).1,?_⟩
      intro z hz ht
      by_cases same : z.val=i+1
      · exact (Fin.ext same : z=j) ▸ p
      · exact (mem_filter.mp prev).2 z hz (by omega)
    have geom := ini.kept_geom prev
    obtain ⟨C,cap,proper,zero⟩ := R.failed_cut j geom.1 geom.2.1 hf
    refine ⟨C,?_,proper,zero⟩
    rw [cutShape,dite_eq_left hn]
    exact envelope_caps (s:=stage j) (free_ode_guard j).jb (moving_ode_guard j).jb cap
  · have eq : i=20 := by omega
    subst i
    have hf : ¬ TerminalPass Crt (word M) J := fun p =>
      lost (mem_filter.mpr ⟨prev,p⟩)
    obtain ⟨s,C,sm,inside,cap,proper⟩ := terminal_failure Crt (word M) hf
    refine ⟨C,cap,proper,?_⟩
    intro γ hγ _
    apply zero_of_contact (r:=0)
    exact contact_at_mark R.family Crt noPole
      (fun δ hd=>residues δ (mem_filter.mp hd).1) inside
      (by simpa only [Nat.mul_zero,Nat.add_zero] using Nat.sub_lt (Nat.mul_pos sm (by decide : 0<179730)) (by decide : 0<1)) γ hγ

theorem Initial.cutCover {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ))
    {i : ℕ} (hi : i<21) :
    ∃ C : CutCover,(∀ fee,C.cost fee≤dot (weight (cutShape i) fee) (mass (ini.lost i))) ∧
      ∀ γ∈R.marks,(∃ J∈ini.lost i,OnMark R.family J γ) → γ∈C.direct ∨ ∃ Q∈C.curves,OnMark R.family Q γ := by
  have oneCut (J : Ideal Ambient) (mem : J∈ini.lost i) :
      ∃ C : CutCover,(∀ fee,C.cost fee≤dot (weight (cutShape i) fee) (sectionDegree J)) ∧
        ∀ γ∈R.marks,OnMark R.family J γ → γ∈C.direct ∨ ∃ Q∈C.curves,OnMark R.family Q γ := by
    obtain ⟨P,cap,proper,zero⟩ := ini.marked_cutter noPole residues hi mem
    have prev := (mem_sdiff.mp mem).1
    rw [Initial.live,ite_eq_left hi] at prev
    let sub := R.marks.filter (OnMark R.family J)
    let G : Family M sub :=
      ⟨R.family.scalar,fun γ hγ=>R.family.mark γ (mem_filter.mp hγ).1,
        R.family.distinct.mono (filter_subset _ _)⟩
    obtain ⟨C,cost,cover⟩ := proper_cut G (cutShape i) (cutShape_fit i)
      (ini.kept_geom prev).1 cap proper
      (fun γ hγ=>zero γ (mem_filter.mp hγ).1 (mem_filter.mp hγ).2)
    exact ⟨C,cost,fun γ hγ on=>cover γ (mem_filter.mpr ⟨hγ,on⟩) on⟩
  let C (J : Ideal Ambient) : CutCover :=
    if mem : J∈ini.lost i then Classical.choose (oneCut J mem) else emptyCut
  have spec (J : Ideal Ambient) (mem : J∈ini.lost i) :
      (∀ fee,(C J).cost fee≤dot (weight (cutShape i) fee) (sectionDegree J)) ∧
        ∀ γ∈R.marks,OnMark R.family J γ → γ∈(C J).direct ∨ ∃ Q∈(C J).curves,OnMark R.family Q γ := by
    simpa only [C,dite_eq_left mem] using Classical.choose_spec (oneCut J mem)
  refine ⟨joinCuts (ini.lost i) C,?_,?_⟩
  · intro fee
    exact (joinCuts_cost _ _ _).trans ((sum_le_sum fun J mem => (spec J mem).1 fee).trans_eq (sum_dot _ _))
  · rintro γ hγ ⟨J,mem,on⟩
    rcases (spec J mem).2 γ hγ on with point | ⟨Q,hQ,hmark⟩
    · exact Or.inl (mem_biUnion.mpr ⟨J,mem,point⟩)
    · exact Or.inr ⟨Q,mem_biUnion.mpr ⟨J,mem,hQ⟩,hmark⟩

theorem Initial.retained_or_lost {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    {J : Ideal Ambient} (mem : J∈ini.parents) :
    J∈ini.final ∨ ∃ i<21,J∈ini.lost i := by
  by_cases h : ∃ i<21,J∈ini.lost i
  · exact Or.inr h
  · have alive : ∀ n≤21,J∈ini.live n := by
      intro n hn
      induction n with
      | zero => exact ini.live_zero.symm ▸ mem
      | succ n ih =>
        by_contra absent
        exact h ⟨n,by omega,mem_sdiff.mpr ⟨ih (by omega),absent⟩⟩
    exact Or.inl (by simpa [Initial.live] using alive 21 le_rfl)

theorem Initial.terminal_surfaces_with_origins {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    ∃ S : Finset Surface,(∀ q∈S,Parent q ∧ SurfacePass Crt (word M) q) ∧
      (∀ q∈S,∃ J∈ini.final,q.asIdeal=J.comap K1_14_2.toJet) ∧
      ∀ γ∈R.marks,(∃ J∈ini.final,OnMark R.family J γ) → ∃ q∈S,OnSurface F q γ := by
  let geom (J : ini.final) := ini.kept_geom (mem_filter.mp J.property).1
  let surface (J : ini.final) := surfaceOf J.val (geom J).1.prime
  let S := ini.final.attach.image surface
  refine ⟨S,?_,?_,?_⟩
  · intro q hq
    obtain ⟨J,_,rfl⟩ := mem_image.mp hq
    have hJ := geom J
    exact ⟨parent_of_dual hJ.1 hJ.2.2.1 hJ.2.1,(mem_filter.mp J.property).2⟩
  · intro q hq
    obtain ⟨J,_,rfl⟩:=mem_image.mp hq
    exact ⟨J.val,J.property,rfl⟩
  · rintro γ _ ⟨J,hJ,on⟩
    let q : ini.final := ⟨J,hJ⟩
    refine ⟨surface q,mem_image.mpr ⟨q,mem_attach _ _,rfl⟩,?_⟩
    intro P mem
    rw [←K1_14_2.eval_toJet]
    exact RingHom.mem_ker.mp (on mem)

theorem Initial.terminal_surfaces {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    ∃ S : Finset Surface,(∀ q∈S,Parent q ∧ SurfacePass Crt (word M) q) ∧
      ∀ γ∈R.marks,(∃ J∈ini.final,OnMark R.family J γ) → ∃ q∈S,OnSurface F q γ := by
  obtain ⟨S,geom,_,marks⟩:=ini.terminal_surfaces_with_origins
  exact ⟨S,geom,marks⟩

end Lower6960.Prefix6969Wide

end
end Merged_R6960MainGeometryProcess

section Merged_R6960MainGeometryBills

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 18000

namespace Lower6960.Prefix6969Wide
open Finset Polynomial
open K1 (K)
open K1_14 (Jet atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (Ambient)
open K1_14_2_2 (mass mass_mono weight dot CutCover emptyCut)
open P1_7_4 (Mass massQ massQ_mono dotQ pairedCap weightedBill bill_bound)
open Far6969RescueGeometry (Model Family OnMark label_injective beforeCuts)
open Prefix6969Rates (fixedFee fixed_count)
open scoped Classical BigOperators

def initialMass : Mass := fun k=>initialCap k

private abbrev historyTable := suppliedHistory

def history (i : ℕ) : Mass := historyTable.getD i initialMass

theorem history_zero (k : Fin 4) : history 0 k=initialMass k := by
  fin_cases k <;> decide +kernel

theorem history_step (i : Fin 20) (k : Fin 4) :
    let j : Fin 21 := ⟨i.val+1,by have := i.isLt; omega⟩
    history (i.val+1) k =
      min (history i.val k) (pairedCap (freeShape j) (movingShape j) (reserve j) true k) := by
  fin_cases i <;> fin_cases k <;> decide +kernel

theorem Initial.cap_initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (n : ℕ) (k : Fin 4) : massQ (ini.kept n) k ≤ initialMass k := by
  exact (Nat.cast_le (α:=ℚ)).mpr ((mass_mono
    ((filter_subset _ _).trans subset_union_right) k).trans (ini.fits k))

theorem Initial.cap_kept {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<21) (k : Fin 4) : massQ (ini.kept i) k≤history i k := by
  induction i with
  | zero => rw [history_zero]; exact ini.cap_initial _ _
  | succ i ih =>
    have hl : i<20 := by omega
    have hstep := history_step ⟨i,hl⟩ k
    dsimp only at hstep
    rw [hstep]
    exact le_min ((massQ_mono (ini.kept_anti (Nat.le_succ i)) k).trans (ih (by omega)))
      (ini.stage_mass ⟨i+1,hi⟩ (Nat.succ_pos _) le_rfl k)

theorem Initial.cap_live {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<21) (k : Fin 4) : massQ (ini.live i) k≤history i k := by
  rw [Initial.live,ite_eq_left hi]
  exact ini.cap_kept hi k

theorem Initial.live_initial {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    {i : ℕ} (hi : i<21) (k : Fin 4) : massQ (ini.live i) k ≤ initialMass k := by
  rw [Initial.live,ite_eq_left hi]
  exact ini.cap_initial _ k

def cutWeight (fee : Fin 3) (i : ℕ) : Mass := fun k=>weight (cutShape i) fee k

def seedLimit : ℚ := weightedBill 21 (cutWeight 0) history

def pointLimit : ℚ := weightedBill 21 (cutWeight 2) (fun _=>initialMass)

def initialSeedLimit : ℕ := (K1.p+1)*initialCap 2+initialCap 3

def contentLimit : ℕ := (K1.p+1)*(freeShape 0).U

def fixedLimit : ℕ :=
  ∑ i : Fin 21, (fixedFee (freeShape i).B (freeShape i).J+fixedFee (movingShape i).B (movingShape i).J)

theorem seed_limit_small : seedLimit < (K1.p : ℚ) := by decide +kernel

theorem Initial.ordinary_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    (R.marks.filter (fun γ=>atX (R.family.scalar γ)∈ini.ordinates)).card ≤ initialCap 0 := by
  apply (card_le_card_of_injOn (fun γ=>atX (R.family.scalar γ))
    (fun _ hγ=>(mem_filter.mp hγ).2) ?_).trans ini.ordinate_cap
  intro γ hγ δ hδ eq
  exact R.family.distinct (mem_filter.mp hγ).1 (mem_filter.mp hδ).1
    (K1_14_3.scalar_atX_injective eq)

theorem Initial.seed_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    (R.marks.filter (fun γ=>ini.seed.Covers (M.label γ))).card ≤ initialSeedLimit := by
  have bound := K1_14_3.seed_count
    (T:=R.marks.filter (fun γ=>ini.seed.Covers (M.label γ))) (label_injective M).injOn ini.seed
    (ini.seed_cap.trans_lt (initial_small 2)) (fun _ hγ=>(mem_filter.mp hγ).2)
  exact bound.trans (Nat.add_le_add (Nat.mul_le_mul_left _ ini.seed_cap) ini.seed_points)

theorem Initial.content_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    (R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)).card≤contentLimit := by
  let C : K1_14_3.SeedCover := ⟨ini.content,ini.content_ne,∅⟩
  have bound := K1_14_3.seed_count
    (T:=R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)) (label_injective M).injOn C
    (ini.content_cap.trans_lt (free_seed_small 0)) (fun _ hγ=>Or.inl (mem_filter.mp hγ).2)
  exact (by simpa only [C,card_empty,Nat.add_zero] using bound :
    (R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)).card≤(K1.p+1)*ini.content.totalDegree)
    |>.trans (Nat.mul_le_mul_left _ ini.content_cap)

theorem Rows.fixed_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt) (hi : M.overhead.toNat≤2411) :
    R.fixedMarks.card≤fixedLimit := by
  calc
    _ ≤ ∑ i : Fin 21, (R.fixedMarksOf (R.fixedFree i).equation ∪ R.fixedMarksOf (R.fixedMoving i).equation).card :=
      card_biUnion_le
    _ ≤ _ := sum_le_sum fun i _=>(card_union_le _ _).trans (Nat.add_le_add
      (Prefix6969Rates.fixed_count R.family hi (free_ode_guard i) _ (R.fixedFree i).equation_caps (filter_subset _ _)
        (fun _ hm=>(mem_filter.mp hm).2))
      (Prefix6969Rates.fixed_count R.family hi (moving_ode_guard i) _ (R.fixedMoving i).equation_caps (filter_subset _ _)
        (fun _ hm=>(mem_filter.mp hm).2)))

structure CutBooks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) where
  cover : ℕ→CutCover
  cost : ∀ i<21,∀ fee,(cover i).cost fee ≤ dot (weight (cutShape i) fee) (mass (ini.lost i))
  covers : ∀ i<21,∀ γ∈R.marks,(∃ J∈ini.lost i,OnMark R.family J γ) →
    γ∈(cover i).direct ∨ ∃ Q∈(cover i).curves,OnMark R.family Q γ

theorem Initial.cutBooks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) : Nonempty (CutBooks ini) := by
  have pick (i : ℕ) : ∃ C : CutCover,i<21 →
      (∀ fee,C.cost fee ≤ dot (weight (cutShape i) fee) (mass (ini.lost i))) ∧
      ∀ γ∈R.marks,(∃ J∈ini.lost i,OnMark R.family J γ) → γ∈C.direct ∨ ∃ Q∈C.curves,OnMark R.family Q γ := by
    by_cases hi : i<21
    · obtain ⟨C,cap,cover⟩ := ini.cutCover noPole residues hi
      exact ⟨C,fun _=>⟨cap,cover⟩⟩
    · exact ⟨emptyCut,fun h=>(hi h).elim⟩
  choose C hC using pick
  exact ⟨⟨C,fun i h=>(hC i h).1,fun i h=>(hC i h).2⟩⟩

theorem CutBooks.costQ {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) {i : ℕ} (hi : i<21) (fee : Fin 3) :
    ((C.cover i).cost fee : ℚ)≤dotQ (cutWeight fee i) (massQ (ini.lost i)) := by
  have bound := (Nat.cast_le (α:=ℚ)).mpr (C.cost i hi fee)
  simpa only [cutWeight,dotQ,dot,massQ,Nat.cast_sum,Nat.cast_mul] using bound

theorem CutBooks.seed_bill {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) : (∑ i∈range 21,((C.cover i).cost 0 : ℚ))≤seedLimit :=
  (sum_le_sum fun _ h=>C.costQ (mem_range.mp h) 0).trans
    (bill_bound 21 _ _ ini.live ini.lost (fun _ hi=>ini.next_sub hi) (fun _ _=>subset_rfl)
      (fun _ hi=>ini.cap_live hi))

def CutBooks.pointMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) : Finset K := (range 21).biUnion fun i=>(C.cover i).direct

theorem CutBooks.point_bill {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) : (C.pointMarks.card : ℚ) ≤ pointLimit := by
  calc
    _ ≤ ∑ i∈range 21,((C.cover i).cost 2 : ℚ) := by
      exact_mod_cast (show C.pointMarks.card ≤ ∑ i∈range 21,(C.cover i).direct.card from card_biUnion_le)
    _ ≤ ∑ i∈range 21,dotQ (cutWeight 2 i) (massQ (ini.lost i)) :=
      sum_le_sum fun i h=>C.costQ (mem_range.mp h) 2
    _ ≤ _ := bill_bound 21 _ _ ini.live ini.lost (fun _ hi=>ini.next_sub hi) (fun _ _=>subset_rfl)
      (fun _ hi=>ini.live_initial hi)

private def Initial.jointLive {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    ℕ→Finset (Ideal Ambient)
  | 0 => ini.rankExit∪ini.parents
  | i+1 => ini.live i

private def Initial.jointLost {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) :
    ℕ→Finset (Ideal Ambient)
  | 0 => ini.rankExit
  | i+1 => ini.lost i

/-- The rank exit and the seventeen cut bins spend a single weighted
history, starting from the mass of the initial proper cover. -/
theorem Initial.joint_bill_with_final {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (rank : Mass) (cut : ℕ→Mass) :
    dotQ rank (massQ ini.rankExit) + (∑ i∈range 21,dotQ (cut i) (massQ (ini.lost i))) +
      dotQ (P1_7_4.running (beforeCuts rank cut) 22) (massQ ini.final) ≤
      weightedBill 22 (beforeCuts rank cut) (beforeCuts (initialMass) (history)) := by
  have bill := P1_7_4.bill_bound_with_final 22 (beforeCuts rank cut) (beforeCuts (initialMass) (history))
    ini.jointLive ini.jointLost ?_ ?_ ?_
  · rw [show 22=21+1 by decide,sum_range_succ'] at bill
    have final : ini.jointLive 22 = ini.final := by simp [Initial.jointLive,Initial.live]
    simpa only [beforeCuts,Initial.jointLost,final,add_comm] using bill
  · intro i hi
    cases i with
    | zero => simpa only [Initial.jointLive,ini.live_zero] using
        (subset_union_right : ini.parents⊆ ini.rankExit∪ini.parents)
    | succ i => exact ini.next_sub (by omega)
  · intro i hi
    cases i with
    | zero =>
      intro J mem
      apply mem_sdiff.mpr
      refine ⟨mem_union_left _ mem,?_⟩
      rw [Initial.jointLive,ini.live_zero]
      exact fun h=>(disjoint_left.mp ini.disjoint) mem h
    | succ i => exact subset_rfl
  · intro i hi k
    cases i with
    | zero => exact (Nat.cast_le (α:=ℚ)).mpr (ini.fits k)
    | succ i => exact ini.cap_live (by omega) k


theorem Initial.joint_bill {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R)
    (rank : Mass) (cut : ℕ→Mass) :
    dotQ rank (massQ ini.rankExit) + (∑ i∈range 21,dotQ (cut i) (massQ (ini.lost i))) ≤
      weightedBill 22 (beforeCuts rank cut) (beforeCuts initialMass history) :=
  (le_add_of_nonneg_right (P1_7_4.final_credit_nonneg 22 (beforeCuts rank cut) ini.final)).trans
    (ini.joint_bill_with_final rank cut)

end Lower6960.Prefix6969Wide

end
end Merged_R6960MainGeometryBills

section Merged_R6960MainGeometryInvoice

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

namespace Lower6960.Prefix6969Wide
open Finset
open K1 (p)
open P1_7_4 (Mass dotQ weightedBill)
open Far6969RescueGeometry (beforeCuts)
open Prefix6969Rates (RateOK curveUnit endpointDegree)
open scoped Classical BigOperators

abbrev degreeRates := suppliedDegreeRates
abbrev heightRates := suppliedHeightRates

def lambda : ℚ := ((262144 : ℚ) / 179730) * endpointDegree
def mu : ℚ := ((262144 - endpointDegree : ℕ) : ℚ) / (179730 - endpointDegree : ℕ)
def tau : ℚ := 1 / 2

def degreeRate (i : ℕ) : ℕ := degreeRates.getD i 0

def heightRate (i : ℕ) : ℕ := heightRates.getD i 0

private def heightTerms (a : ℕ) : List ℚ :=
  (List.range 80).map (fun i : ℕ =>
    let g := i+1
    max 0 (1-(a : ℚ)*(g : ℚ)/((p+1 : ℕ) : ℚ))*curveUnit g)

def heightBound (a : ℕ) : ℚ := (heightTerms a).foldr max 0

private theorem le_max_fold {q : ℚ} {terms : List ℚ} (mem : q∈terms) :
    q ≤ terms.foldr max 0 := by
  induction terms with
  | nil => simp at mem
  | cons a rest ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with eq | h
    · exact eq.symm ▸ le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem height_spec (a g : ℕ) (pos : 0<g) (small : g≤80) :
    max 0 (1-(a : ℚ)*g/((p+1 : ℕ) : ℚ))*curveUnit g≤heightBound a := by
  apply le_max_fold
  unfold heightTerms
  apply List.mem_map.mpr
  refine ⟨g-1,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [Nat.sub_add_cancel (by omega : 1≤g)]

private theorem checked_rates (i : Fin 21) :
    ((p+1 : ℕ) : ℚ)/81 ≤ (degreeRate i.val : ℚ) ∧
      min seedLimit (dotQ (cutWeight 0 i.val) (history i.val)) ≤ (degreeRate i.val : ℚ) ∧
      heightBound (degreeRate i.val) ≤ (heightRate i.val : ℚ) := by
  fin_cases i <;> decide +kernel

theorem rate_spec {i : ℕ} (hi : i<21) :
    RateOK (degreeRate i) (heightRate i) ∧
      min seedLimit (dotQ (cutWeight 0 i) (history i)) ≤ degreeRate i := by
  obtain ⟨base,degree,height⟩ := checked_rates ⟨i,hi⟩
  exact ⟨⟨base,Nat.cast_nonneg _,fun g hp hg=>(height_spec _ g hp hg).trans height⟩,degree⟩

def rankB : ℕ := initialCap 2+2

def rankJ : ℕ := initialCap 1+1

def pivot : ℚ := min ((3/5 : ℚ) * rankJ) (tau*rankB)

def rankWeight : Mass :=
  ![0,4*lambda*rankB*tau+mu-4*lambda*pivot,4*lambda*rankJ*(1-tau)+rankB,0]

def rankRound : ℚ := rankWeight 1+2*rankWeight 2+2*lambda*pivot^2+1

def lossWeight (i : ℕ) : Mass :=
  fun k=>(degreeRate i : ℚ)*cutWeight 0 i k+(heightRate i : ℚ)*cutWeight 1 i k

def lossLimit : ℚ :=
  weightedBill 22 (beforeCuts rankWeight lossWeight) (beforeCuts initialMass history)+seedLimit+rankRound

def mainFee : ℕ := lossLimit.ceil.toNat+pointLimit.ceil.toNat+initialSeedLimit+initialCap 0+
  fixedLimit+contentLimit

theorem main_fee_exact : mainFee = prefixCap := by decide +kernel

theorem retained_credit_guard (k : Fin 4) :
    (retainedCredit k : ℚ) ≤ P1_7_4.running (beforeCuts rankWeight lossWeight) 22 k := by
  fin_cases k <;> decide +kernel

theorem rank_guard : rankB<p ∧ 0≤rankWeight 1 ∧ 0≤rankWeight 2 := by decide +kernel

end Lower6960.Prefix6969Wide

end
end Merged_R6960MainGeometryInvoice
end Z6969Source0602

-- Source: Research6969.PrefixWide
section Z6969Source0603
set_option autoImplicit true
set_option Elab.async false

section Merged_R6960MainGeometryFee
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Lower6960.Prefix6969Wide
open Finset Polynomial
open K1 (K p)
open K1_14 (Jet jetAt atX graphEval)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2 (Ambient ODE)
open K1_14_2_2 (mass mass_mono ODECaps)
open K1_14_3 (Surface Parent)
open P1_7_4 (ODEGuard Mass massQ dotQ dotQ_mono_mass massQ_mono dotQ_scale_add)
open HighCore82268JointRank (fixed_fee_linear)
open Far6969RescueGeometry (Model Family OnMark OnSurface word beforeCuts)
open Prefix6969Rates (curveMarks mem_curveMarks curve_tariff rated_curve_count fixedFee fixed_count
  persistentTotal persistentTop siteRatio density endpointDegree)
open P1_7_4_3 (mix)
open scoped Classical BigOperators
theorem fixedFee_eq (B J : ℕ) :
    fixedFee B J = (mix B J (mu+2*lambda*(B-1 : ℕ))
      (min (mu+2*lambda*(B-1 : ℕ)) (lambda*(2*J-1 : ℕ)))).ceil.toNat+B^2 := by
  have he : 2*density*(endpointDegree : ℚ)=2*lambda := by unfold lambda density; ring
  have hl : density*(endpointDegree : ℚ)=lambda := rfl
  have hm : siteRatio endpointDegree=mu := rfl
  unfold fixedFee persistentTop persistentTotal
  rw [he,hl,hm]
def Initial.rankMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>∃ J∈ini.rankExit,OnMark R.family J γ)
theorem Initial.rank_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) (hi : M.overhead.toNat≤2411) :
    (ini.rankMarks.card : ℚ)≤dotQ rankWeight (massQ ini.rankExit)+rankRound := by
  let S := ini.rankExit
  let B := max 2 (mass S 2)
  let J := max 1 (min (mass S 1) B)
  obtain ⟨E,caps,roots⟩ := ini.rank_ode
  have mass_cap (k : Fin 4) : mass S k ≤ initialCap k :=
    (mass_mono (subset_union_left : S⊆ini.rankExit∪ini.parents) k).trans (ini.fits k)
  have hBm : B≤mass S 2+2 := max_le (by omega) (by omega)
  have hJm : J≤mass S 1+1 := max_le (by omega) ((min_le_left _ _).trans (by omega))
  have hB : B≤rankB := hBm.trans (Nat.add_le_add_right (mass_cap 2) 2)
  have hJ : J≤rankJ := hJm.trans (Nat.add_le_add_right (mass_cap 1) 1)
  have hB2 : 2≤B := le_max_left _ _
  have hJ1 : 1≤J := le_max_left _ _
  have hJB : J≤B := max_le (by omega) (min_le_right _ _)
  have degree : E.natDegree≤B := by
    have top : E.coeff E.natDegree ≠ 0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr caps.1
    have hn : (E.coeff E.natDegree).coeff (E.coeff E.natDegree).natDegree≠0 := by
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr top
    exact (Nat.le_add_left _ _).trans ((caps.2.2 _ _ hn).trans (le_max_right _ _))
  have ocaps : ODECaps E B J := ⟨caps.1,(le_min caps.2.1 degree).trans (le_max_right _ _),
    fun j i hz => (caps.2.2 j i hz).trans (le_max_right _ _)⟩
  obtain ⟨small,cJ,cB⟩ := rank_guard
  have guard : ODEGuard B J := ⟨hB2,hJ1,hJB,hB.trans_lt small⟩
  have count : ini.rankMarks.card≤fixedFee B J :=
    Prefix6969Rates.fixed_count R.family hi guard E ocaps (filter_subset _ _)
      (fun γ mem => roots γ (mem_filter.mp mem).1 (mem_filter.mp mem).2)
  have lin := fixed_fee_linear lambda mu tau pivot (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hJB hB hJ
  have fee : (fixedFee B J : ℚ) ≤
      rankWeight 1 * J + rankWeight 2 * B + 2*lambda*pivot^2+1 := by
    rw [fixedFee_eq]
    exact lin
  have hJq : (J : ℚ)≤(mass S 1 : ℚ)+1 := by exact_mod_cast hJm
  have hBq : (B : ℚ)≤(mass S 2 : ℚ)+2 := by exact_mod_cast hBm
  have hjfee := mul_le_mul_of_nonneg_left hJq cJ
  have hbfee := mul_le_mul_of_nonneg_left hBq cB
  have hdot : dotQ rankWeight (massQ ini.rankExit) =
      rankWeight 1 * (mass S 1 : ℚ)+rankWeight 2 * (mass S 2 : ℚ) := by
    simp [dotQ,rankWeight,massQ,Fin.sum_univ_succ,S]
  refine (Nat.cast_le.mpr count).trans (fee.trans ?_)
  rw [hdot,rankRound]
  linarith only [hjfee,hbfee]
private theorem card_round {a : ℕ} {q : ℚ} (bound : (a : ℚ)≤q) : a≤q.ceil.toNat := by
  have ceil_cast : (q.ceil : ℚ) ≤ (q.ceil.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat q.ceil
  exact_mod_cast bound.trans (Rat.le_ceil.trans ceil_cast)
theorem CutBooks.curve_bin_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) (hiM : M.overhead.toNat≤2411) {i : ℕ} (hi : i<21) :
    ((curveMarks R.family (C.cover i)).card : ℚ)≤
      dotQ (lossWeight i) (massQ (ini.lost i))+((C.cover i).cost 0 : ℚ) := by
  have global : ((C.cover i).cost 0 : ℚ)≤seedLimit :=
    (single_le_sum (fun j _=>Nat.cast_nonneg (α:=ℚ) ((C.cover j).cost 0))
      (mem_range.mpr hi)).trans C.seed_bill
  have localCap : ((C.cover i).cost 0 : ℚ)≤ dotQ (cutWeight 0 i) (history i) :=
    (C.costQ hi 0).trans (dotQ_mono_mass (fun _=>Nat.cast_nonneg _)
      (fun k=>(massQ_mono sdiff_subset k).trans (ini.cap_live hi k)))
  have prime : (C.cover i).cost 0 < p := by exact_mod_cast global.trans_lt seed_limit_small
  obtain ⟨ok,degree⟩ := rate_spec hi
  have count := rated_curve_count R.family (curve_tariff R.family hiM) ok (C.cover i)
    global ((min_le_min le_rfl localCap).trans degree) prime
  calc
    _ ≤ (degreeRate i : ℚ)*((C.cover i).cost 0 : ℚ) +
          (heightRate i : ℚ)*((C.cover i).cost 1 : ℚ)+((C.cover i).cost 0 : ℚ) := count
    _ ≤ (degreeRate i : ℚ)*dotQ (cutWeight 0 i) (massQ (ini.lost i)) +
          (heightRate i : ℚ)*dotQ (cutWeight 1 i) (massQ (ini.lost i)) +
          ((C.cover i).cost 0 : ℚ) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (C.costQ hi 0) (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (C.costQ hi 1) (Nat.cast_nonneg _))) le_rfl
    _ = _ := by rw [dotQ_scale_add]; rfl
def CutBooks.lossMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R} (C : CutBooks ini) :
    Finset K := ini.rankMarks ∪ (range 21).biUnion (fun i=>curveMarks R.family (C.cover i))
/-- The retained weight is charged on every component of the terminal parent mass. -/
def retainedCharge (S : Finset (Ideal Ambient)) : ℕ :=
  ∑ k : Fin 4, retainedCredit k * mass S k

theorem retainedCharge_cast_le (S : Finset (Ideal Ambient)) :
    (retainedCharge S : ℚ) ≤
      dotQ (P1_7_4.running (beforeCuts rankWeight lossWeight) 22) (massQ S) := by
  unfold retainedCharge dotQ massQ
  push_cast
  exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_right
    (retained_credit_guard k) (Nat.cast_nonneg _))

theorem CutBooks.loss_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) (hi : M.overhead.toNat≤2411) : C.lossMarks.card + retainedCharge ini.final ≤ lossLimit.ceil.toNat := by
  apply card_round
  have cum : (C.lossMarks.card : ℚ) ≤ (ini.rankMarks.card : ℚ) +
      ∑ i∈range 21,((curveMarks R.family (C.cover i)).card : ℚ) := by
    exact_mod_cast (show C.lossMarks.card ≤ ini.rankMarks.card +
      ∑ i∈range 21,(curveMarks R.family (C.cover i)).card from
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have sum_cuts := sum_le_sum (fun _ mem=>C.curve_bin_count hi (mem_range.mp mem))
    (s:=range 21)
  rw [sum_add_distrib] at sum_cuts
  have both := add_le_add (ini.rank_count hi) sum_cuts
  have joint := ini.joint_bill_with_final rankWeight lossWeight
  have seed := C.seed_bill
  have total := cum.trans both
  have retained := retainedCharge_cast_le ini.final
  push_cast
  unfold lossLimit
  linarith only [total, joint, seed, retained]
def Initial.seedMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>ini.seed.Covers (M.label γ))
def Initial.ordinateMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>atX (R.family.scalar γ)∈ini.ordinates)
def Initial.contentMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} (ini : Initial R) : Finset K :=
  R.marks.filter (fun γ=>graphEval (M.label γ) ini.content=0)
def CutBooks.paid {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) : Finset K :=
  (C.lossMarks ∪ C.pointMarks) ∪ (ini.seedMarks ∪ ini.ordinateMarks) ∪ (R.fixedMarks ∪ ini.contentMarks)
theorem CutBooks.paid_count {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} {R : Rows F Crt} {ini : Initial R}
    (C : CutBooks ini) (hi : M.overhead.toNat≤2411) : C.paid.card + retainedCharge ini.final ≤ mainFee := by
  have combined := card_union_le
    ((C.lossMarks ∪ C.pointMarks) ∪ (ini.seedMarks ∪ ini.ordinateMarks)) (R.fixedMarks ∪ ini.contentMarks)
  have left := card_union_le (C.lossMarks ∪ C.pointMarks) (ini.seedMarks ∪ ini.ordinateMarks)
  have cuts := card_union_le C.lossMarks C.pointMarks
  have low := card_union_le ini.seedMarks ini.ordinateMarks
  have fixed := card_union_le R.fixedMarks ini.contentMarks
  have loss := C.loss_count hi
  have points := card_round C.point_bill
  have seeds : ini.seedMarks.card ≤ initialSeedLimit := ini.seed_count
  have ordinates : ini.ordinateMarks.card ≤ initialCap 0 := ini.ordinary_count
  have content : ini.contentMarks.card ≤ contentLimit := ini.content_count
  have fixedCard := R.fixed_count hi
  unfold mainFee CutBooks.paid
  omega
theorem Rows.main_prefix {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {D : PoleData M.overhead.toNat} {Crt : CRTLift D} (R : Rows F Crt)
    (hi : M.overhead.toNat≤2411) (noPole : ∀ j i,(D.block j).eval (nodeL i)≠0)
    (residues : ∀ γ∈Γ,MarkResidues D (M.label γ) (F.scalar γ)) :
    ∃ (ini : Initial R) (C : CutBooks ini) (S : Finset Surface),
      C.paid.card + retainedCharge ini.final ≤ prefixCap ∧
      (∀ k, massQ ini.final k ≤ history 20 k) ∧
      (∀ q∈S, Parent q ∧ SurfacePass Crt (word M) q) ∧
      (∀ q∈S, ∃ J∈ini.final, q.asIdeal = J.comap K1_14_2.toJet) ∧
      ∀ γ∈R.marks, γ∈C.paid ∨ ∃ q∈S, OnSurface F q γ := by
  obtain ⟨ini⟩ := R.initial_cover
  obtain ⟨C⟩ := ini.cutBooks noPole residues
  obtain ⟨S, geom, origin, surface⟩ := ini.terminal_surfaces_with_origins
  refine ⟨ini, C, S, main_fee_exact ▸ C.paid_count hi, ?_, geom, origin, ?_⟩
  intro k
  exact (massQ_mono (filter_subset _ _) k).trans (ini.cap_kept (by decide) k)
  intro γ hγ
  rcases ini.covers γ hγ with fixed | content | seed | ord | rank | ⟨J,mem,on⟩
  · exact Or.inl (mem_union_right _ (mem_union_left _ fixed))
  · exact Or.inl (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hγ,content⟩)))
  · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hγ,seed⟩))))
  · exact Or.inl (mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hγ,ord⟩))))
  · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_union_left _ (mem_filter.mpr ⟨hγ,rank⟩)))))
  · rcases ini.retained_or_lost mem with final | ⟨i,hi,lost⟩
    · exact Or.inr (surface γ hγ ⟨J,final,on⟩)
    · rcases C.covers i hi γ hγ ⟨J,lost,on⟩ with point | ⟨Q,hQ,hmark⟩
      · have mark : γ∈C.pointMarks := mem_biUnion.mpr ⟨i,mem_range.mpr hi,point⟩
        exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_right _ mark)))
      · have mark : γ∈(range 21).biUnion (fun i=>curveMarks R.family (C.cover i)) :=
          mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_curveMarks (F:=R.family) hγ hQ hmark⟩
        exact Or.inl (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ mark))))
/-- Construct the actual wide prefix from the model's CRT data and the verified banks. -/
theorem main_prefix {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (lo : 2314 ≤ M.overhead.toNat) (hi : M.overhead.toNat ≤ 2411)
    (noPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (residues : ∀ γ∈Γ, MarkResidues D (M.label γ) (F.scalar γ)) :
    ∃ (R : Rows F Crt) (ini : Initial R) (C : CutBooks ini) (S : Finset Surface),
      C.paid.card + retainedCharge ini.final ≤ prefixCap ∧
      (∀ k, massQ ini.final k ≤ history 20 k) ∧
      (∀ q∈S, Parent q ∧ SurfacePass Crt (word M) q) ∧
      (∀ q∈S, ∃ J∈ini.final, q.asIdeal = J.comap K1_14_2.toJet) ∧
      ∀ γ∈R.marks, γ∈C.paid ∨ ∃ q∈S, OnSurface F q γ := by
  obtain ⟨R⟩ := rows F Crt lo hi noPole residues
  obtain ⟨ini, C, S, paid, massCap, regular, origins, covered⟩ :=
    R.main_prefix hi noPole residues
  exact ⟨R, ini, C, S, paid, massCap, regular, origins, covered⟩

end Lower6960.Prefix6969Wide

end
end Merged_R6960MainGeometryFee
end Z6969Source0603

-- Source: Research6969.PrefixMiddleRates
section Z6969Source0604
set_option autoImplicit true
set_option Elab.async false

section Merged_R6960RescueGeometryTariffs

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Lower6960.Prefix6969MiddleRates
open Far6969RescueGeometry (Model Family label_injective OnMark)
open Finset Polynomial ProximityPrize.Benchmark
open P1 (K I node p)
open K1_14 (Shape FX Seeds)
open K1_14_2 (ODE fixedAt RootSeedSection SeedField)
open K1_14_2_2 (ODECaps)
open K1_14_2_4 (taylorPower ordinateBound)
open P1_7_3 (persistentNodes hits_persistent section_bounds regular_chart persistent_taylor)
open P1_7_4 (ODEGuard)
open P1_7_4_3 (mix mix_eq cast_mixed short_cut)
open K1_13 (Geom Row extend embed)
open K1_13_5 (RegularAt)
open K1_13_5_3
open K1_14_2_5 (clear_equation factor_cover)
open K1_14_3_6 (power totalCap topCap)
open scoped Classical BigOperators

private abbrev agreement : ℕ := 179730
private abbrev blockLength : ℕ := 262144
abbrev endpointDegree : ℕ := 133628

structure FixedWord (w : I → K) (U : Finset K) (s : K → (Polynomial K)) (d : ℕ) : Prop where
  distinct : Set.InjOn s (U : Set K)
  degree : ∀ γ ∈ U, (s γ).natDegree ≤ d
  hits : ∀ γ ∈ U, ∃ B : Finset I, agreement ≤ B.card ∧ ∀ i ∈ B, (s γ).eval (node i) = w i
theorem persistent_card_le {w U s d} (hw : FixedWord w U s d) (hU : 1 < U.card) :
    (persistentNodes w U s).card ≤ d := by
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hU
  let P := s a - s b
  have hp : P ≠ 0 := sub_ne_zero.mpr fun eq => hab (hw.distinct ha hb eq)
  refine (FrobeniusLocator.Strata.root_nodes_card_le node IRSProfile.domain.injective P hp _ ?_).trans
    ((natDegree_sub_le _ _).trans (max_le (hw.degree a ha) (hw.degree b hb)))
  intro i hi
  change ((s a) - (s b)).eval (node i) = 0
  rw [Polynomial.eval_sub, hits_persistent ha hi, hits_persistent hb hi, sub_self]
theorem section_incidence {w U s d} (hw : FixedWord w U s d) (D : ℕ)
    (hsection : ∀ i : I, (∃ γ ∈ U, (s γ).eval (node i) ≠ w i) →
      (U.filter fun γ => (s γ).eval (node i) = w i).card ≤ D) :
    (agreement - (persistentNodes w U s).card) * U.card ≤
      (blockLength - (persistentNodes w U s).card) * D := by
  classical
  let sites := persistentNodes w U s
  let nodes : Finset I := univ \ sites
  let hits (γ : K) := nodes.filter fun i => (s γ).eval (node i) = w i
  let occ (i : I) := U.filter fun γ => (s γ).eval (node i) = w i
  have hhit (γ : K) (hγ : γ ∈ U) : agreement - sites.card ≤ (hits γ).card := by
    obtain ⟨B, hB, hvals⟩ := hw.hits γ hγ
    let good : Finset I := univ.filter fun i => (s γ).eval (node i) = w i
    have hgood : agreement ≤ good.card :=
      hB.trans (card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, hvals i hi⟩)
    have hZG : sites ⊆ good := fun i hi => mem_filter.mpr ⟨mem_univ _, hits_persistent hγ hi⟩
    have heq : hits γ = good \ sites := by
      ext i
      simp only [hits, nodes, good, mem_filter, mem_sdiff, mem_univ, true_and]
      exact and_comm
    rw [heq, card_sdiff_of_subset hZG]
    exact Nat.sub_le_sub_right hgood _
  have hnodes : nodes.card = blockLength - sites.card := by
    rw [card_sdiff_of_subset (subset_univ sites), card_univ, IRSProfile.card_index]
  calc
    _ = ∑ γ ∈ U, (agreement - sites.card) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ γ ∈ U, (hits γ).card := sum_le_sum hhit
    _ = ∑ i ∈ nodes, (occ i).card := by simp only [hits, occ, card_filter]; rw [sum_comm]
    _ ≤ ∑ _i ∈ nodes, D := by
      apply sum_le_sum
      intro i hi
      apply hsection i
      by_contra! h
      exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _, h⟩)
    _ = _ := by rw [sum_const, smul_eq_mul, hnodes]
private def rho (s : ℕ) : ℚ :=
  ((blockLength - s : ℕ) : ℚ) / ((agreement - s : ℕ) : ℚ)
abbrev density : ℚ := (blockLength : ℚ) / agreement
private theorem weights {s d : ℕ} (hs : s ≤ d) (hd : d < agreement)
    (haux : rho d ≤ density * d) :
    rho s ≤ rho d ∧ rho s * (max 1 (d-s) : ℕ) ≤ density * d := by
  have hAN : agreement ≤ blockLength := by decide
  have hsA := hs.trans_lt hd
  have hdN := hd.le.trans hAN
  have hsN := hs.trans hdN
  have hAs : (0 : ℚ) < (agreement : ℚ) - s := sub_pos.mpr (by exact_mod_cast hsA)
  have hAd : (0 : ℚ) < (agreement : ℚ) - d := sub_pos.mpr (by exact_mod_cast hd)
  have hmain : rho s ≤ rho d := by
    unfold rho
    rw [Nat.cast_sub hsN, Nat.cast_sub hsA.le, Nat.cast_sub hdN, Nat.cast_sub hd.le]
    apply (div_le_div_iff₀ hAs hAd).mpr
    have h := mul_nonneg (sub_nonneg.mpr (show (s : ℚ) ≤ d by exact_mod_cast hs))
      (sub_nonneg.mpr (show (agreement : ℚ) ≤ blockLength by exact_mod_cast hAN))
    nlinarith only [h]
  refine ⟨hmain, ?_⟩
  by_cases heq : s = d
  · subst s
    simpa using haux
  have hpos : 1 ≤ d - s := by omega
  rw [max_eq_right hpos]
  have hden : (0 : ℚ) < (agreement : ℚ) := by exact_mod_cast (by decide : 0 < agreement)
  have hfrac : ((d-s : ℕ) : ℚ) / ((agreement-s : ℕ) : ℚ) ≤ (d : ℚ) / agreement := by
    rw [Nat.cast_sub hs, Nat.cast_sub hsA.le]
    apply (div_le_div_iff₀ hAs hden).mpr
    have h := mul_nonneg (Nat.cast_nonneg s : (0 : ℚ) ≤ s) hAd.le
    nlinarith only [h]
  calc
    _ = ((blockLength-s : ℕ) : ℚ) * (((d-s : ℕ) : ℚ) / ((agreement-s : ℕ) : ℚ)) := by
      unfold rho
      ring
    _ ≤ (blockLength : ℚ) * ((d : ℚ) / agreement) :=
      mul_le_mul (by exact_mod_cast Nat.sub_le blockLength s) hfrac (by positivity) (by positivity)
    _ = density * d := by ring
private theorem rho_at_endpoint {d : ℕ} (hl : 131071 ≤ d) (hh : d ≤ 133628) :
    rho d ≤ density * d := by
  have hdA : d < agreement := hh.trans_lt (by decide)
  have hdN : d ≤ blockLength := hh.trans (by decide)
  have hrho : rho d ≤ 17 := by
    unfold rho
    have hp : (0 : ℚ) < ((agreement - d : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt hdA
    apply (div_le_iff₀ hp).mpr
    rw [Nat.cast_sub hdN, Nat.cast_sub hdA.le]
    change (262144 : ℚ) - d ≤ 17 * ((179730 : ℚ) - d)
    have hQ : (d : ℚ) ≤ 133628 := by exact_mod_cast hh
    linarith only [hQ]
  have hDensity : 1 ≤ density := by
    apply (le_div_iff₀ (show (0 : ℚ) < (agreement : ℚ) by positivity)).mpr
    rw [one_mul]
    exact_mod_cast (by decide : agreement ≤ blockLength)
  exact hrho.trans (calc
    (17 : ℚ) ≤ (d : ℚ) := by exact_mod_cast (show 17 ≤ d by omega)
    _ = 1 * (d : ℚ) := (one_mul _).symm
    _ ≤ density * d := mul_le_mul_of_nonneg_right hDensity (Nat.cast_nonneg _))
private theorem taylorPower_cast {g : ℕ} (hg : 0 < g) :
    (taylorPower g : ℚ) = 2 * (g : ℚ) - 1 := by
  unfold taylorPower
  rw [Nat.cast_sub (by omega)]
  push_cast
  rfl
private theorem regular_count {n g H d : ℕ} {U : Finset K} {s : K → Polynomial K} {w}
    (A : K1_14_2_4.RegularChart U s g H n) (hw : FixedWord w U s d)
    (hg : 0 < g) (hl : 131071 ≤ d) (hh : d ≤ 133628) :
    (U.card : ℚ) ≤ (2 * density * d * (taylorPower g : ℚ) + rho d) * H + 1 := by
  have hbound : 0 ≤ (2 * density * d * (taylorPower g : ℚ) + rho d) * (H : ℚ) := by
    unfold rho
    positivity
  by_cases hc : U.card ≤ 1
  · have h : (U.card : ℚ) ≤ 1 := by exact_mod_cast hc
    linarith only [h, hbound]
  let sites := persistentNodes w U s
  let t := max 1 (d-sites.card)
  have hd : d < agreement := hh.trans_lt (by decide)
  have hs : sites.card ≤ d := persistent_card_le hw (by omega)
  have ht : 0 < t := (by decide : 0 < 1).trans_le (le_max_left _ _)
  have htp : t < p := (max_le (by omega : 1 ≤ d) (Nat.sub_le _ _)).trans_lt
    (hh.trans_lt (by decide))
  have hdt : d ≤ sites.card + t := by
    have h := le_max_right 1 (d-sites.card)
    omega
  obtain ⟨C, hreconstruct⟩ := persistent_taylor sites w hdt htp hg A.equation A.equation_degree
  let D := taylorPower t * (g * H) + ordinateBound t g * H
  have hsection := section_bounds (w := w) A ht hw.distinct C fun γ hγ =>
    hreconstruct _ _ (hw.degree γ hγ) (fun _ hi => hits_persistent hγ hi) (A.root γ hγ) (A.simple γ hγ)
  have hinc : ((agreement - sites.card : ℕ) : ℚ) * U.card ≤ ((blockLength - sites.card : ℕ) : ℚ) * D := by
    exact_mod_cast section_incidence hw D hsection
  have hden : (0 : ℚ) < ((agreement - sites.card : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt (hs.trans_lt hd)
  have hcard : (U.card : ℚ) ≤ rho sites.card * (D : ℚ) := by
    rw [rho, div_mul_eq_mul_div]
    apply (le_div_iff₀ hden).mpr
    calc
      _ = ((agreement - sites.card : ℕ) : ℚ) * U.card := mul_comm _ _
      _ ≤ _ := hinc
  obtain ⟨hρ, hρt⟩ := weights hs hd (rho_at_endpoint hl hh)
  have hρb : rho sites.card * (taylorPower t : ℚ) ≤ 2 * density * d := by
    have hb : (taylorPower t : ℚ) ≤ 2 * (t : ℚ) := by
      exact_mod_cast (Nat.sub_le (2*t) 1 : taylorPower t ≤ 2*t)
    have hρ0 : 0 ≤ rho sites.card := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h := mul_le_mul_of_nonneg_left hb hρ0
    nlinarith only [h, hρt]
  have hsum : g + (g - 1) = taylorPower g := by unfold taylorPower; omega
  have hD : D = (taylorPower t * taylorPower g + 1) * H := by
    rw [← hsum]
    dsimp [D, ordinateBound]
    ring
  refine hcard.trans (le_add_of_le_of_nonneg ?_ zero_le_one)
  calc
    _ = (rho sites.card * (taylorPower t : ℚ) * (taylorPower g : ℚ) + rho sites.card) * H := by
      rw [hD]
      push_cast
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_right hρb (Nat.cast_nonneg _)) hρ) (Nat.cast_nonneg _)

/-- Degree and agreement at the new upper height, for an arbitrary set
of marks from the actual anchored family. -/
theorem fixed_word {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (hi : M.overhead.toNat≤2557) {T : Finset K} (hT : T⊆Γ) :
    FixedWord M.word T F.scalar endpointDegree where
  distinct := F.distinct.mono hT
  degree := by
    intro γ hγ
    rcases (F.mark γ (hT hγ)).scalar_degree with zero | bound
    · simp [zero]
    · change ((F.scalar γ).natDegree : ℤ)≤131071+M.overhead at bound
      change (F.scalar γ).natDegree≤133628
      omega
  hits := by
    intro γ hγ
    let A := F.mark γ (hT hγ)
    exact ⟨A.bad.support,A.bad.agreement,A.scalar_hits⟩

def curveUnit (g : ℕ) : ℚ :=
  (2*(g : ℚ)-1)*(1+2*density*endpointDegree)+rho endpointDegree

def CurveTariff {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ) : Prop :=
  ∀ T⊆Γ,∀ J g H,0<g → g≤80 →
    K1_14_2.SmallRootCurve J g H →
    Module.finrank SeedField (RootSeedSection J)<p →
    (∀ γ∈T,K1_14_2.OnRoot J (M.label γ) (F.scalar γ)) →
    (T.card : ℚ)≤curveUnit g*H+g

theorem curve_tariff {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (hi : M.overhead.toNat≤2557) : CurveTariff F := by
  intro T hT J g H hg hgLimit hcurve _ hmarks
  obtain ⟨U,hU,hexc,n,⟨A⟩⟩ := regular_chart T M.label F.scalar J g H hg
    (hgLimit.trans_lt (by decide)) hcurve (label_injective M).injOn hmarks
  have hregular := regular_count A (fixed_word F hi (hU.trans hT)) hg (by decide) (by decide)
  have hgQ : (1 : ℚ)≤g := by exact_mod_cast hg
  have hexcQ : ((T \ U).card : ℚ)≤(taylorPower g : ℚ)*H := by exact_mod_cast hexc
  calc
    (T.card : ℚ) = ((T \ U).card : ℚ)+(U.card : ℚ) := by
      exact_mod_cast (card_sdiff_add_card_eq_card hU).symm
    _ ≤ (taylorPower g : ℚ)*H + ((2*density*endpointDegree*(taylorPower g : ℚ)+rho endpointDegree)*H+1) :=
      add_le_add hexcQ hregular
    _ ≤ (taylorPower g : ℚ)*H + ((2*density*endpointDegree*(taylorPower g : ℚ)+rho endpointDegree)*H+g) :=
      add_le_add le_rfl (add_le_add le_rfl hgQ)
    _ = curveUnit g*H+g := by rw [taylorPower_cast hg]; unfold curveUnit; ring

theorem section_bound {w : I → K} {T : Finset K} {s : K → (Polynomial K)} {d a v : ℕ}
    (hw : FixedWord w T s d) (f : Row 2) (hf : Irreducible f) (hfpos : 0 < f.degreeOf 1)
    (hreg : ∀ γ ∈ T, RegularAt 1 f (extend (s γ))) (ha : 0 < a) (hv : 0 < v)
    (i : I) (hmiss : ∃ γ ∈ T, (s γ).eval (node i) ≠ w i)
    (cut : MvPolynomial (Fin 2) CenterField)
    (hcut : cut ∈ MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1 a v)
    (heval : ∀ γ ∈ T, MvPolynomial.aeval (marked (extend (s γ))) cut = 0 ↔
      (s γ).eval (node i) = w i) :
    (T.filter fun γ => (s γ).eval (node i) = w i).card ≤
      MvPolynomial.cappedDegreeMixedVolume f.totalDegree (f.degreeOf 1) a v := by
  classical
  let x (γ : K) := marked (extend (s γ))
  have hx : Set.InjOn x (T : Set K) := fun _ ha _ hb heq =>
    hw.distinct ha hb (Polynomial.map_injective _ embed.injective (marked_injective heq))
  have hroot (γ : K) (hγ : γ ∈ T) : MvPolynomial.aeval (x γ) (plane f) = 0 := by
    dsimp only [x]
    rw [aeval_plane, (hreg γ hγ).1, map_zero]
  have hproper : cut ∉ Ideal.span {plane f} := by
    obtain ⟨η, hη, hbad⟩ := hmiss
    intro hmem
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    exact hbad ((heval η hη).mp (by rw [hq, map_mul, hroot η hη, zero_mul]))
  let hits := T.filter fun γ => (s γ).eval (node i) = w i
  have hplane : plane f ∈ MvPolynomial.restrictCappedDegree (Fin 2) CenterField 1
      f.totalDegree (f.degreeOf 1) := by
    intro m hm
    have hm' := MvPolynomial.support_map_subset toCenter f hm
    exact ⟨MvPolynomial.le_totalDegree hm', MvPolynomial.monomial_le_degreeOf 1 hm'⟩
  have hc := capped_cut_card ha hv (plane_ne_zero hf.ne_zero) (plane_prime hf hfpos)
    hplane hcut hproper (hits.image x) (by
      intro z hz
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hγT, hγi⟩ := Finset.mem_filter.mp hγ
      exact ⟨hroot γ hγT, (heval γ hγT).mpr hγi⟩)
  rwa [Finset.card_image_of_injOn (hx.mono (Finset.filter_subset _ _))] at hc

theorem fixed_bound {w T s d B J} (hw : FixedWord w T s d) (guard : ODEGuard B J)
    (G : ODE) (hG : ODECaps G B J) (hroot : ∀ γ ∈ T, fixedAt G (s γ) = 0)
    (a v : ℚ) (hv : 0 ≤ v) (hva : v ≤ a)
    (count : ∀ U ⊆ T, ∀ f : Row 2, Irreducible f → 0 < f.degreeOf 1 →
      f.totalDegree ≤ B → f.degreeOf 1 ≤ J →
      (∀ γ ∈ U, RegularAt 1 f (extend (s γ))) →
      (U.card : ℚ) ≤ mix f.totalDegree (f.degreeOf 1) a v + 1) :
    (T.card : ℚ) ≤ mix B J a v + (B^2 : ℕ) := by
  classical
  obtain ⟨q, hq, hb, hj, hsolve⟩ := clear_equation G hG.1 hG.2.1 hG.2.2
  obtain ⟨A, R, hA, hAb, hAj, hR, hRd, hcover⟩ :=
    factor_cover q hq guard.bmin guard.small hb hj
  let ordinary := T.filter fun γ => R.eval (extend (s γ)) = 0
  let reg (g : Row 2) := T.filter fun γ => RegularAt 1 g (extend (s γ))
  have hord : ordinary.card ≤ B * (B - 1) := by
    let v (γ : K) := extend (s γ)
    have hinj : Set.InjOn v (ordinary : Set K) := fun _ ha _ hb he =>
      hw.distinct (Finset.filter_subset _ _ ha) (Finset.filter_subset _ _ hb)
        (Polynomial.map_injective embed embed.injective he)
    have hcard : (ordinary.image v).card ≤ R.natDegree := by
      apply Polynomial.card_le_degree_of_subset_roots
      intro z hz
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
      exact (Polynomial.mem_roots hR).mpr (Finset.mem_filter.mp hγ).2
    rw [Finset.card_image_of_injOn hinj] at hcard
    exact hcard.trans hRd
  have htotal : T.card ≤ ordinary.card + ∑ g ∈ A, (reg g).card := by
    have hsub : T ⊆ ordinary ∪ A.biUnion reg := by
      intro γ hγ
      rcases hcover _ (hsolve _ (hroot γ hγ)) with hr | ⟨g, ha, hr⟩
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hr⟩)
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨g, ha, Finset.mem_filter.mpr ⟨hγ, hr⟩⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hnum : A.card ≤ B := by
    calc
      A.card = ∑ _ ∈ A, 1 := by simp
      _ ≤ ∑ g ∈ A, g.totalDegree := Finset.sum_le_sum fun g hg =>
        (hA g hg).2.trans_le (g.degreeOf_le_totalDegree 1)
      _ ≤ B := hAb
  have hlocal (f : Row 2) (hf : f ∈ A) :
      ((reg f).card : ℚ) ≤ mix f.totalDegree (f.degreeOf 1) a v + 1 :=
    count (reg f) (Finset.filter_subset _ _) f (hA f hf).1 (hA f hf).2
      ((Finset.single_le_sum (fun g _ => Nat.zero_le g.totalDegree) hf).trans hAb)
      ((Finset.single_le_sum (fun g _ => Nat.zero_le (g.degreeOf 1)) hf).trans hAj)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have hreg : (∑ g ∈ A, ((reg g).card : ℚ)) ≤ mix B J a v + B := by
    refine (Finset.sum_le_sum hlocal).trans ?_
    simp only [mix_eq (MvPolynomial.degreeOf_le_totalDegree _ _), mix_eq guard.jb,
      Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hbt : (∑ g ∈ A, (g.totalDegree : ℚ)) ≤ B := by exact_mod_cast hAb
    have hjt : (∑ g ∈ A, (g.degreeOf 1 : ℚ)) ≤ J := by exact_mod_cast hAj
    have hnr : (A.card : ℚ) ≤ B := by exact_mod_cast hnum
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hbt hv)
      (mul_le_mul_of_nonneg_right hjt (sub_nonneg.mpr hva))) hnr
  have hbox : B * (B-1) + B = B^2 := by
    calc
      _ = B * ((B-1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = _ := by rw [Nat.sub_add_cancel ((by decide : 1 ≤ 2).trans guard.bmin), pow_two]
  have hs : (T.card : ℚ) ≤ ordinary.card + ∑ g ∈ A, ((reg g).card : ℚ) := by exact_mod_cast htotal
  have ho : (ordinary.card : ℚ) ≤ (B * (B-1) : ℕ) := by exact_mod_cast hord
  have hboxQ : (↑(B * (B-1) : ℕ) : ℚ) + B = (B^2 : ℕ) := by exact_mod_cast hbox
  linarith only [hs,ho,hreg,hboxQ]



private theorem word_subset {w T s d} (hw : FixedWord w T s d) {U : Finset K}
    (hU : U ⊆ T) : FixedWord w U s d :=
  ⟨hw.distinct.mono hU, fun γ hγ => hw.degree γ (hU hγ), fun γ hγ => hw.hits γ (hU hγ)⟩
def siteRatio (m : ℕ) : ℚ :=
  ((blockLength - m : ℕ) : ℚ) / ((agreement - m : ℕ) : ℚ)
def persistentTotal (d B : ℕ) : ℚ := siteRatio d + 2 * density * d * (B-1 : ℕ)
def persistentTop (d B J : ℕ) : ℚ :=
  min (persistentTotal d B) (density * d * (2*J-1 : ℕ))
private theorem persistentTotal_nonneg (d B : ℕ) : 0 ≤ persistentTotal d B := by
  unfold persistentTotal siteRatio
  positivity
private theorem caps_weighted {d m B J : ℕ} (hl : 131071 ≤ d) (hh : d ≤ 133628)
    (hm : m ≤ d) (hJ : 0 < J) :
    let t := max 1 (d-m)
    siteRatio m * totalCap t B ≤ persistentTotal d B ∧
      siteRatio m * topCap t B J ≤ persistentTop d B J := by
  let t := max 1 (d-m)
  have hd : d < agreement := hh.trans_lt (by decide)
  obtain ⟨hMu, hLambda⟩ := weights hm hd (rho_at_endpoint hl hh)
  change siteRatio m ≤ siteRatio d at hMu
  change siteRatio m * t ≤ density * d at hLambda
  have hRatio : 0 ≤ siteRatio m := by unfold siteRatio; positivity
  have hp : (power t : ℚ) ≤ 2 * (t : ℚ) := by
    exact_mod_cast (Nat.sub_le (2 * t) 3)
  have hpow : siteRatio m * power t ≤ 2 * (density * d) := by
    have h := mul_le_mul_of_nonneg_left hp hRatio
    linarith only [h,hLambda]
  have htot : siteRatio m * totalCap t B ≤ persistentTotal d B := by
    unfold totalCap persistentTotal
    push_cast
    rw [mul_add, mul_one, ← mul_assoc, show 2 * density * (d : ℚ) = 2 * (density * d) from
      mul_assoc _ _ _]
    exact add_le_add hMu (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _))
  refine ⟨htot, ?_⟩
  unfold persistentTop
  apply le_min
  · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast
      (show topCap t B J ≤ totalCap t B from min_le_left _ _)) hRatio).trans htot
  · have hcap : topCap t B J ≤ t * (2*J-1) := by
      apply (min_le_right _ _).trans
      rw [show 2*J-1 = 2*(J-1)+1 by omega, Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add_right ((Nat.mul_le_mul_right _ (Nat.sub_le (2*t) 3)).trans_eq (by ring)) _
    calc
      _ ≤ siteRatio m * ((t * (2*J-1) : ℕ) : ℚ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hcap) hRatio
      _ = (siteRatio m * t) * (2*J-1 : ℕ) := by push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hLambda (Nat.cast_nonneg _)
private theorem persistent_regular {w T s d B J} (hw : FixedWord w T s d)
    (hl : 131071 ≤ d) (hh : d ≤ 133628) (hJ : 0 < J)
    (f : Row 2) (hf : Irreducible f) (hfpos : 0 < f.degreeOf 1)
    (hb : f.totalDegree ≤ B) (hj : f.degreeOf 1 ≤ J)
    (hreg : ∀ γ ∈ T, RegularAt 1 f (extend (s γ))) :
    (T.card : ℚ) ≤
      mix f.totalDegree (f.degreeOf 1) (persistentTotal d B) (persistentTop d B J) + 1 := by
  have hpos : 0 ≤ mix f.totalDegree (f.degreeOf 1) (persistentTotal d B) (persistentTop d B J) := by
    have ha : 0 ≤ persistentTotal d B := persistentTotal_nonneg d B
    have hv : 0 ≤ persistentTop d B J := le_min ha (by positivity)
    unfold mix
    positivity
  by_cases hsmall : T.card ≤ 1
  · exact (show (T.card : ℚ) ≤ 1 from by exact_mod_cast hsmall).trans (by linarith only [hpos])
  let sites := persistentNodes w T s
  let t := max 1 (d-sites.card)
  have hs : sites.card ≤ d := persistent_card_le hw (by omega)
  have ht : t ≤ d := max_le (by omega) (Nat.sub_le _ _)
  have htpos : 0 < t := (Nat.le_max_left _ _)
  have hsum : d ≤ sites.card + t := by
    have h := Nat.le_max_right 1 (d-sites.card)
    omega
  have hd : d < agreement := hh.trans_lt (by decide)
  have hdp := hd.trans (by decide : agreement < p)
  have ha : 0 < totalCap t B := by simp [totalCap]
  have hv : 0 < topCap t B J := lt_min ha ((Nat.le_add_left _ _).trans' htpos)
  let D := MvPolynomial.cappedDegreeMixedVolume f.totalDegree (f.degreeOf 1) (totalCap t B) (topCap t B J)
  have hcount := section_incidence hw D (fun i hi => by
    obtain ⟨cut, hc, he⟩ := short_cut f hdp ht hJ hb hj sites hsum w i
    exact section_bound hw f hf hfpos hreg ha hv i hi cut hc
      (fun γ hγ => he _ (hw.degree γ hγ) (hreg γ hγ) (fun _ hj => hits_persistent hγ hj)))
  have hgap : (0 : ℚ) < ((agreement-sites.card : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt (hs.trans_lt hd)
  have hratio : (T.card : ℚ) ≤ siteRatio sites.card * D := by
    unfold siteRatio
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hgap).mpr
    rw [mul_comm (T.card : ℚ)]
    exact_mod_cast hcount
  have hvle : topCap t B J ≤ totalCap t B := min_le_left _ _
  dsimp only [D] at hratio
  rw [cast_mixed (f.degreeOf_le_totalDegree 1) hvle] at hratio
  obtain ⟨hcapA, hcapV⟩ := caps_weighted (B := B) hl hh hs hJ
  refine hratio.trans ?_
  unfold mix
  calc
    _ = (↑(f.totalDegree - f.degreeOf 1 : ℕ) : ℚ) * (siteRatio sites.card * topCap t B J) +
        f.degreeOf 1 * (siteRatio sites.card * totalCap t B) := by ring
    _ ≤ (↑(f.totalDegree - f.degreeOf 1 : ℕ) : ℚ) * persistentTop d B J +
        f.degreeOf 1 * persistentTotal d B :=
      add_le_add (mul_le_mul_of_nonneg_left hcapV (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left hcapA (Nat.cast_nonneg _))
    _ ≤ _ := le_add_of_nonneg_right (by decide)

/-- The explicit persistent ODE tariff on the actual family. -/
def fixedFee (B J : ℕ) : ℕ :=
  (mix B J (persistentTotal endpointDegree B) (persistentTop endpointDegree B J)).ceil.toNat+B^2

theorem fixed_count {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ)
    (hi : M.overhead.toNat≤2557) {B J : ℕ} (guard : ODEGuard B J)
    (G : ODE) (caps : ODECaps G B J) {T : Finset K} (hT : T⊆Γ)
    (roots : ∀ γ∈T,fixedAt G (F.scalar γ)=0) :
    T.card≤fixedFee B J := by
  have hw := fixed_word F hi hT
  let a := persistentTotal endpointDegree B
  let v := persistentTop endpointDegree B J
  have ha : 0≤a := persistentTotal_nonneg _ _
  have hv : 0≤v := le_min ha (by positivity)
  have h := fixed_bound hw guard G caps roots a v hv (min_le_left _ _)
    (fun U hU=>persistent_regular (word_subset hw hU) (by decide) (by decide) guard.jpos)
  let r := mix B J a v
  have hceil : r≤(r.ceil.toNat : ℕ) := by
    have hs : (r.ceil : ℚ)≤(r.ceil.toNat : ℚ) := by exact_mod_cast Int.self_le_toNat r.ceil
    exact Rat.le_ceil.trans hs
  change T.card≤r.ceil.toNat+B^2
  have bound : (T.card : ℚ)≤(r.ceil.toNat : ℚ)+(B^2 : ℕ) :=
    h.trans (add_le_add hceil le_rfl)
  exact_mod_cast bound


end Lower6960.Prefix6969MiddleRates

end
end Merged_R6960RescueGeometryTariffs

section Merged_R6960RescueGeometryRates

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Lower6960.Prefix6969MiddleRates
open Far6969RescueGeometry (Model Family label_injective OnMark)
open Finset Polynomial
open K1 (K p)
open K1_14 (Seeds graphEval)
open K1_14_2 (Ambient OnJet SeedField RootSeedSection)
open K1_14_2_2 (CutCover CurveGeometry)
open K1_14_2_3 (SeedSlice seedImage rootImage constantCoefficients DefinedOverConstants seedLength yLength)
open K1_14_2_3 (on_root on_seed moving_graph_count seed_graph_count equal_image_degree union_card_le)
open scoped Classical BigOperators

structure RateOK (a h : ℚ) : Prop where
  degree : ((p+1 : ℕ) : ℚ)/81≤a
  height : 0≤h
  interpolation : ∀ g : ℕ,0<g → g≤80 →
    max 0 (1-a*g/((p+1 : ℕ) : ℚ))*curveUnit g≤h

def curveMarks {u deleted} {M : Model u deleted} {Γ} (F : Family M Γ) (C : CutCover) : Finset K :=
  C.curves.biUnion (fun J=>Γ.filter (OnMark F J))

theorem mem_curveMarks {u deleted} {M : Model u deleted} {Γ} {F : Family M Γ}
    {C : CutCover} {J : Ideal Ambient} {γ : K} (mark : γ∈Γ)
    (curve : J∈C.curves) (on : OnMark F J γ) : γ∈curveMarks F C :=
  mem_biUnion.mpr ⟨J,curve,mem_filter.mpr ⟨mark,on⟩⟩

private theorem projected_curve : K1_14_2_3.c2 :=
  K1_14_2_3_2.of_children K1_14_2_3_2_1.proof K1_14_2_3_2_2.proof
private theorem seed_slice {I : Ideal Ambient} (h : CurveGeometry I) : SeedSlice I :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
private theorem mark_graph {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {I : Ideal Ambient} {C : Seeds} (hC : seedImage I = Ideal.span {C}) :
    ∀ z ∈ (Γ.filter (OnMark F I)).image M.label, graphEval z C = 0 := by
  intro z hz
  obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
  apply on_seed (Finset.mem_filter.mp hγ).2
  rw [hC]
  exact Ideal.mem_span_singleton_self C
private theorem translated_card {u del} (M : Model u del) (T : Finset K) :
    (T.image M.label).card = T.card :=
  Finset.card_image_of_injective _ (fun _ _ hab => sub_left_inj.mp hab)
private theorem direct_count {u del} {M : Model u del} {Γ} (F : Family M Γ)
    {I : Ideal Ambient} {C : Seeds} (hC : C ≠ 0) (hI : seedImage I = Ideal.span {C})
    (hp : C.totalDegree < p) :
    (Γ.filter (OnMark F I)).card ≤ (p+1)*C.totalDegree := by
  have h := seed_graph_count C hC hp ((Γ.filter (OnMark F I)).image M.label) (mark_graph F hI)
  rwa [translated_card] at h
private theorem interpolate (g : ℕ) (a h d H T : ℚ) (hg : 0 < g)
    (hH : 0 ≤ H) (hd : 0 ≤ d) (hu : RateOK a h)
    (direct : T ≤ ((p+1 : ℕ) : ℚ)*d)
    (tariff : g ≤ 80 → T ≤ curveUnit g * H + g) :
    T ≤ a*(d*g) + h*H + g := by
  let q : ℚ := (p+1 : ℕ)
  have hq : 0 < q := Nat.cast_pos.mpr (Nat.succ_pos p)
  have ha : 0 ≤ a := (show 0 ≤ q/81 by positivity).trans hu.degree
  by_cases large : q ≤ a*g
  · calc
      T ≤ q*d := direct
      _ ≤ (a*g)*d := mul_le_mul_of_nonneg_right large hd
      _ = a*(d*g) := by ring
      _ ≤ _ := by
        have hn := mul_nonneg hu.height hH
        have hgq : (0 : ℚ) ≤ g := Nat.cast_nonneg _
        linarith
  · have hgsmall : g ≤ 80 := by
      by_contra! h
      have hgQ : (81 : ℚ) ≤ g := by exact_mod_cast Nat.succ_le_of_lt h
      have he : q/81*81 = q := by ring
      apply large
      rw [← he]
      exact mul_le_mul hu.degree hgQ (by norm_num) ha
    let θ := a*g/q
    have hθ : 0 ≤ θ := div_nonneg (mul_nonneg ha (Nat.cast_nonneg _)) hq.le
    have hc : 0 ≤ 1-θ := sub_nonneg.mpr ((div_le_iff₀ hq).mpr (by simpa using (le_of_lt (lt_of_not_ge large))))
    have hh : (1-θ)*curveUnit g ≤ h := by
      have hf := hu.interpolation g hg hgsmall
      rw [max_eq_right hc] at hf
      exact hf
    calc
      T = θ*T+(1-θ)*T := by ring
      _ ≤ θ*(q*d)+(1-θ)*(curveUnit g*H+g) :=
        add_le_add (mul_le_mul_of_nonneg_left direct hθ)
          (mul_le_mul_of_nonneg_left (tariff hgsmall) hc)
      _ = a*(d*g)+((1-θ)*curveUnit g)*H+(1-θ)*g := by
        dsimp only [θ]
        field_simp [hq.ne']; ring
      _ ≤ _ := by
        have hlast : (1-θ)*(g : ℚ) ≤ g := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (sub_le_self 1 hθ) (Nat.cast_nonneg (α := ℚ) g)
        exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hh hH)) hlast
private theorem rated_component {u del} {M : Model u del} {Γ} (F : Family M Γ)
    (tariff : CurveTariff F) {a h globalCap localCap : ℚ} (hu : RateOK a h)
    (hmin : min globalCap localCap ≤ a) {I : Ideal Ambient} (geom : CurveGeometry I)
    (hglobal : (seedLength I : ℚ) ≤ globalCap) (hlocal : (seedLength I : ℚ) ≤ localCap)
    (hp : seedLength I < p) :
    ((Γ.filter (OnMark F I)).card : ℚ) ≤
      a*(seedLength I : ℚ)+h*(yLength I : ℚ)+seedLength I := by
  let T := Γ.filter (OnMark F I)
  let D := seedLength I
  let H := yLength I
  have hD : (0 : ℚ) ≤ D := Nat.cast_nonneg _
  have hH : (0 : ℚ) ≤ H := Nat.cast_nonneg _
  have ha : 0 ≤ a := (show (0 : ℚ) ≤ ((p+1 : ℕ) : ℚ)/81 by positivity).trans hu.degree
  obtain ⟨f, hf, he, hpos, hd⟩ := K1_14_2_3_1.proof I (seed_slice geom)
  have hdq : (f.totalDegree : ℚ) ≤ D := by exact_mod_cast hd
  by_cases hconst : DefinedOverConstants (seedImage I)
  · obtain ⟨Q, hQ, heQ⟩ := hconst
    have hdeg : f.totalDegree = Q.totalDegree := equal_image_degree f hf.ne_zero Q (he.symm.trans heQ)
    obtain ⟨g, hg, hroot, hgD⟩ := projected_curve I Q (seed_slice geom) geom.2.2.2.2 hQ heQ
    have hgcap : g ≤ D := (Nat.le_mul_of_pos_left g (hdeg ▸ hpos)).trans hgD
    have hp' : Module.finrank SeedField (RootSeedSection (rootImage I)) < p := by
      obtain ⟨_, Q', hQ', hQ'proj, _, hlen, _, _⟩ := hroot
      have heQ' : seedImage I = Ideal.span {MvPolynomial.map constantCoefficients Q'} := hQ'proj
      have hdeg' := equal_image_degree f hf.ne_zero Q' (he.symm.trans heQ')
      rw [hlen, ← hdeg', hdeg]
      exact hgD.trans_lt hp
    have hdir : (T.card : ℚ) ≤ ((p+1 : ℕ) : ℚ)*(Q.totalDegree : ℚ) := by
      have hcount := direct_count F hf.ne_zero he (hd.trans_lt hp)
      rw [hdeg] at hcount
      exact_mod_cast hcount
    have htar (hgi : g ≤ 80) : (T.card : ℚ) ≤ curveUnit g * H + g :=
      tariff T (Finset.filter_subset _ _) (rootImage I) g H hg hgi hroot hp'
        (fun _ hz => on_root (Finset.mem_filter.mp hz).2)
    have hfirst := interpolate g a h Q.totalDegree H T.card hg hH
      (Nat.cast_nonneg _) hu hdir htar
    have hgDq : (Q.totalDegree : ℚ)*g ≤ D := by exact_mod_cast hgD
    have hgcapq : (g : ℚ) ≤ D := by exact_mod_cast hgcap
    exact hfirst.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hgDq ha) le_rfl)
      hgcapq)
  · have hmov := moving_graph_count p f hf (he ▸ hconst)
      (T.image M.label) (mark_graph F he)
    rw [translated_card] at hmov
    have hcard : (T.card : ℚ) ≤ (f.totalDegree : ℚ)^2 := by exact_mod_cast hmov
    have hd0 : (0 : ℚ) ≤ f.totalDegree := Nat.cast_nonneg _
    have har : (f.totalDegree : ℚ) ≤ a :=
      (le_min (hdq.trans hglobal) (hdq.trans hlocal)).trans hmin
    calc
      _ ≤ (f.totalDegree : ℚ)^2 := hcard
      _ ≤ a*D := by rw [pow_two]; exact mul_le_mul har hdq hd0 ha
      _ ≤ _ := by
        have hn := mul_nonneg hu.height hH
        linarith
theorem rated_curve_count {u del} {M : Model u del} {Γ}
    (F : Family M Γ) (tariff : CurveTariff F)
    {a h globalCap : ℚ} (hu : RateOK a h) (C : CutCover)
    (hglobal : (C.cost 0 : ℚ) ≤ globalCap)
    (hdegree : min globalCap (C.cost 0 : ℚ) ≤ a) (hp : C.cost 0 < p) :
    ((curveMarks F C).card : ℚ) ≤ a*(C.cost 0 : ℚ)+h*(C.cost 1 : ℚ)+C.cost 0 := by
  have hsum : ∑ I ∈ C.curves, seedLength I = C.cost 0 := rfl
  have hsumH : ∑ I ∈ C.curves, yLength I = C.cost 1 := rfl
  have hcount (I : Ideal Ambient) (hI : I ∈ C.curves) :
      ((Γ.filter (OnMark F I)).card : ℚ) ≤
        a*(seedLength I : ℚ)+h*(yLength I : ℚ)+seedLength I := by
    have hn : seedLength I ≤ C.cost 0 := hsum ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) hI
    have hq : (seedLength I : ℚ) ≤ (C.cost 0 : ℚ) := by exact_mod_cast hn
    exact rated_component F tariff hu hdegree (C.geometric I hI) (hq.trans hglobal) hq (hn.trans_lt hp)
  calc
    _ ≤ ∑ I ∈ C.curves, ((Γ.filter (OnMark F I)).card : ℚ) := union_card_le _ _
    _ ≤ ∑ I ∈ C.curves, (a*(seedLength I : ℚ)+h*(yLength I : ℚ)+seedLength I) :=
      Finset.sum_le_sum hcount
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, hsum, hsumH]

end Lower6960.Prefix6969MiddleRates

end
end Merged_R6960RescueGeometryRates
end Z6969Source0604

-- Source: Research6969.PrefixMiddleSchedule
section Z6969Source0605
set_option autoImplicit true
set_option Elab.async false
set_option maxRecDepth 16000

namespace Lower6960.Prefix6969Middle

open Research6969
open Research6969.TransitionBanks
open K1_14 (L)
open K1_14_1 (PoleData CRTLift evaluated)
open Lower6960.HelperSource
open P1_7_4 (Mass)

abbrev count : ℕ := 14
abbrev firstHeight : ℕ := 2412
abbrev lastHeight : ℕ := 2557
abbrev agreement : ℕ := 179730

def reserve (i : Fin count) : ℕ := ![0, 1, 2, 3, 5, 7, 10, 15, 21, 18, 40, 40, 75, 75] i
def bank (i : Fin count) : P1_7.Bank :=
  ![bank3 1490, bank10 1603, bank16 1778, bank24 1838, bank33 2191, bank42 2497, bank52 2900, bank65 3612, bank83 5597, bank107 3286, bank122 24063, bank147 6388, bank211 10626, bank171 201573] i

theorem free_checked (i : Fin count) : TransitionSources.Free firstHeight (reserve i) (bank i) := by
  fin_cases i
  · exact free3_2
  · exact free10_2
  · exact free16_2
  · exact free24_2
  · exact free33_4
  · exact free42_5
  · exact free52_2
  · exact free65_2
  · exact free83_4
  · exact free107_1
  · exact free122_2
  · exact free147_2
  · exact free211_2
  · exact free171_2

def cutoff (h : ℕ) (i : Fin count) : ℕ :=
  cutoffCount (bank i).shape agreement h (reserve i) - 1

theorem cutoff_fit {h : ℕ} (lo : firstHeight ≤ h) (hi : h ≤ lastHeight) (i : Fin count) :
    cutoff h i + 2 * h * reserve i < (bank i).shape.m * agreement := by
  have cert := free_checked i
  have hw := width_at_height _ _ _ _ _ lo (hi.trans (by decide)) cert.reserve_fit cert.width
  exact Lower6960.FreeSource.buffered_fit (bank i) agreement h (reserve i) hw

theorem free_rows {h : ℕ} {D : PoleData h} (Crt : CRTLift D) (word : K1.I → L)
    (lo : firstHeight ≤ h) (hi : h ≤ lastHeight) (i : Fin count) :
    ∃ P ∈ evaluated Crt word (bank i).shape (cutoff h i), P ≠ 0 :=
  (free_checked i).row Crt word ((by decide : 0 < firstHeight).trans_le lo) lo (hi.trans (by decide))

def suppliedHistory : List Mass :=
  [![14903, 177190, 830063, 4385603],
   ![24861/2, 316381/2, 2888671/4, 16041221/4],
   ![53228/9, 692533/9, 622300, 3161284],
   ![29433/8, 742761/16, 373366, 18392866/9],
   ![5468/3, 426403/18, 236628, 4800481/4],
   ![36739/32, 241217/16, 1203554/9, 24987479/36],
   ![86036/121, 102131/11, 205175/2, 525625],
   ![86036/121, 102131/11, 101136, 13046544/25],
   ![254619/484, 3963227/484, 16447228/225, 112018358/225],
   ![254619/484, 3963227/484, 16447228/225, 16441501/49],
   ![41249/100, 3963227/484, 16447228/225, 16441501/49],
   ![41249/100, 1373561/200, 1701616/29, 63924716/225],
   ![41249/100, 32538856/5329, 1170708/23, 67667334/275],
   ![1826342/5329, 32538856/5329, 1170708/23, 67667334/275]]

def suppliedDegreeRates : List ℕ := [396913411, 395939454, 396740372, 394810557, 394959385, 395653093, 175140468, 174974230, 178018559, 90482674, 90682971, 127660375, 169448931, 247783754]
def suppliedHeightRates : List ℕ := [859820, 862493, 860295, 865590, 865182, 863278, 2173133, 2175140, 2138381, 4396763, 4386649, 3053375, 2246463, 1468347]
def retainedCredit (i : Fin 4) : ℕ := ![131528572298280, 1592972508796, 223005378600, 3632689200] i
abbrev prefixCap : ℕ := 231398186961850395

end Lower6960.Prefix6969Middle
end Z6969Source0605

end Merged_Z6969Pack0559
