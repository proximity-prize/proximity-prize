import ProximityPrize.SubmissionLower.Solve15Dimension
import ProximityPrize.SubmissionLower.Critical01

/-! Local order and the last site payment in each of the three charts. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

/-- This part of the proof does not use higher contact. -/
local instance (priority := low) contactSolve15Local87 : ContactRegime87 := {tier := 0}

namespace Koala6979.Solve15
noncomputable section
open Finset
open P1 (K)
open K1_13 (Row Geom InBox)
open K1_13_6 (GenericField)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Join03 (Jets Surface Word Messages delay mark)
open Crit01 (Positive Regular FiniteSize LastSite LocalCounts lam piece singularPiece)
open Proof06 (flow mult)
open scoped Classical

local instance:Infinite GenericField:=
  Infinite.of_injective (algebraMap (Polynomial Geom) GenericField)
    (IsFractionRing.injective (Polynomial Geom) GenericField)

variable {P:Surface} {f g q:Jets} {Γ Δ:Finset K} {w:Word} {s:Messages}
  {b j:ℕ}

theorem localOrder (hp:P.IsPrime) (hd:dim P = 2):Crit01.LocalOrder P:=by
  intro x hx r hr J
  intro M hm hpm h
  exact allocate (Crit01.slices (Crit01.positive (b:=1) (j:=1) (by decide) (by decide)))
    hp hd hx hr hm hpm h

theorem pairOrder (pair:Proof06.Pair f g) (h: (Ideal.span {f,g}).IsMinimalPrime P) :
    Crit01.LocalOrder P:=localOrder h.isPrime (pair.dim h)

/-- This version plugs directly into PointCounts.of_order. A second
equation of arbitrarily large degree is enough to identify the dimension. -/
theorem order_height (hf:Irreducible f) (P:Surface)
    (hp:P.IsPrime) (ht:P.height = 2) (h:f ∈ P):Crit01.LocalOrder P:=by
  letI:=hp
  letI hg: (Ideal.span {f}).IsPrime:= (Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
  have hmin: (Ideal.span {f}).IsMinimalPrime (Ideal.span {f}):=
    ⟨⟨hg,le_rfl⟩,fun _ h' _ => h'.2⟩
  have h1: (Ideal.span {f}).height ≤ 1:=
    (Ideal.height_le_ncard_of_mem_minimalPrimes_span (by simp) hmin).trans (by simp)
  have lt:Ideal.span {f} < P:=lt_of_le_of_ne
    ((Ideal.span_singleton_le_iff_mem _).mpr h) (by
      intro e
      rw [e,ht] at h1
      exact (by decide: ¬ (2:ℕ∞) ≤ 1) h1)
  obtain ⟨q,hq,hq'⟩:=SetLike.exists_of_lt lt
  obtain ⟨Q,hQ,le⟩:=Ideal.exists_minimalPrimes_le (cut_le.mpr ⟨lt.le,hq⟩)
  letI:=hQ.isPrime
  have eq:Q = P:=Ideal.eq_of_le_of_height_le Q le
    (ht.le.trans (Proof04.pair_height hf.prime hq' hQ).ge)
  have hdim:=MvPolynomial.natDegree_affineHilbertPolynomial_span_singleton_add_one
    hf.ne_zero hg.ne_top
  rw [Nat.card_fin] at hdim
  have hcut:=MvPolynomial.principalCut_natDegree_affineHilbertPolynomial_add_one hq' hQ
  rw [eq] at hcut
  apply localOrder hp
  unfold dim
  omega

theorem counts_of_cover (hm:Part19.Messages6979 w Γ s) (hf:Irreducible f)
    (box:InBox (shape4 f) ⟨358,155,48⟩)
    (lower: (shape4 f).t = 0 → ∀ F,Proof05.Represents f F →
      ((Crit01.lowerBoundary Γ s F).card:ℝ) ≤ Crit01.lowBoundary (shape4 f).b)
    (missed:0 < (shape4 f).t → 2 ≤ (shape4 f).b →
      ((Crit01.boundary Γ s f).card:ℝ) ≤ Crit01.topBoundary (shape4 f).b)
    (cov:Crit01.StableCurves w Γ s):Crit01.PointCounts w Γ s f:=
  Crit01.PointCounts.of_order hm hf box lower missed (order_height hf) cov

theorem regular_site (hm:Part19.Messages6979 w Γ s) (hf:Irreducible f)
    (box:InBox (shape4 f) ⟨358,155,48⟩) (ht:0 < (shape4 f).t)
    (hq:Proof06.RegularPair f q Γ s (delay w f))
    (hv:Positive (shape4 f).b ((shape4 f).j+1))
    (h: (Ideal.span {f,q}).IsMinimalPrime P) (fin:FiniteSize hv P) :
    LastSite hv s P (piece w Γ s f P) (2*lam):=
  Crit01.direct_site hm hf (Crit01.slope hf box ht) hv h.isPrime fin
    (Crit01.piece_regular (h.le (Ideal.subset_span (by simp)):f ∈ P)).1 (pairOrder hq.toPair h)

theorem predecessor_site (hm:Part19.Messages6979 w Γ s)
    (hv:Positive (shape4 f).b ((shape4 f).j+1)) (fin:FiniteSize hv P)
    (pre:Crit01.Pre f g P) (on:Regular Γ s g P Δ) :
    LastSite hv s P Δ (2*lam):=
  Crit01.direct_site hm pre.pair.irred pre.fit hv pre.other.isPrime fin on
    (pairOrder pre.pair pre.other)

theorem graph_site (hm:Part19.Messages6979 w Γ s) (graph:Crit01.Graph f g)
    (hv:Positive (shape4 f).b (shape4 f).j)
    (h: (Ideal.span {g,f}).IsMinimalPrime P) (fin:FiniteSize hv P) :
    LastSite hv s P (piece w Γ s g P) lam:=
  Crit01.graph_site hm graph hv h.isPrime fin
    (Crit01.piece_regular (h.le (Ideal.subset_span (by simp)):g ∈ P)).1 (pairOrder graph.pair h)

/-- Only the second field of LocalCounts, isolated so callers no longer
have to supply the entire last-site inequality at every proper cut. -/
def Secondary (hv:Positive b j) (w:Word) (s:Messages) (P:Surface)
    (g:Jets) (Δ:Finset K) (l:ℝ) (long:Prop):Prop:=
  long → Proof06.Stable (flow g) P → Proof06.Survivor (Part21.U w) P →
    ∀ F,Proof05.Represents g F → (∀ a ∈ Δ,Proof06.secondary P F s a) →
    (Δ.card:ℝ) ≤ l * 8 * Crit01.size hv P

theorem pointCounts (hm:Part19.Messages6979 w Γ s) (hf:Irreducible f)
    (box:InBox (shape4 f) ⟨358,155,48⟩)
    (lower: (shape4 f).t = 0 → ∀ F,Proof05.Represents f F →
      ((Crit01.lowerBoundary Γ s F).card:ℝ) ≤ Crit01.lowBoundary (shape4 f).b)
    (missed:0 < (shape4 f).t → 2 ≤ (shape4 f).b →
      ((Crit01.boundary Γ s f).card:ℝ) ≤ Crit01.topBoundary (shape4 f).b)
    (graph: ∀ F g,Proof05.Represents f F → Crit01.Graph f g → Crit01.OnGraph Γ s F g →
      ∀ (hv:Positive (shape4 f).b (shape4 f).j) (P:Surface),
        (Ideal.span {g,f}).IsMinimalPrime P → FiniteSize hv P →
        (piece w Γ s g P).Nonempty → MvPolynomial.pderiv 3 g ∉ P →
        Secondary hv w s P g (piece w Γ s g P) lam True)
    (reg:0 < (shape4 f).t → 2 ≤ (shape4 f).b → 11 ≤ delay w f →
      ∀ q,Proof06.RegularPair f q Γ s (delay w f) →
      ∀ (hv:Positive (shape4 f).b ((shape4 f).j+1)) (P:Surface),
        (Ideal.span {f,q}).IsMinimalPrime P → FiniteSize hv P →
        (piece w Γ s f P).Nonempty → MvPolynomial.pderiv 3 f ∉ P →
        Secondary hv w s P f (piece w Γ s f P) (2*lam)
          (delay w f < 2*mult f q P ∧ 3 ≤ mult f q P))
    (sing:0 < (shape4 f).t → 2 ≤ (shape4 f).b →
      ∀ (hv:Positive (shape4 f).b ((shape4 f).j+1)) (P:Surface),
        (Ideal.span {f,MvPolynomial.pderiv 3 f}).IsMinimalPrime P → FiniteSize hv P →
        (singularPiece w Γ s f P).Nonempty → ∀ g,Crit01.Pre f g P →
        Regular Γ s g P (singularPiece w Γ s f P) →
        Secondary hv w s P g (singularPiece w Γ s f P) (2*lam) True) :
    Crit01.PointCounts w Γ s f:=by
  refine ⟨lower,missed,?_,?_,?_⟩
  · intro F g hF hg on hv P h fin hn hs
    exact ⟨graph_site hm hg hv h fin,graph F g hF hg on hv P h fin hn hs⟩
  · intro ht hb he q hq hv P h fin hn hs
    exact ⟨regular_site hm hf box ht hq hv h fin,reg ht hb he q hq hv P h fin hn hs⟩
  · intro ht hb hv P h fin hn g pre on
    exact ⟨predecessor_site hm hv fin pre on,sing ht hb hv P h fin hn g pre on⟩

end
end Koala6979.Solve15
