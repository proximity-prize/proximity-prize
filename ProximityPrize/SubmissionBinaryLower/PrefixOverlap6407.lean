import ProximityPrize.SubmissionBinaryLower.PrefixInfinity6407
import ProximityPrize.SubmissionBinaryLower.PrefixBranch6407
import Mathlib.Algebra.BigOperators.Option
set_option Elab.async false

namespace ProximityPrize.SubmissionBinaryLower.B6407Prefix

open Polynomial
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
local notation (priority := high) "X" => Polynomial.X

variable {K : Type*} [Field K] [CharP K 2]

private theorem finite_orders_le (p : K[X]) (ne : p≠0) (S : Finset K) :
    (∑ x∈S,rootMultiplicity x p)≤p.natDegree := by
  have h : (∏ x∈S,(X-C x)^(rootMultiplicity x p))∣p := by
    apply Finset.prod_dvd_of_coprime
    · intro x _ y _ ne
      exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne))).pow
    · exact fun x _ => pow_rootMultiplicity_dvd _ _
  have e := natDegree_le_of_dvd h ne
  rw [natDegree_prod _ _ (fun _ _ => pow_ne_zero _ (X_sub_C_ne_zero _))] at e
  simpa only [natDegree_pow,natDegree_X_sub_C,mul_one] using e

/-- Sum finite valuation expenditures together with the padded
valuation at infinity. -/
theorem place_orders_budget (p : K[X]) (ne : p≠0) (cap : ℕ)
    (degree : p.natDegree≤cap) (sites : Finset K) (cost : K→ℕ) (atInfinity : ℕ)
    (finite : ∀ x∈sites, (X-C x)^(cost x)∣p)
    (infinity : X^atInfinity∣reflect cap p) :
    (∑ x∈sites,cost x)+atInfinity≤cap := by
  have e : (∑ x∈sites,cost x)≤p.natDegree :=
    (Finset.sum_le_sum fun x hx => (le_rootMultiplicity_iff ne).mpr (finite x hx)).trans
      (finite_orders_le p ne sites)
  have infne : reflect cap p≠0 := fun e => ne (reflect_eq_zero_iff.mp e)
  have le : atInfinity≤rootMultiplicity 0 (reflect cap p) := by
    apply (le_rootMultiplicity_iff infne).mpr
    simpa only [C_0,sub_zero] using infinity
  rw [reflection_order p cap ne degree] at le
  omega

/-- A pair of distinct bounded-degree sections shares at most w coordinates
across finite charts and infinity. Each shared coordinate specifies a
distinct depth in its own chart. The supplied power divisibility records
that the pair agrees through that Taylor coefficient. -/
theorem shared_prefix_count {J : Type*} (P Q : K[X]) (w : ℕ)
    (p : P.natDegree≤w) (q : Q.natDegree≤w) (ne : P≠Q)
    (coords : Finset J) (chart : J→Option K) (depth : J→ℕ)
    (distinct : Set.InjOn (fun j => (chart j,depth j)) (coords : Set J))
    (share : ∀ j∈coords,match chart j with
      | some x => X^(depth j+1)∣taylor x (P-Q)
      | none => X^(depth j+1)∣reflect w (P-Q)) :
    coords.card≤w := by
  let f := P-Q
  have fn : f≠0 := sub_ne_zero.mpr ne
  have fw : f.natDegree≤w := (natDegree_sub_le P Q).trans (max_le p q)
  let ord : Option K→ℕ := fun b => b.elim (w-f.natDegree) (fun x => rootMultiplicity x f)
  have ords (j : J) (hj : j∈coords) : depth j<ord (chart j) := by
    have h := share j hj
    cases e : chart j with
    | none =>
      rw [e] at h
      have ne' : reflect w f≠0 := fun z => fn (reflect_eq_zero_iff.mp z)
      have l : depth j+1≤rootMultiplicity 0 (reflect w f) := by
        apply (le_rootMultiplicity_iff ne').mpr
        simpa only [C_0,sub_zero] using h
      rw [reflection_order f w fn fw] at l
      exact Nat.lt_of_succ_le l
    | some x =>
      rw [e] at h
      exact Nat.lt_of_succ_le ((le_rootMultiplicity_iff fn).mpr ((taylor_power_dvd x f _).mp h))
  let charts := coords.image chart
  have fiber (b : Option K) : (coords.filter fun j => chart j=b).card≤ord b := by
    let t := coords.filter fun j => chart j=b
    have inj : Set.InjOn depth (t : Set J) := by
      intro i hi j hj e
      obtain ⟨inI,ci⟩ := Finset.mem_filter.mp hi
      obtain ⟨inJ,cj⟩ := Finset.mem_filter.mp hj
      exact distinct inI inJ (Prod.ext (ci.trans cj.symm) e)
    have emb : t.image depth⊆Finset.range (ord b) := by
      intro n hn
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hc,hb⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_range.mpr (hb ▸ ords j hc)
    have c := Finset.card_le_card emb
    rw [Finset.card_range,Finset.card_image_of_injOn inj] at c
    exact c
  have bound : coords.card≤∑ b∈charts,ord b := by
    rw [Finset.card_eq_sum_card_image chart coords]
    exact Finset.sum_le_sum fun b _ => fiber b
  have sub : charts⊆charts.eraseNone.insertNone := by
    intro b hb
    cases b with
    | none => simp
    | some x => exact Finset.some_mem_insertNone.mpr (Finset.mem_eraseNone.mpr hb)
  have m := Finset.sum_le_sum_of_subset_of_nonneg sub (fun b _ _ => Nat.zero_le (ord b))
  rw [Finset.sum_insertNone] at m
  have finite := finite_orders_le f fn charts.eraseNone
  change (∑ b∈charts,ord b)≤(w-f.natDegree)+∑ x∈charts.eraseNone,rootMultiplicity x f at m
  omega

end ProximityPrize.SubmissionBinaryLower.B6407Prefix
