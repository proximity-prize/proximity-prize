import ProximityPrize.SubmissionLower.Solve13Curve
import ProximityPrize.SubmissionLower.Proof07Single

/-! Comparison with ordinary affine degree, for an arbitrary geometric
branch through a native prime. The shift in Part23.Lower absorbs both
lower coefficients, including a possibly negative linear term. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Koala6979.Solve13
noncomputable section

open K1_13_6 (GeoField GenericField GeoJets)
open K1_13_6_3 (dimension)
open MvPolynomial (affineDegree affineHilbertFunction affineHilbertPolynomial
  affineHilbertFunction_mono restrictTotalDegree mem_restrictTotalDegree)
open Koala6978.Jet4.Subcase2bCore (shape4)
open Part26 (NativeJets extendJets)
open Part23 (four H Lower Upper delta)
open scoped Classical

variable {P:Ideal NativeJets} {«Z» :Ideal GeoJets} {d b j:ℕ} {B:ℝ}

/-- The native box contains every monomial of total degree at most n,
since no variable has index greater than three. -/
theorem rank_comparison (hb:0 < b) (hj:3 ≤ j)
    («over» :P ≤ «Z».comap extendJets) (n:ℕ) :
    affineHilbertFunction «Z» n ≤
      Part23.sliceRank P (four.box GenericField (n • (![b,j]:Part23.Caps 2))):=by
  have hle:P.map extendJets ≤ «Z» :=Ideal.map_le_iff_le_comap.mpr «over»
  have h:affineHilbertFunction «Z» n ≤ affineHilbertFunction (P.map extendJets) n:=
    Part23.sliceRank_antitone hle (restrictTotalDegree (Fin 4) GeoField n)
  have hmap:affineHilbertFunction (P.map extendJets) n = affineHilbertFunction P n:=
    K1_13_5_5_2.hilbertFunction_map (E:=GeoField) P n
  refine (h.trans_eq hmap).trans
    (Part23.sliceRank_mono P (U:=restrictTotalDegree (Fin 4) GenericField n) ?_)
  intro f hf
  have hdeg:f.totalDegree ≤ n:= (mem_restrictTotalDegree _ _ _).mp hf
  have ht:= (f.degreeOf_le_totalDegree 3).trans hdeg
  have hi: (shape4 f).j ≤ 3*n:=by
    have hx: (shape4 f).b ≤ n:=hdeg
    have hy: (shape4 f).t ≤ n:=ht
    have hz:= (Proof07.index_range f).1
    omega
  apply four.mem_box.mpr
  intro i
  simp only [Pi.smul_apply,nsmul_eq_mul]
  fin_cases i
  · change MvPolynomial.weightedTotalDegree 1 f ≤ n*b
    rw [MvPolynomial.weightedTotalDegree_one]
    exact hdeg.trans (Nat.le_mul_of_pos_right _ hb)
  · change (shape4 f).j ≤ n*j
    exact hi.trans (by rw [mul_comm 3]; exact Nat.mul_le_mul_left _ hj)

/-- A shifted linear or quadratic Hilbert polynomial dominates its
unshifted leading monomial at all natural arguments. -/
theorem shifted_degree (hd:dimension «Z» = d) (hd' :d = 1 ∨ d = 2) :
    ∃ c:ℕ,∀ n:ℕ,affineDegree «Z» * (n:ℚ)^d ≤
      (d.factorial:ℚ) * affineHilbertFunction «Z» (n+c):=by
  let p:=affineHilbertPolynomial «Z»
  change p.natDegree = d at hd
  obtain ⟨N,hN⟩:=MvPolynomial.exists_eval_affineHilbertPolynomial «Z»
  have eval (n:ℕ) (hn:N ≤ n) :
      p.eval (n:ℚ) = (affineHilbertFunction «Z» n:ℚ):=hN n hn
  have hdeg:affineDegree «Z» = (d.factorial:ℚ) * p.coeff d:=by
    change (p.natDegree.factorial:ℚ) * p.leadingCoeff = _
    rw [Polynomial.leadingCoeff,hd]
  have hpos:=MvPolynomial.affineDegree_nonneg «Z»
  rw [hdeg] at hpos
  have h0:0 ≤ p.eval (↑(N+1:ℕ):ℚ):=by rw [eval _ (Nat.le_succ _)]; positivity
  have h1:p.eval (N:ℚ) ≤ p.eval (↑(N+1:ℕ):ℚ):=by
    rw [eval _ le_rfl,eval _ (Nat.le_succ _)]
    exact Nat.cast_le.mpr (affineHilbertFunction_mono «Z» (Nat.le_succ _))
  refine ⟨N+1,fun n => ?_⟩
  rw [hdeg,← eval (n+(N+1)) (by omega),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rcases hd' with rfl | rfl
  · have he (x:ℚ):p.eval x = p.coeff 0 + p.coeff 1*x:=by
      rw [Polynomial.eval_eq_sum_range,hd]
      norm_num [Finset.sum_range_succ]
    rw [he] at h0 ⊢
    rw [Nat.cast_add,pow_one]
    linarith only [h0]
  · have he (x:ℚ):p.eval x = p.coeff 0 + p.coeff 1*x + p.coeff 2*x^2:=by
      rw [Polynomial.eval_eq_sum_range,hd]
      norm_num [Finset.sum_range_succ]
    rw [he] at h0
    rw [he,he] at h1
    norm_num [Nat.factorial] at hpos
    have hc:0 ≤ p.coeff 2:=by linarith only [hpos]
    have hs:0 ≤ p.coeff 1 + 2 * p.coeff 2 * (↑(N+1:ℕ):ℚ):=by
      push_cast at h1 ⊢
      linarith only [h1,hc]
    rw [he,Nat.cast_add]
    linarith only [h0,mul_nonneg hs (Nat.cast_nonneg (α:=ℚ) n)]

def slices (hb:0 < b) (hj:0 < j):Part23.Slices GenericField NativeJets:=
  four.along GenericField ![b,j] (by intro i; fin_cases i; exact hb; exact hj)

theorem degree_le_delta (hb:0 < b) (hj:3 ≤ j)
    (hu:Upper (slices hb (by omega:0 < j)) P d B)
    («over» :P ≤ «Z».comap extendJets) (hd:dimension «Z» = d) (hd' :d = 1 ∨ d = 2) :
    (affineDegree «Z» :ℝ) ≤ delta (slices hb (by omega:0 < j)) P d:=by
  apply hu.at_delta
  obtain ⟨c,hc⟩:=shifted_degree hd hd'
  refine ⟨by exact_mod_cast MvPolynomial.affineDegree_nonneg «Z»,c,fun n => ?_⟩
  have h:= (hc n).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (rank_comparison hb hj «over» (n+c))) (Nat.cast_nonneg _))
  change (affineDegree «Z» :ℝ) * (n:ℝ)^d ≤
    (d.factorial:ℝ) * (Part23.sliceRank P
      (four.box GenericField ((n+c) • (![b,j]:Part23.Caps 2))):ℝ)
  exact_mod_cast h


end
end Koala6979.Solve13
