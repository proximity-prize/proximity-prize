import ProximityPrize.SubmissionLower.FiveDim7044
import ProximityPrize.SubmissionLower.FiveCycle7044
import ProximityPrize.SubmissionLower.SeedPower7044

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Koala7044.Five

open Polynomial MvPolynomial Finset
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE OfDim sectionIdeal pointIdeal dim_le_after_section)
open K1_13_6_2_4_1 (Grade positiveDiagonal positiveDiagonal_apply unitGrade squarefree
  forms_of_counts)
open Low48BentCycle (Family diagonalExponents mixedDegree gradedIdeal diagonalIdeal
  gradedIdeal_homogeneous mixedDegree_eq properCut mixedDegree_nonneg diagonal_hilbert
  gradedIdeal_degree_le)
open Koala7000.IsolatedJet22J (BaseField Poly4 p7000)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_apply_castSucc
  emb45Exp_apply_last emb45Exp_zero emb45Exp_add emb45Exp_single toGeo5 proj54 ext5
  proj54_toGeo5 proj54_X_last proj54_rename ker_proj54 mem_ext5_iff
  lastSlotSet lastSlotSet_finite instFiniteLastSlotSet lastSlotSet_nsmul_finite
  zero_mem_nsmul_lastSlotSet DimLE4 OfDim4 pointKer4)
open Koala7014.Bezout4Cap
open Koala7044.Seed
open scoped BigOperators Pointwise ENat
noncomputable section

local instance pointRing : CommRing Poly5 := inferInstance
attribute [local instance] Shape.finite

abbrev point (z : Poly4) (x : Fin 4 → BaseField) := locus z (pointKer4 x)

lemma point_prime (z : Poly4) (x : Fin 4 → BaseField) : (point z x).IsPrime :=
  locus_prime (RingHom.ker_isPrime _) z

lemma point_proper (z : Poly4) (x : Fin 4 → BaseField) : geo (point z x) ≠ ⊤ := by
  let ρ := algebraMap BaseField GeoField
  let y : Fin 5 → GeoField := Fin.lastCases (ρ (MvPolynomial.eval x z)) (fun i => ρ (x i))
  have he (f : Poly4) : MvPolynomial.eval y (toGeo5 f) = ρ (MvPolynomial.eval x f) := by
    induction f using MvPolynomial.induction_on with
    | C c => simp [toGeo5,ρ]
    | add f g hf hg => simp [map_add,hf,hg]
    | mul_X f i hf =>
      rw [map_mul,map_mul,map_mul,map_mul,hf]
      congr 1
      simp [toGeo5,y,Fin.lastCases_castSucc]
  have he' (f : Poly5) :
      MvPolynomial.eval y (up f) = ρ (MvPolynomial.eval x (Polynomial.eval z f)) := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp [map_add,Polynomial.eval_add,hf,hg]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,up_C,up_X,map_mul,map_pow,
        he,MvPolynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_pow,
        Polynomial.eval_C,Polynomial.eval_X,map_mul,map_pow,map_mul,map_pow]
      rfl
  have hl : geo (point z x) ≤ RingHom.ker (MvPolynomial.eval y) := by
    rw [geo,Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap,RingHom.mem_ker,he',RingHom.mem_ker.mp (mem_locus.mp hf),map_zero]
  exact ne_top_of_le_ne_top (RingHom.ker_isPrime _).ne_top hl

lemma mass_one (b : Shape) {P : Ideal Poly5} (hd : Bound P 0) (hne : geo P ≠ ⊤) :
    1 ≤ mass b P ∅ := by
  unfold mass mixedDegree
  simp only [Finset.powerset_empty,Finset.sum_singleton,Finset.card_empty,tsub_self,
    pow_zero,one_mul,div_one]
  let J := diagonalIdeal b.B (geo P) (positiveDiagonal ∅)
  have hp : (MvPolynomial.affineHilbertPolynomial J).natDegree = 0 :=
    Nat.eq_zero_of_le_zero (Low48BentCycle.diagonal_degree_le _ _ _ hd)
  have hm : J ≠ ⊤ := by
    intro h
    have h1 : (1 : MvPolynomial _ GeoField) ∈ J := by rw [h]; trivial
    change MvPolynomial.monomialMap GeoField _ 1 ∈ geo P at h1
    rw [map_one] at h1
    exact hne ((Ideal.eq_top_iff_one _).mpr h1)
  let A := diagonalExponents b.B (positiveDiagonal ∅)
  have : Nontrivial (MvPolynomial A GeoField ⧸ J) := Ideal.Quotient.nontrivial_iff.mpr hm
  have : Module.Finite GeoField (MvPolynomial A GeoField ⧸ J) :=
    MvPolynomial.moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hp
  change 1 ≤ (MvPolynomial.affineHilbertPolynomial J).coeff 0
  rw [MvPolynomial.affineHilbertPolynomial_eq_C_finrank,Polynomial.coeff_C_zero]
  exact_mod_cast (show 1 ≤ Module.finrank GeoField (MvPolynomial A GeoField ⧸ J) from
    Module.finrank_pos)

lemma min_point {z : Poly4} {x : Fin 4 → BaseField} {D : Ideal Poly5}
    (hd : D.IsPrime) (hdim : d5 D = 1) (hl : D ≤ point z x)
    {f : Poly5} (hp : f ∉ D) (hf : f ∈ point z x) :
    (D ⊔ Ideal.span {f}).IsMinimalPrime (point z x) := by
  refine ⟨⟨point_prime _ _,sup_le hl ((Ideal.span_singleton_le_iff_mem _).mpr hf)⟩,
    fun Q hq hle => ?_⟩
  by_contra hn
  have h1 := strict_dim hd hq.1 (lt_of_le_not_ge (le_sup_left.trans hq.2)
    (fun h => hp (h (hq.2 (Ideal.mem_sup_right (Ideal.subset_span rfl))))))
  have h2 := strict_dim hq.1 (point_prime _ _) (lt_of_le_not_ge hle hn)
  omega

lemma after_prime {P Q : Ideal Poly5} {D : Poly5} {d : ℕ}
    (hp : P.IsPrime) (hb : Bound P (d+1)) (hd : D ∉ P)
    (h : P ⊔ Ideal.span {D} ≤ Q) : Bound Q d := by
  have := hp
  have hr : IsLeftRegular (Ideal.Quotient.mk P D) :=
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hd)
  exact Bound.mono h (after_section hr hb)


abbrev Pt := Fin 4 → BaseField

lemma point_inj (z : Poly4) : Function.Injective (point z) := by
  intro x y h
  apply Koala7000.Bezout3Cap.pointKer4_injective
  exact (locus_comap z _).symm.trans ((congrArg (fun J : Ideal Poly5 => J.comap Polynomial.C) h).trans
    (locus_comap z _))

lemma points_mass {z : Poly4} {D : Ideal Poly5} (hd : D.IsPrime)
    (hdim : d5 D = 1) (hb : Bound D 1) (b : Shape) {i : Fin 5}
    (G : Finset Pt) (hG : ∀ x ∈ G, D ≤ point z x)
    {n : ℕ} (hn : 0 < n) {f : Poly5} (hfit : Fits b i (f^n))
    (hp : f ∉ D) (hf : ∀ x ∈ G, f ∈ point z x) :
    (n : ℚ) * G.card ≤ mass b D {i} := by
  classical
  have hn' : f ^ n ∉ D := fun h => hp (hd.mem_of_pow_mem n h)
  have hm (x : Pt) (hx : x ∈ G) : (D ⊔ Ideal.span {f ^ n}).IsMinimalPrime (point z x) :=
    min_point hd hdim (hG x hx) hn' ((point z x).pow_mem_of_mem (hf x hx) n hn)
  have hpay := divisor b D ∅ i hd (by simp) (by simpa using hb) _ hfit hn' G
    (point z) (fun _ => n) (point_inj z).injOn (fun x hx =>
      ⟨hm x hx,length_of_power (point_prime z x) hd (hG x hx) hp (hf x hx) n⟩)
  refine le_trans ?_ hpay
  calc
    (n : ℚ) * G.card = ∑ _ ∈ G, (n : ℚ) * 1 := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
      (mass_one b (after_prime (d := 0) hd hb hn' (hm x hx).le) (point_proper z x))
      (Nat.cast_nonneg _)

lemma points_one {z : Poly4} {D : Ideal Poly5} (hd : D.IsPrime)
    (hdim : d5 D = 1) (hb : Bound D 1) (b : Shape) {i : Fin 5}
    (G : Finset Pt) (hG : ∀ x ∈ G, D ≤ point z x)
    {f : Poly5} (hfit : Fits b i f)
    (hp : f ∉ D) (hf : ∀ x ∈ G, f ∈ point z x) :
    (G.card : ℚ) ≤ mass b D {i} := by
  simpa only [Nat.cast_one,one_mul] using points_mass hd hdim hb b G hG
    (n := 1) (f := f) (i := i) (by decide) (by rw [pow_one]; exact hfit) hp hf


end
end Koala7044.Five
