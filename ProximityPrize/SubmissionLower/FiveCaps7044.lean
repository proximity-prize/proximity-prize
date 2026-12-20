import ProximityPrize.SubmissionLower.FiveBox7044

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

structure Size (F : Poly5) (c : Class4) (b : ℕ) : Prop where
  deg : F.natDegree ≤ b
  cap : ∀ j, HasCap4 (F.coeff j) c

variable {F G : Poly5} {c d : Class4} {b k : ℕ}

lemma Size.mono (hf : Size F c b) (hc : leClass4 c d) (hb : b ≤ k) : Size F d k :=
  ⟨hf.deg.trans hb,fun j => hasCap4_mono hc (hf.cap j)⟩

lemma Size.mul (hf : Size F c b) (hg : Size G d k) : Size (F*G) (addClass4 c d) (b+k) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hf.deg hg.deg),fun j => ?_⟩
  rw [Polynomial.coeff_mul]
  exact hasCap4_sum _ _ fun i _ => hasCap4_mul (hf.cap _) (hg.cap _)

lemma Size.pow (hf : Size F c b) (n : ℕ) : Size (F^n) (scaleClass4 n c) (n*b) := by
  induction n with
  | zero =>
    rw [pow_zero]
    refine ⟨by simp,fun i => ?_⟩
    rw [Polynomial.coeff_one]
    split
    · simpa using hasCap4_C (scaleClass4 0 c) 1
    · exact hasCap4_zero _
  | succ n ih =>
    have he : addClass4 (scaleClass4 n c) c = scaleClass4 (n+1) c := by
      rcases c with ⟨⟨a,b,d,e⟩,m⟩
      simp [scaleClass4,scaleCap4,addClass4,addCap4,add_mul]
    rw [pow_succ,← he,add_mul,one_mul]
    exact ih.mul hf

lemma Size.deriv (hf : Size F c b) (r : ℕ) : Size (Polynomial.hasseDeriv r F) c b := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_,fun j => ?_⟩
  · rw [Polynomial.hasseDeriv_coeff]
    have := hf.deg
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (show F.natDegree < j+r by omega),mul_zero]
  · rw [Polynomial.hasseDeriv_coeff,← MvPolynomial.C_eq_natCast]
    exact hasCap4_C_mul _ (hf.cap _)

lemma Size.support (hf : Size F c b) : ∀ m ∈ (up F).support,
    m ∈ Support4Cap5 c + b • lastSlotSet := by
  classical
  intro m hm
  rw [F.as_sum_range_C_mul_X_pow,map_sum] at hm
  obtain ⟨i,hi,hm⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hm)
  rw [map_mul,map_pow,up_C,up_X,MvPolynomial.X_pow_eq_monomial] at hm
  obtain ⟨a,ha,l,hl,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
  have he : l = Finsupp.single (4 : Fin 5) i := by
    simpa [MvPolynomial.support_monomial] using hl
  have hd : i ≤ b := Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hf.deg
  refine ⟨a,?_,l,(last_interval b l).mpr ⟨i,hd,he⟩,rfl⟩
  change a ∈ (MvPolynomial.rename Fin.castSucc
    (MvPolynomial.map (algebraMap BaseField GeoField) (F.coeff i))).support at ha
  rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at ha
  obtain ⟨m,hm4,rfl⟩ := Finset.mem_image.mp ha
  rw [support4Cap5_eq_image]
  exact ⟨m,hf.cap i _ (MvPolynomial.support_map_subset _ _ hm4),rfl⟩

lemma Size.fits {cs : Fin 4 → Class4} {h : Fin 5 → ℕ} (hc : CoversCoords4 cs)
    (hh : 1 ≤ h 4) {i : Fin 4} (hf : Size F (cs i) b) (he : h i.castSucc = 2*b) :
    Fits (box cs h hc hh) i.castSucc F := by
  have hle : leClass4 (cs i) (scaleClass4 2 (cs i)) := by
    rcases cs i with ⟨⟨d,t,u,w⟩,a⟩
    unfold leClass4 leCap4 scaleClass4 scaleCap4; dsimp; omega
  change (∀ m ∈ (up F).support, m ∈ layers cs h i.castSucc) ∧
    (∀ m ∈ (up F ^ 2).support, m ∈ layers cs h i.castSucc)
  unfold layers
  rw [flat_first,family4_castSucc,he,← map_pow]
  exact ⟨(hf.mono hle (show b ≤ 2*b by omega)).support,(hf.pow 2).support⟩


end
end Koala7044.Five
