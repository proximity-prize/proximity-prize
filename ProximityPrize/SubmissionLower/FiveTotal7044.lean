import ProximityPrize.SubmissionLower.FivePrice7044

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
open Koala7000.StaticDiff (mixedDeg4_comp_equiv natCast_ne_zero_baseField)
open Koala7014.CascadePair (mixedDeg4_surf_indep)
open Koala7014.CascadePair.Surface (md md_scale md_add swap)

local instance totalRing : CommRing Poly5 := inferInstance

def zpower : Poly4 := MvPolynomial.X 3 ^ p7000

lemma fat_ge (R : Class4) (g : ℕ) : leClass4 (scaleClass4 g R) (fat R g) := by
  simp [fat,leClass4,leCap4,addClass4,addCap4]

lemma graph_size (R : Class4) {g B : ℕ} (hg : 0 < g) (hb : 0 < B) :
    Size (graph zpower) (fat R g) (g*B) := by
  have hpow : HasCap4 zpower (fat R g) := hasCap4_mono
    (by simp [fat,leClass4,leCap4,addClass4,addCap4]) (hasCap4_pow hasCap4_X_3 _)
  unfold graph
  refine ⟨(Polynomial.natDegree_sub_le _ _).trans ?_,fun j => ?_⟩
  · rw [Polynomial.natDegree_X,Polynomial.natDegree_C,max_eq_left (Nat.zero_le 1)]
    exact Nat.mul_pos hg hb
  · rw [Polynomial.coeff_sub,Polynomial.coeff_C,Polynomial.coeff_X]
    apply hasCap4_sub
    · split
      · simpa using hasCap4_C (fat R g) 1
      · exact hasCap4_zero _
    · split
      · exact hpow
      · exact hasCap4_zero _

lemma size_fat {R : Class4} {g B : ℕ} {F : Poly5} (hg : 0 < g)
    (hf : Size F R B) : Size F (fat R g) (g*B) := by
  apply hf.mono _ (Nat.le_mul_of_pos_left B hg)
  have he : leClass4 R (scaleClass4 g R) := by
    unfold leClass4 leCap4 scaleClass4 scaleCap4
    exact ⟨⟨Nat.le_mul_of_pos_left _ hg,Nat.le_mul_of_pos_left _ hg,
      Nat.le_mul_of_pos_left _ hg,Nat.le_mul_of_pos_left _ hg⟩,Nat.le_mul_of_pos_left _ hg⟩
  exact leClass4_trans he (fat_ge R g)

lemma fits0 {R : Class4} {g B : ℕ} {F : Poly5} (hf : Size F (fat R g) (g*B)) :
    Fits (priceBox R B g) 0 F :=
  Size.fits (i := 0) (h := windows B g) (triple_covers R g) le_rfl hf rfl

lemma fits1 {R : Class4} {g B : ℕ} {F : Poly5} (hf : Size F R B) :
    Fits (priceBox R B g) 1 F :=
  Size.fits (i := 1) (h := windows B g) (triple_covers R g) le_rfl hf rfl

lemma fits2 {R : Class4} {g B : ℕ} {F : Poly5} (hf : Size F R B) :
    Fits (priceBox R B g) 2 F :=
  Size.fits (i := 2) (h := windows B g) (triple_covers R g) le_rfl hf rfl

lemma size_safe {R : Class4} {B : ℕ} {F : Poly5} (hf : Size F R B) (hb : B < p7000) :
    Safe F := by
  intro i hi hi'
  have hu := isUnit_iff_ne_zero.mpr (natCast_ne_zero_baseField hi (hi'.trans_lt (hf.deg.trans_lt hb)))
  simpa only [map_natCast] using (hu.map (algebraMap BaseField Poly5))

theorem point_charge {S : Ideal Poly4} {F F₀ : Poly5} {R : Class4} {B g : ℕ}
    (hs : S.IsPrime) (hd : DimLE4 S 2) (he : d4 S = 2)
    (hf : Polynomial.eval zpower F ∉ S) (hf₀ : Polynomial.eval zpower F₀ ∉ S)
    (hb : 0 < B) (hb' : B < p7000) (hg : 0 < g)
    (hr : Chamber4 R.1) (hF : Size F R B) (hF₀ : Size F₀ R B)
    (G : Finset Pt) (hbase : ∀ x ∈ G, S ≤ pointKer4 x)
    (hl : ∀ x ∈ G, ∃ j, F.coeff j ∉ pointKer4 x)
    (hv : ∀ x ∈ G, ∀ i ≤ g, Polynomial.eval zpower (Polynomial.hasseDeriv i F) ∈ pointKer4 x)
    (ha : ∀ x ∈ G, Polynomial.eval zpower F₀ ∈ pointKer4 x)
    (hx : ∀ x ∈ G, ∀ C : Ideal Poly4, (S ⊔ Ideal.span {Polynomial.eval zpower F₀}).IsMinimalPrime C →
      C ≤ pointKer4 x → ¬ ∀ i ≤ g, Polynomial.eval zpower (Polynomial.hasseDeriv i F) ∈ C) :
    (g : ℚ) * G.card ≤ 3*(g:ℚ)*B*md S R R + 2*(B:ℚ)*p7000*md S R UClass4 := by
  let p : Plan := ⟨S,zpower,F,F₀,g,priceBox R B g,hs,hd,he,hf,hf₀,hg,size_safe hF hb',
    fits2 hF,fun i => fits1 (hF.deriv i),
    fun i => fits0 (((hF.deriv i).pow g).mono (fat_ge R g) le_rfl),
    fits0 (graph_size R hg hb),fits0 (size_fat hg hF₀),fits1 hF₀⟩
  rw [← mass_formula hd hr B g]
  refine p.charge G ?_
  intro x h
  refine ⟨hbase x h,?_,hv x h,ha x h,hx x h⟩
  obtain ⟨i,hi⟩ := hl x h
  refine ⟨i,fun hm => hi ?_⟩
  have : Polynomial.C (F.coeff i) ∈ locus zpower (pointKer4 x) := hm
  rwa [mem_locus,Polynomial.eval_C] at this


end
end Koala7044.Five
