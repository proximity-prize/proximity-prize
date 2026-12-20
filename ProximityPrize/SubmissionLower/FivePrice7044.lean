import ProximityPrize.SubmissionLower.FiveGrowth7044
import ProximityPrize.SubmissionLower.FiveBudget7044
import ProximityPrize.SubmissionLower.FiveCaps7044
import ProximityPrize.SubmissionLower.SurfaceOrder7039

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

lemma pair_mass {S : Ideal Poly4} {A R : Class4} (hd : DimLE4 S 2)
    (ha : Chamber4 A.1) (hr : Chamber4 R.1) :
    let cs : Fin 4 → Class4 := ![A,R,R,unitClass4]
    mixedDeg4 cs S {1,2} = md S R R ∧ mixedDeg4 cs S {0,2} = md S A R ∧
    mixedDeg4 cs S {0,1} = md S A R := by
  intro cs
  have hcov (c : Class4) : leClass4 unitClass4 (addClass4 c unitClass4) := by
    simp [leClass4,leCap4,addClass4,addCap4]
  have h1 := mixedDeg4_surf_indep hd hr hr ha chamber4_unit (hcov A)
  have h2 := mixedDeg4_surf_indep hd ha hr hr chamber4_unit (hcov R)
  constructor
  · let e : Fin 4 ≃ Fin 4 := ⟨![0,2,3,1],![0,3,1,2],
      by intro i; fin_cases i <;> rfl,by intro i; fin_cases i <;> rfl⟩
    have he := mixedDeg4_comp_equiv e ![A,unitClass4,R,R] S {2,3}
    rw [show (![A,unitClass4,R,R] : Fin 4 → Class4) ∘ e = cs by funext i; fin_cases i <;> rfl,
      show ({2,3} : Finset (Fin 4)).map e.symm.toEmbedding = {1,2} by decide] at he
    exact he.trans h1.symm
  constructor
  · let e : Fin 4 ≃ Fin 4 := ⟨![2,0,3,1],![1,3,0,2],
      by intro i; fin_cases i <;> rfl,by intro i; fin_cases i <;> rfl⟩
    have he := mixedDeg4_comp_equiv e ![R,unitClass4,A,R] S {2,3}
    rw [show (![R,unitClass4,A,R] : Fin 4 → Class4) ∘ e = cs by funext i; fin_cases i <;> rfl,
      show ({2,3} : Finset (Fin 4)).map e.symm.toEmbedding = {0,2} by decide] at he
    exact he.trans h2.symm
  · let e : Fin 4 ≃ Fin 4 := ⟨![2,3,0,1],![2,3,0,1],
      by intro i; fin_cases i <;> rfl,by intro i; fin_cases i <;> rfl⟩
    have he := mixedDeg4_comp_equiv e ![R,unitClass4,A,R] S {2,3}
    rw [show (![R,unitClass4,A,R] : Fin 4 → Class4) ∘ e = cs by funext i; fin_cases i <;> rfl,
      show ({2,3} : Finset (Fin 4)).map e.symm.toEmbedding = {0,1} by decide] at he
    exact he.trans h2.symm

def fat (R : Class4) (g : ℕ) := addClass4 (scaleClass4 g R) (scaleClass4 p7000 UClass4)

def triple (R : Class4) (g : ℕ) : Fin 4 → Class4 := ![fat R g,R,R,unitClass4]

def windows (B g : ℕ) : Fin 5 → ℕ := ![2*(g*B),2*B,2*B,0,1]

lemma triple_covers (R : Class4) (g : ℕ) : CoversCoords4 (triple R g) :=
  coversCoords4_of_unit (i := 3) (leClass4_refl _)

def priceBox (R : Class4) (B g : ℕ) := box (triple R g) (windows B g) (triple_covers _ _) le_rfl

lemma mass_formula {S : Ideal Poly4} {R : Class4} (hd : DimLE4 S 2)
    (hr : Chamber4 R.1) (B g : ℕ) :
    mass (priceBox R B g) (S.map Polynomial.C) {0,1,2} =
      3*(g:ℚ)*B*md S R R + 2*(B:ℚ)*p7000*md S R UClass4 := by
  have ha : Chamber4 (fat R g).1 :=
    chamber4_add (chamber4_scale hr g) (chamber4_scale chamber4_U _)
  obtain ⟨h0,h1,h2⟩ := pair_mass hd ha hr
  rw [priceBox,cylinder_mass _ _ hd,triple,h0,h1,h2,swap S (fat R g) R,fat,
    md_add hd hr (chamber4_scale hr g) (chamber4_scale chamber4_U _),
    md_scale hd hr hr,md_scale hd hr chamber4_U]
  simp only [show windows B g 0 = 2*(g*B) by rfl,show windows B g 1 = 2*B by rfl,
    show windows B g 2 = 2*B by rfl,Nat.cast_mul,Nat.cast_ofNat]
  ring


end
end Koala7044.Five
