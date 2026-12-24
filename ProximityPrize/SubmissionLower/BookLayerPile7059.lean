import ProximityPrize.SubmissionLower.BookLayerEdge7059
import ProximityPrize.SubmissionLower.BookRectRoofSingle7054

set_option autoImplicit false
set_option Elab.async false

section LayerPile7059

set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer
noncomputable section

open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff polyCoeffDeriv_C polyCoeffDeriv_X)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map hasse2_natDegree_le grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 evalAt2_contact sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators

variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (jetPoint BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 specFrob aeval_jetPoint_specFrob hasseZ5)
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}

open Koala7000.FloorBeforeFrob (sourceToPoly5_ne_zero sourceToPoly5_caps)
open Koala7014.Bezout4Cap (cap4OfRow)
open Koala7000.IsolatedJet22J (p7000)
open Koala7000.StaticDiff (b7000 T7000)
open Koala7054.Columns


variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {γ : K} {D w S A B τ v W k r i j l t : ℕ}



open Koala7000.StaticSurface (embedL4 zvCoeff4 TrueWeightLT)
open Koala7000.StaticDiff (zCoeff hasCap4_zCoeff IsZFree)
open Koala7000.FloorBeforeFrob (zCoeff_coeff_sourceToPoly5 coeff_zvCoeff4 embedL4_injective)
open Koala7014.Bezout4Cap
open Contact
open scoped Pointwise

open Rect.Ladder.LocalCount
open Koala7000.StaticDiff (isZFree_of_hasCap4 isZFree_zCoeff sum_zCoeff_eq)
open Koala7000.StaticSurface (exactCap4 chamber4_exactCap4 hasCap4_exactCap4)
open Koala7000.FloorBeforeFrob (coeff_zCoeff emb34_coeff_poly4EquivPolyZ
  emb34_proj43_of_isZFree poly4EquivPolyZ_emb34)
open Koala7024.Contact (Factors factors_exist)
variable {q g f p₀ z₀ : Poly4} {c : BaseField} {x y : Jets5} {J : Ideal Jets5}
variable {Δ T₀ : Finset K} {C C₀ : Cap4}

variable {z₁ : Poly4} {α : Factors z₁} {t₀ : ℕ → ℕ}

open Roof
def pile (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (D w A : ℕ) (s : ℕ → ℕ) (n : ℕ) (a : Finset Poly4) :=
  ∏ p ∈ a, p ^ hits M F D w A s n p

lemma pile_live (α : Factors z₁) :
    pile M F D w A t₀ n α.s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (α.irr p hp).ne_zero

lemma pile_dvd (α : Factors z₁) (he : D < p7000)
    (hl : z₁ ≠ 0) (hz : HasCap4 z₁ (Slim.box D w,0))
    (hs : ∀ i, t₀ i + 47729 ≤ t₀ (i+1)) (hn : n ≤ p7000)
    (hr : t₀ n ≤ r + 47729) (hq : Hold M F D w A r q) (j : ℕ) :
    pile M F D w A t₀ n α.s ∣ zCoeff j q := by
  apply α.prod_dvd (Subset.refl _)
  intro p hp
  have hu := divides_cap hl hz (α.dvd hp)
  have ht : p.totalDegree < p7000 := (total_static hu).trans_lt he
  exact for_col (Koala7000.StaticDiff.isZFree_pow (isZFree_of_hasCap4 hu) _)
    (depth (α.irr _ hp) ht hs hn hr hq) _

def coins (C : Cap4) (s : Finset Poly4) := ∑ p ∈ s, stake C (exactCap4 p)

lemma pile_coins (α : Factors z₁) :
    stake C (exactCap4 (pile M F D w A t₀ n α.s)) =
      ∑ i ∈ range n, coins C (fixed M F D w A (t₀ i) α.s) := by
  unfold pile
  rw [←(stake_linear C).total _ _ (fun p hp => (α.irr _ hp).ne_zero)]
  simp only [hits,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp [coins,fixed,sum_filter,ite_mul]

lemma live_col (h : P ∈ Amb D w A k W) (hn : P ≠ 0) : ∃ i, col P i ≠ 0 := by
  apply Koala7000.StaticDiff.exists_zCoeff_ne_zero
  intro he
  exact sourceToPoly5_ne_zero hn ((constQ h).symm.trans (by rw [chooseQ,he,map_zero]))

lemma weighed (h : P ∈ Amb D w A (b7000+M.overhead.toNat) W) (hw : W ≤ p7000)
    (hl : col P i ≠ 0) : weighted M (col P i) := by
  have h0 : col P i = embedL4 (zvCoeff4 P i 0) := zCoeff_coeff_sourceToPoly5 ..
  have hz := isZFree_of_hasCap4 (col_cap h i)
  apply weighted_of_free hl hz hw
  have hn : zvCoeff4 P i 0 ≠ 0 := fun he => hl (by rw [h0,he,map_zero])
  have hk : 2 ≤ b7000+M.overhead.toNat := by have : b7000 = 131071 := rfl;omega
  exact Koala7000.StaticSurface.trueWeightLT_of_dvd_zvCoeff4 hk h hn hz hl h0.dvd

end
end Koala7054.Layer

end LayerPile7059
