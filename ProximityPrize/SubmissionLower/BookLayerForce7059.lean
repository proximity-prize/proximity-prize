import ProximityPrize.SubmissionLower.BookLayerLight7059

set_option autoImplicit false
set_option Elab.async false

section LayerForce7059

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
open Koala7000.StaticDiff (staticJetPoint Cstat)
variable {T G₀ G₂ : ℚ} {s : Finset Poly4}

variable {a₁ b₁ f₁ : ℕ → ℚ} {u₁ u₂ : ℚ} {N : ℕ}

def Force (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (D w A : ℕ) (T : ℚ) (r : ℕ) (b : ℚ) :=
  ∀ q, Hold M F D w A r q → ∀ i, zCoeff i q ≠ 0 → weighted M (zCoeff i q) →
    ∀ α : Factors (zCoeff i q), b ≤ charge T (fixed M F D w A r α.s)

lemma Force.zero (ht : 0 ≤ T) : Force M F D w A T r 0 :=
  fun _ _ _ _ _ _ => charge_nn ht _

lemma Force.more (ht : 0 ≤ T) (h : Force M F D w A T r u₁) (hv : r ≤ v)
    (hb : u₂ ≤ u₁) : Force M F D w A T v u₂ := by
  intro q hq i hn hw α
  have hx := h q (hq.mono hv) i hn hw α
  have hk := fixed_mono (M:=M) (F:=F) (D:=D) (w:=w) (A:=A) α.s hv
  have hs := sum_sdiff (f:=fun p => amount (exactCap4 p) T) hk
  exact hb.trans (hx.trans ((le_add_of_nonneg_left (charge_nn ht _)).trans_eq hs))

lemma force_limit (hm : RangeOK M) (h : Room (Slim.box D w)) (ht : peak M ≤ T)
    (hk : Cstat (b7000+M.overhead.toNat) ≤ 542000) (hn : N < Γ.card)
    (hb : ∀ B : Finset K, B ⊆ Γ → ∀ g, Hold M F D w A r g →
        (∀ γ ∈ B, clear M F g γ) →
        (B.card:ℚ) + 542000 * (J4 (Slim.box D w) : ℚ) + u₁ ≤ N) :
    Force M F D w A T r u₁ := by
  intro q hq i hi hw α
  have hv := shadow hm h ht hk hq (i:=i) rfl hi hw α
  obtain ⟨g,hg,hl⟩ := lighted hq (Subset.refl _)
  have hs : litSet M F D w A r ⊆ Γ := filter_subset _ _
  have hd := hb _ hs _ hg hl
  have he := card_sdiff_add_card_eq_card hs
  have he' : ((Γ \ litSet M F D w A r).card:ℚ) + (litSet M F D w A r).card = Γ.card :=
    by exact_mod_cast he
  have hn' : (N:ℚ) < Γ.card := by exact_mod_cast hn
  linarith only [hv,hd,he',hn']

structure Test (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (D w A : ℕ) (T G₀ G₂ : ℚ) (r : ℕ) (z : ℚ) : Prop where
  path : ∃ t₀ : ℕ → ℕ, ∃ n : ℕ, ∃ b₁ f₁ : ℕ → ℚ,
    (∀ i, t₀ i + 47729 ≤ t₀ (i+1)) ∧ n ≤ p7000 ∧ t₀ n ≤ r + 47729 ∧
    (∀ i < n, Force M F D w A T (t₀ i) (b₁ (i+1))) ∧
    SafeFee G₀ G₂ n b₁ f₁ ∧ z ≤ f₁ n

end
end Koala7054.Layer

end LayerForce7059
