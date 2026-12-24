import ProximityPrize.SubmissionLower.BookLayerEdge7059
import ProximityPrize.SubmissionLower.BookLayerPile7059

set_option autoImplicit false
set_option Elab.async false

section LayerLight7059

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

open Koala7000.StaticDiff (staticJetPoint)

def value (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (q : Poly4) (γ : K) (i : ℕ) :=
  MvPolynomial.eval (staticJetPoint M F γ) (zCoeff i q)

def clear (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (q : Poly4) (γ : K) := ∃ i, value M F q γ i ≠ 0

lemma bright (hq : clear M F q γ) :
    Visible (Polynomial.C q) (mark M F γ) := by
  by_contra h
  obtain ⟨i,hi⟩ := hq
  have ht := blackout h i 0
  rw [Polynomial.coeff_C_zero] at ht
  exact hi (RingHom.mem_ker.mp ht)

lemma value_eq (q g : Poly4) (c : BaseField) (γ : K) (i : ℕ) :
    value M F (q + MvPolynomial.C c * g) γ i =
      value M F q γ i + c * value M F g γ i := by
  have hz : zCoeff i (q + MvPolynomial.C c * g) =
      zCoeff i q + MvPolynomial.C c * zCoeff i g := by
    apply MvPolynomial.ext
    intro m
    rw [coeff_zCoeff, MvPolynomial.coeff_add,MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_add,MvPolynomial.coeff_C_mul,coeff_zCoeff,coeff_zCoeff]
    split <;> simp
  simp only [value,hz,map_add,map_mul,MvPolynomial.eval_C]

lemma missed (h : clear M F q γ ∨ clear M F g γ) :
    ∃ a : BaseField, ∀ c, c ≠ a → clear M F (q + MvPolynomial.C c * g) γ := by
  obtain ⟨i,hi⟩ : ∃ i, value M F q γ i ≠ 0 ∨ value M F g γ i ≠ 0 := by
    rcases h with ⟨i,hi⟩|⟨i,hi⟩
    · exact ⟨i,.inl hi⟩
    exact ⟨i,.inr hi⟩
  refine ⟨-value M F q γ i / value M F g γ i,fun c hc => ⟨i,?_⟩⟩
  rw [value_eq]
  by_cases h₀ : value M F g γ i = 0
  · simpa only [h₀,mul_zero,add_zero] using hi.resolve_right (not_ne_iff.mpr h₀)
  intro he
  exact hc ((eq_div_iff h₀).mpr (eq_neg_of_add_eq_zero_right he))

lemma line (h : ∀ γ ∈ Δ, clear M F q γ ∨ clear M F g γ) :
    ∃ c, ∀ γ ∈ Δ, clear M F (q + MvPolynomial.C c * g) γ := by
  have hx := fun γ : Δ => missed (h γ γ.property)
  choose a ha using hx
  haveI : Infinite BaseField := Infinite.of_injective _ (IsFractionRing.injective (Polynomial L) BaseField)
  obtain ⟨c,hc⟩ := Infinite.exists_notMem_finset (univ.image a)
  exact ⟨c,fun γ hγ => ha ⟨γ,hγ⟩ c fun he =>
    hc (mem_image.mpr ⟨_,mem_univ _,he.symm⟩)⟩

end
end Koala7054.Layer

end LayerLight7059

section LayerOpen7059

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

def litSet (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (D w A r : ℕ) :=
  Γ.filter fun γ => ∃ q, Hold M F D w A r q ∧ clear M F q γ

lemma lighted (hq : Hold M F D w A r q) (hh : Δ ⊆ litSet M F D w A r) :
    ∃ g, Hold M F D w A r g ∧ ∀ γ ∈ Δ, clear M F g γ := by
  induction Δ using Finset.induction_on with
  | empty => exact ⟨q,hq,by simp⟩
  | insert γ Δ hγ ih =>
    obtain ⟨f,hf,h⟩ := ih ((subset_insert _ _).trans hh)
    obtain ⟨g,hg,hg'⟩ := (mem_filter.mp (hh (mem_insert_self _ _))).2
    have hl : ∀ β ∈ insert γ Δ, clear M F f β ∨ clear M F g β := by
      intro β hβ
      rcases mem_insert.mp hβ with rfl | hm
      · exact .inr hg'
      exact .inl (h _ hm)
    obtain ⟨c,hc⟩ := line hl
    exact ⟨_,hf.linear hg c,hc⟩

lemma dark (h : γ ∈ Γ \ litSet M F D w A r) (hq : Hold M F D w A r q) (i : ℕ) :
    zCoeff i q ∈ origin M F γ := by
  apply RingHom.mem_ker.mpr
  by_contra hn
  obtain ⟨hγ,hh⟩ := mem_sdiff.mp h
  exact hh (mem_filter.mpr ⟨hγ,q,hq,i,hn⟩)

lemma grant (hq : Hold M F D w A r q) (hΔ : Δ ⊆ Γ) (hg : ∀ γ ∈ Δ, clear M F q γ)
    (he : 0 < e) (hb : spend 47729 (3*M.overhead.toNat) e m ≤ r) :
    Grant M F Δ (Slim.box D w) A 0 e m (Polynomial.C q) := by
  refine ⟨⟨⟨by simp,?_⟩,?_⟩,fun _ hγ => bright (hg _ hγ)⟩
  · intro j
    cases j with
    | zero => rw [Polynomial.coeff_C_zero];exact hq.cap
    | succ j => simp [HasCap4]
  intro γ hγ l hl
  exact (reserve.budget (hq.deep _ (hΔ hγ)) he hb) l (Nat.lt_succ_of_le hl)

end
end Koala7054.Layer

end LayerOpen7059

section LayerShadow7059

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

def charge (T : ℚ) (s : Finset Poly4) : ℚ :=
  ∑ p ∈ s, amount (exactCap4 p) T

lemma shadow (hm : RangeOK M) (h : Room (Slim.box D w)) (ht : peak M ≤ T)
    (hk : Cstat (b7000+M.overhead.toNat) ≤ 542000) (hq : Hold M F D w A r q)
    (hz : z₁ = zCoeff i q) (hn : z₁ ≠ 0) (hw : weighted M z₁) (α : Factors z₁) :
    ((Γ \ litSet M F D w A r).card:ℚ) ≤
      charge T (fixed M F D w A r α.s) + 542000 * (J4 (Slim.box D w) : ℚ) := by
  let B := Γ \ litSet M F D w A r
  have hb : B ⊆ Γ := sdiff_subset
  have hc : HasCap4 z₁ (Slim.box D w,0) := hz.symm ▸ hasCap4_zCoeff hq.cap i
  have hu : ∀ γ ∈ B, ∃ p ∈ α.s, p ∈ origin M F γ := by
    intro γ hγ
    exact fact_hit α (origin.prime _ _ _) (hz.symm ▸ dark hγ hq i)
  have hl := element_cover α.s (fun p γ => p ∈ origin M F γ) (fun _ => (1:ℚ)) (by simp) hu
  simp only [sum_const,nsmul_eq_mul,mul_one] at hl
  refine hl.trans (le_trans ?_ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mass_ceiling h hn hc α) (by norm_num))))
  rw [charge,fixed,sum_filter,mul_sum,←sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  have hP := divides_cap hn hc (α.dvd hp)
  have hZ := isZFree_of_hasCap4 hP
  let Y₀ := B.filter fun γ => p ∈ origin M F γ
  have hs : Y₀ ⊆ B := filter_subset _ _
  have hi := α.irr _ hp
  have hg := term_nonneg h p
  split
  · refine (surface (F:=F) hm ht hk hi ((exact_le hn hc (α.dvd hp)).1.trans h.low |>.trans_lt
       (show 16000 < p7000 by decide)) hZ (hw _ hi (α.dvd hp)) (hs.trans hb)
       (fun _ hγ => RingHom.mem_ker.mp (mem_filter.mp hγ).2)).trans ?_
    exact le_add_of_nonneg_right (by positivity)
  · rename_i hf
    unfold forced at hf
    push Not at hf
    obtain ⟨f,hf,he⟩ := hf
    obtain ⟨j,hj⟩ := not_forall.mp (mt of_cols he)
    rw [zero_add]
    refine (h.pair (F:=F) hm hi hj (hasCap4_exactCap4 hZ)
      (hasCap4_zCoeff hf.cap j) hP (chamber4_exactCap4 p) (hs.trans hb)
      (fun _ hγ => ⟨(mem_filter.mp hγ).2,dark (hs hγ) hf j⟩)).trans ?_
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hg
      (by exact_mod_cast α.pos _ hp)) (by norm_num)

end
end Koala7054.Layer

end LayerShadow7059

section LayerSquare7059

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

def rate (C : Cap4) := slope C.1 C.2.2.2 / power C
def belt (C : Cap4) := rise C.1 C.2.2.2 / power C
def quad (C : Cap4) (T : ℚ) :=
  600000 / (rate C)^2 + 2 * T / (rate C * (rate C + 2 * belt C))

def price (G B x : ℚ) := G*x^3 + B*x^2

lemma extra_bound {P₀ : Cap4} (ha : 0 < rate C) (hb : 0 < belt C)
    (ht : 0 ≤ T) (hp : Chamber4 P₀) :
    extra P₀ P₀ T ≤ quad C T * (stake C P₀)^2 := by
  let d : ℚ := P₀.1
  let t : ℚ := P₀.2.1
  let w : ℚ := P₀.2.2.2
  let a := rate C
  let b := belt C
  have he : stake C P₀ = a*d+b*w := by
    unfold stake share a b d w rate belt
    ring
  have hw : t ≤ w := Nat.cast_le.mpr ((le_max_left _ _).trans hp.2.2.1)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hu : 0 ≤ w := Nat.cast_nonneg _
  have ht0 : 0 ≤ t := Nat.cast_nonneg _
  have h₁ : 600000*d*d ≤ 600000/a^2 * (a*d+b*w)^2 := by
    have hh : a*d ≤ a*d+b*w := le_add_of_nonneg_right (mul_nonneg hb.le hu)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos ha 2)).mpr
    linarith only [pow_le_pow_left₀ (mul_nonneg ha.le hd) hh 2]
  have h₂ : 2*T*(t*(2*d-t)) ≤ 2*T/(a*(a+2*b))*(a*d+b*w)^2 := by
    have hab : 0 < a*(a+2*b) := mul_pos ha (by linarith)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hab).mpr
    have hle : a*d+b*t ≤ a*d+b*w := by linarith [mul_le_mul_of_nonneg_left hw hb.le]
    have hsq1 : (a*d+b*t)^2 ≤ (a*d+b*w)^2 :=
      pow_le_pow_left₀ (add_nonneg (mul_nonneg ha.le hd) (mul_nonneg hb.le ht0)) hle 2
    have hident : (a*d+b*t)^2 - t*(2*d-t)*(a*(a+2*b)) = (a*(d-t)-b*t)^2 := by ring
    have hh : t*(2*d-t)*(a*(a+2*b)) ≤ (a*d+b*w)^2 := by
      linarith only [hsq1, hident, sq_nonneg (a*(d-t)-b*t)]
    have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*T by linarith)
    have hre : 2*T*(t*(2*d-t))*(a*(a+2*b)) = 2*T*(t*(2*d-t)*(a*(a+2*b))) := by ring
    linarith only [hm, hre]
  rw [extra,square_P,he,quad,add_mul]
  exact add_le_add h₁ h₂

structure Tariff (C : Cap4) (T G₀ G₂ : ℚ) : Prop where
  ok : Chamber4 C
  pos : 0 < C.2.2.2
  a : 0 < rate C
  b : 0 < belt C
  t : 0 ≤ T
  g : G C T ≤ G₀
  q : quad C T ≤ G₂

lemma Tariff.ceiling (h : Tariff C T G₀ G₂) (p : Poly4) :
    amount (exactCap4 p) T ≤ price G₀ G₂ (stake C (exactCap4 p)) :=
  add_le_add
    ((stake_bound h.ok h.pos h.t (chamber4_exactCap4 p)).trans
      (mul_le_mul_of_nonneg_right h.g (pow_nonneg (stake_pos h.ok _) _)))
    ((extra_bound h.a h.b h.t (chamber4_exactCap4 p)).trans
      (mul_le_mul_of_nonneg_right h.q (sq_nonneg _)))

end
end Koala7054.Layer

end LayerSquare7059

section LayerChange7059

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

variable {H B₁ x₁ y₁ z₂ : ℚ}

lemma price_add (hg : 0 ≤ G₀) (hb : 0 ≤ G₂) (hx : 0 ≤ x₁) (hy : 0 ≤ y₁) :
    price G₀ G₂ x₁ + price G₀ G₂ y₁ ≤ price G₀ G₂ (x₁+y₁) := by
  unfold price
  linarith only [show 0 ≤ G₀*x₁*y₁*(x₁+y₁) by positivity,
    show 0 ≤ G₂*x₁*y₁ by positivity]

lemma coins_nn (hc : Chamber4 C) (s : Finset Poly4) : 0 ≤ coins C s :=
  sum_nonneg fun _ _ => stake_pos hc _

lemma charge_nn (ht : 0 ≤ T) (s : Finset Poly4) : 0 ≤ charge T s := by
  refine sum_nonneg fun p _ => ?_
  have hn : (0:ℚ) ≤ J4 (exactCap4 p) := by exact_mod_cast J4_nonneg (chamber4_exactCap4 p)
  exact add_nonneg (by positivity) (extra_nn (chamber4_exactCap4 p) ht (chamber4_exactCap4 p))

lemma total_charge (h : Tariff C T G₀ G₂) (s : Finset Poly4) :
    charge T s ≤ price G₀ G₂ (coins C s) := by
  have hg := (G_pos h.ok h.pos h.t).trans h.g
  have hb : 0 ≤ G₂ := by
    apply le_trans _ h.q
    have := h.t
    have := h.a
    have := h.b
    unfold quad
    positivity
  induction s using Finset.induction_on with
  | empty => simp [charge,coins,price]
  | insert p s hp ih =>
    have ht : charge T (insert p s) = amount (exactCap4 p) T + charge T s :=
      sum_insert hp
    have hu : coins C (insert p s) = stake C (exactCap4 p) + coins C s :=
      sum_insert hp
    rw [ht,hu]
    exact (add_le_add (h.ceiling p) ih).trans (price_add hg hb (stake_pos h.ok _) (coins_nn h.ok _))

lemma change_bound (h : Tariff C T G₀ G₂) {s' : Finset Poly4} (hs : s ⊆ s') :
    coins C s ≤ coins C s' ∧ charge T s ≤ charge T s' ∧
    charge T s' - charge T s ≤ price G₀ G₂ (coins C s' - coins C s) := by
  have h₁ : coins C (s' \ s) + coins C s = coins C s' := sum_sdiff hs
  have h₂ : charge T (s' \ s) + charge T s = charge T s' := sum_sdiff hs
  rw [←h₁,←h₂,add_sub_cancel_right,add_sub_cancel_right]
  exact ⟨le_add_of_nonneg_left (coins_nn h.ok _),
    le_add_of_nonneg_left (charge_nn h.t _),total_charge h _⟩

end
end Koala7054.Layer

end LayerChange7059

section LayerTangent7059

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

variable {G₀ G₂ X₀ X₁ X₂ Y₀ Y₁ d₀ d₁ e₀ e₁ C₀ C₁ z₀ z₁ m₀ m₁ : ℚ}

def tangent (G B x : ℚ) := 3*G*x^2 + 2*B*x

lemma bend (hg : 0 ≤ G₀) (hb : 0 ≤ G₂) (hx : 0 ≤ X₀) (hy : 0 ≤ Y₀) :
    price G₀ G₂ X₀ + tangent G₀ G₂ X₀ * (Y₀-X₀) ≤ price G₀ G₂ Y₀ := by
  have h : 0 ≤ (G₀*(2*X₀+Y₀)+G₂)*(Y₀-X₀)^2 := by positivity
  unfold tangent price
  linarith only [h]

lemma price_strict (hg : 0 < G₀) (hb : 0 ≤ G₂) (hx : 0 ≤ X₀) (h : X₀ < Y₀) :
    price G₀ G₂ X₀ < price G₀ G₂ Y₀ := by
  have hs : 0 ≤ Y₀-X₀ := by linarith only [h]
  have ht := price_add hg.le hb hx hs
  rw [add_sub_cancel] at ht
  refine lt_of_lt_of_le (lt_add_of_pos_right _ ?_) ht
  unfold price
  have : 0 < Y₀-X₀ := sub_pos.mpr h
  positivity

lemma transfer (ha : 0 < m₀) (hc : 0 ≤ X₁) (ht : m₀*Y₁ ≤ X₀*m₁) :
    Y₁*X₁ ≤ X₀*(m₁*X₁/m₀) := by
  rw [←mul_div_assoc]
  apply (le_div_iff₀ ha).mpr
  linarith only [mul_le_mul_of_nonneg_right ht hc]

lemma corners (hg : 0 ≤ G₀) (hb : 0 ≤ G₂)
    (hx : 0 ≤ X₀) (hy : 0 ≤ Y₀) (hd : 0 ≤ d₀) (hl : d₀ ≤ X₀)
    (ha : 0 < m₀) (hc : 0 < m₁) :
    price G₀ G₂ X₀ + price G₀ G₂ Y₀ ≤ price G₀ G₂ (X₀ + m₁*Y₀/m₀) ∨
    price G₀ G₂ X₀ + price G₀ G₂ Y₀ ≤
       price G₀ G₂ d₀ + price G₀ G₂ (Y₀ + m₀*(X₀-d₀)/m₁) := by
  have hz : price G₀ G₂ 0 = 0 := by simp [price]
  rcases le_total (m₀*tangent G₀ G₂ Y₀) (tangent G₀ G₂ X₀*m₁) with h|h
  · left
    have hq := bend hg hb hx (show 0 ≤ X₀+m₁*Y₀/m₀ by positivity)
    have hp := bend hg hb hy (le_refl 0)
    linarith only [hq,hp,hz,transfer ha hy h]
  · right
    have hh : 0 ≤ X₀-d₀ := sub_nonneg.mpr hl
    have hp := bend hg hb hy (show 0 ≤ Y₀+m₀*(X₀-d₀)/m₁ by positivity)
    have hi : m₁*tangent G₀ G₂ X₀ ≤ tangent G₀ G₂ Y₀*m₀ := by linarith only [h]
    linarith only [hp,bend hg hb hx hd,transfer hc hh hi]

end
end Koala7054.Layer

end LayerTangent7059

section LayerCarry7059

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

variable {G₀ G₂ X₀ X₁ X₂ Y₀ Y₁ d₀ d₁ e₀ e₁ C₀ C₁ z₀ z₁ m₀ m₁ : ℚ}

def stepFee (G B z f m z' f' : ℚ) :=
  ∃ d : ℚ, 0 ≤ d ∧ f' ≤ f + m*d ∧ z + price G B d ≤ z'

def carried (G B z f m t c : ℚ) :=
  ∃ x : ℚ, 0 ≤ x ∧ t ≤ z + price G B x ∧ f + m*x ≤ c

variable {b₀ b₁ f₀ f₁ w₀ w₁ : ℚ}

lemma stepFee.id (G B z f m : ℚ) : stepFee G B z f m z f :=
  ⟨0,le_rfl,by simp,by simp [price]⟩

lemma paid (hg : 0 < G₀) (hb : 0 ≤ G₂) (hd : stepFee G₀ G₂ z₀ f₀ m₀ z₁ f₁)
    (hm : 0 ≤ m₀) (hy : z₁ ≤ b₀) (hc : carried G₀ G₂ z₀ f₀ m₀ b₀ C₀) :
    f₁ ≤ C₀ := by
  obtain ⟨x,hx,hu,hv⟩ := hc
  obtain ⟨d,hn,hf,h⟩ := hd
  have hdx : d ≤ x := by
    by_contra! hlt
    linarith only [price_strict hg hb hx hlt,hu,h,hy]
  exact hf.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hdx hm)).trans hv)

lemma advance (hg : 0 < G₀) (hb : 0 ≤ G₂) (hd : stepFee G₀ G₂ z₀ f₀ m₀ z₁ f₁)
    (ha : 0 < m₀) (hm : 0 < m₁) (hy : z₁ ≤ b₀) (hc : carried G₀ G₂ z₀ f₀ m₀ b₀ C₀)
    (hw : 0 ≤ w₀) (ht : b₁ - b₀ ≤ price G₀ G₂ w₀) (he : C₀ + m₁*w₀ ≤ C₁) :
    carried G₀ G₂ z₀ f₀ m₀ b₁ C₁ ∨ carried G₀ G₂ z₁ f₁ m₁ b₁ C₁ := by
  obtain ⟨x,hx,hu,hv⟩ := hc
  obtain ⟨d,hn,hf,h⟩ := hd
  have hdx : d ≤ x := by
    by_contra! hlt
    linarith only [price_strict hg hb hx hlt,hu,h,hy]
  rcases corners hg.le hb hx hw hn hdx ha hm with hij|hij
  · left
    refine ⟨x+m₁*w₀/m₀,by positivity,by linarith only [hu,ht,hij],?_⟩
    rw [mul_add,mul_div_cancel₀ _ ha.ne']
    linarith only [hv,he]
  · right
    have := sub_nonneg.mpr hdx
    refine ⟨w₀+m₀*(x-d)/m₁,by positivity,by linarith only [hu,ht,hij,h],?_⟩
    rw [mul_add,mul_div_cancel₀ _ hm.ne']
    linarith only [hv,he,hf]

end
end Koala7054.Layer

end LayerCarry7059

section LayerPath7059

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

variable {G₀ G₂ X₀ X₁ X₂ Y₀ Y₁ d₀ d₁ e₀ e₁ C₀ C₁ z₀ z₁ m₀ m₁ : ℚ}

open Roof
variable {T : ℚ} {C : Cap4} {f₀ b₀ c₀ : ℕ → ℚ} {sets : ℕ → Finset Poly4}

def weight (n i : ℕ) : ℚ := (n:ℚ) - i

def based (s : ℕ → Finset Poly4) : ℕ → Finset Poly4
  | 0 => ∅
  | i+1 => s i

def reach (C : Cap4) (n : ℕ) (s : ℕ → Finset Poly4) (i : ℕ) :=
  (∑ j ∈ range i, coins C (s j)) + weight n i * coins C (based s i)

def SafeFee (G B : ℚ) (n : ℕ) (b f : ℕ → ℚ) :=
  b 0 = 0 ∧ f 0 = 0 ∧
    ∀ j ≤ n, ∀ i < j, stepFee G B (b i) (f i) (weight n i) (b j) (f j)

lemma wpos (h : i < n) : 0 < weight n i := sub_pos.mpr (Nat.cast_lt.mpr h)

lemma sets_up (h : Monotone sets) (i : ℕ) : based sets i ⊆ based sets (i+1) := by
  cases i with
  | zero => exact empty_subset _
  | succ i => exact h (Nat.le_succ i)

lemma shift_reach (C : Cap4) (n i : ℕ) (s : ℕ → Finset Poly4) :
    reach C n s i + weight n i * (coins C (based s (i+1)) - coins C (based s i)) =
      reach C n s (i+1) := by
  simp only [reach,weight,sum_range_succ,based]
  push_cast
  ring

lemma Tariff.posG (h : Tariff C T G₀ G₂) : 0 < G₀ := by
  apply lt_of_lt_of_le _ h.g
  have := power_pos h.ok h.pos
  have := h.t
  unfold G
  positivity

lemma Tariff.posB (h : Tariff C T G₀ G₂) : 0 ≤ G₂ := by
  apply le_trans _ h.q
  have := h.a
  have := h.b
  have := h.t
  unfold quad
  positivity

lemma SafeFee.edge (h : SafeFee G₀ G₂ n b₀ f₀) (hi : i ≤ j) (hj : j ≤ n) :
    stepFee G₀ G₂ (b₀ i) (f₀ i) (weight n i) (b₀ j) (f₀ j) := by
  rcases hi.eq_or_lt with rfl|h'
  · exact stepFee.id ..
  exact h.2.2 _ hj _ h'

lemma SafeFee.walk (h : SafeFee G₀ G₂ n b₀ f₀)
    (ht : Tariff C T G₀ G₂) (hm : Monotone sets)
    (hu : ∀ i < n, b₀ (i+1) ≤ charge T (sets i)) (hj : j ≤ n) :
    ∃ i ≤ j, carried G₀ G₂ (b₀ i) (f₀ i) (weight n i)
      (charge T (based sets j)) (reach C n sets j) := by
  induction j with
  | zero =>
    exact ⟨0,le_rfl,0,le_rfl,by simp [based,charge,price,h.1],
      by simp [h.2.1,reach,based,coins]⟩
  | succ j ih =>
    obtain ⟨i,hi,hc⟩ := ih (by omega)
    have hh : b₀ j ≤ charge T (based sets j) := by
      cases j with
      | zero => simp [based,charge,h.1]
      | succ j => exact hu _ (by omega)
    obtain ⟨hx,_,hy⟩ := change_bound ht (sets_up hm j)
    rcases advance ht.posG ht.posB (h.edge hi (by omega)) (wpos (by omega)) (wpos hj)
        hh hc (sub_nonneg.mpr hx) hy (shift_reach _ _ _ _).le with hn | hn
    · exact ⟨i,by omega,hn⟩
    exact ⟨j,by omega,hn⟩

theorem SafeFee.sound (h : SafeFee G₀ G₂ n b₀ f₀)
    (ht : Tariff C T G₀ G₂) (hm : Monotone sets)
    (hu : ∀ i < n, b₀ (i+1) ≤ charge T (sets i)) :
    f₀ n ≤ ∑ i ∈ range n, coins C (sets i) := by
  obtain ⟨i,hi,hc⟩ := h.walk ht hm hu le_rfl
  have hh : b₀ n ≤ charge T (based sets n) := by
    cases n with
    | zero => simp [based,charge,h.1]
    | succ n => exact hu _ (by omega)
  have hp : 0 ≤ weight n i := sub_nonneg.mpr (Nat.cast_le.mpr hi)
  have hq := paid ht.posG ht.posB (h.edge hi le_rfl) hp hh hc
  simpa only [reach,weight,sub_self,zero_mul,add_zero] using hq

end
end Koala7054.Layer

end LayerPath7059
