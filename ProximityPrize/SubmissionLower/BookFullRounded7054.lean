import ProximityPrize.SubmissionLower.BookFullClipped7054
import ProximityPrize.SubmissionLower.BookRectMetricViewHorizon7054
import ProximityPrize.SubmissionLower.BookFullSingle7054

set_option autoImplicit false
set_option Elab.async false

section FullRounded7054

set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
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


theorem rounded_window {u del} (M : P1.ModelAt 35523 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178846 M Γ) (hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 3809)
    {D w S A B g f v q₀ : ℕ}
    (hq : 0 < q₀) (he : 0 < e)
    (hm : spend (47777+M.overhead.toNat) (3*M.overhead.toNat) e q₀ m ≤ v)
    (hv : v < S*178846+2*M.overhead.toNat*(D+w))
    (hp : Budget M.overhead.toNat S 178846 (b7000+M.overhead.toNat) D w w (w/2)
      g f A B (v)) :
    Window (dense M F Γ (cap4OfRow D w w (w/2), A) B e q₀ m) g f := by
  set h := M.overhead.toNat
  have hhlo : 0 < h := by omega
  have hhhi : h < K1.p := by change h < 2130706433;omega
  obtain ⟨Dpole, ⟨Crt⟩, hnode, hres⟩ := Lower6960.Far7000PoleChart.of_family M F
  let wordL : I → L := fun i => algebraMap K L (M.word i)
  have hdeg_mark : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ b7000 + h := by
    intro γ hγ
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hhits_mark : ∀ γ (hγ : γ ∈ Γ), ∀ j ∈ (F.mark γ hγ).bad.support,
      (liftPoly (F.scalar γ)).eval (nodeL j) = wordL j := by
    intro γ hγ j hj
    dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ hγ).scalar_hits j hj]

  obtain ⟨P,hpne,hamb,hphys,h0,h1⟩ := two_donor hhlo hhhi Dpole Crt wordL S 178846
    (b7000+h) D w w (w/2) g f A B (v) hp
  have hall (a : ℕ) (ha : a ≤ g) (b : ℕ) (hb : b ≤ f) :
      sourceToPoly5 (mixed a b P) ∈ dense M F Γ (cap4OfRow D w w (w/2), A) B e q₀ m := by
    obtain ⟨hdeg,hcap⟩ := sourceToPoly5_caps
      (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ (mixed_amb hamb a b))
    apply dense_of_order ⟨hdeg,hcap⟩
    intro γ hγ i j d hd
    have hk : b7000 = 131071 := rfl
    apply two_order (τ:=47777+h) (v:=v) hamb (by omega) (by omega) hphys
      (hdeg_mark γ hγ) (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement
      (hhits_mark γ hγ) (hres γ hγ) hnode h0 h1 ha hb
    · omega
    · exact le_of_eq (Nat.sub_add_cancel hv.le)
    · exact (spend.fits _ _ hq he (by omega)).trans hm
  refine ⟨_,sourceToPoly5_ne_zero hpne,hall 0 (Nat.zero_le _) 0 (Nat.zero_le _),?_⟩
  intro a ha b hb
  exact ⟨_,hall a ha b hb,entry_steps P a b⟩



end
end Koala7054.Contact

end FullRounded7054

section FullOneBudget7054

set_option maxHeartbeats 2000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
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
set_option maxSynthPendingDepth 16 in
theorem one_donor
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (word : I → L) (S T k D w t u g A v : ℕ)
    (hpos : 0 < ((A + 1 : ℤ) * (((S : ℤ) * T - (v:ℤ)) * triCount D w t u - (k : ℤ) * triDegreeSum D w t u +
        triIndexSum D w t u - (Fintype.card I : ℤ) * triRank S D w t u) +
      (h : ℤ) * ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g))) :
    ∃ P : Source2, P ≠ 0 ∧
      P ∈ TriWeightedAmbient D w t u A 0 k (S * T + h * (D + w) - v) ∧
      P ∈ physical2 word S ∧
      P ∈ singleBlockPoleSliceSpace Crt 0 (D + w) g := by
  let Amb := TriWeightedAmbient D w t u A 0 k (S * T + h * (D + w) - v)
  have ⟨hfin_Amb, hdim_Amb⟩ := triWeightedAmbient_finite_and_finrank D w t u A 0 k (S * T + h * (D + w) - v)
  have : Module.Finite L Amb := hfin_Amb
  let U1 : Submodule L Source2 := Amb ⊓ physical2 word S
  have hcodim1 := triPhysical_codim_le (S := S) (triWeightedAmbient_le_rect D w t u A 0 k (S * T + h * (D + w) - v)) word
  haveI : Module.Finite L U1 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU1_le : U1 ≤ TriRectAmbient D w t u A 0 :=
    inf_le_left.trans (triWeightedAmbient_le_rect D w t u A 0 k (S * T + h * (D + w) - v))
  have hcodim2 := singleBlockPole_codim_le hlo hhi Dpole Crt 0 (D + w) D w t u g A 0 hU1_le
  simp only [↓reduceIte, zero_add, one_mul] at hcodim2
  let U2 : Submodule L Source2 := U1 ⊓ singleBlockPoleSliceSpace Crt 0 (D + w) g
  have hU2_pos : 0 < Module.finrank L U2 := by
    set P0 := (A + 1) * pluckerU D w t u (D + w) g
    set G0 := pluckerG D w t u (D + w) g
    set M0 := (A + 1) * (D + w) * triCount D w t u
    have hbd : P0 - G0 ≤ M0 := by
      have h1 := simple_pole_kernel_finrank_ge L 0 A (D + w) D w t u g 0 1 0 one_ne_zero
      have ⟨hfin_s, hdim_s⟩ := singleSeedSlice_finite_and_finrank L 0 A (D + w) D w t u
      haveI := hfin_s
      exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
    have hsub_le : ((M0 - (P0 - G0) : ℕ) : ℤ) ≤
        ((A + 1 : ℤ) * (D + w) * triCount D w t u -
          ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g)) := by
      have hP0 : (P0 : ℤ) = (A + 1 : ℤ) * pluckerU D w t u (D + w) g := by simp [P0]
      have hM0 : (M0 : ℤ) = (A + 1 : ℤ) * (D + w) * triCount D w t u := by simp [M0]
      rw [← hP0, ← hM0]; omega
    have h1 : (Module.finrank L Amb : ℤ) ≤
        (Fintype.card I : ℤ) * ((A + 1 : ℤ) * triRank S D w t u) +
        (h : ℤ) * (((A + 1) * (D + w) * triCount D w t u -
          ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) +
        (Module.finrank L U2 : ℤ) := by
      have hc1 : (Module.finrank L Amb : ℤ) ≤
          (Fintype.card I : ℤ) * ((A + 1 : ℤ) * 1 * triRank S D w t u) + (Module.finrank L U1 : ℤ) := by
        exact_mod_cast hcodim1
      have hc2 : (Module.finrank L U1 : ℤ) ≤
          (h : ℤ) * (((A + 1) * (D + w) * triCount D w t u -
            ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) +
          (Module.finrank L U2 : ℤ) := by
        exact_mod_cast hcodim2
      linarith
    have h2 : (h : ℤ) * (((A + 1) * (D + w) * triCount D w t u -
          ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) ≤
        (h : ℤ) * ((A + 1 : ℤ) * (D + w) * triCount D w t u -
          ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g)) :=
      mul_le_mul_of_nonneg_left hsub_le (Nat.cast_nonneg h)
    have hdim_Amb' : ((A + 1 : ℤ) * (((S : ℤ) * T + (h : ℤ) * (D + w) - (v:ℤ)) * triCount D w t u -
        (k : ℤ) * triDegreeSum D w t u + triIndexSum D w t u)) ≤ (Module.finrank L Amb : ℤ) := by
      have hn : (S:ℤ)*T+(h:ℤ)*(D+w)-(v:ℤ) ≤ ((S*T+h*(D+w)-v:ℕ):ℤ) := by
        rw [show (S:ℤ)*T+(h:ℤ)*(D+w) = ((S*T+h*(D+w):ℕ):ℤ) by push_cast;rfl]
        omega
      simp only [Nat.cast_zero,zero_add,mul_one] at hdim_Amb
      apply le_trans _ hdim_Amb
      gcongr
    have hpos_U2 : (0 : ℤ) < (Module.finrank L U2 : ℤ) := by linarith
    exact_mod_cast hpos_U2
  have hnt : Nontrivial U2 := Module.nontrivial_of_finrank_pos hU2_pos
  obtain ⟨⟨P, hP⟩, hne⟩ := exists_ne (0 : U2)
  exact ⟨P, fun h0 => hne (Subtype.ext h0), hP.1.1, hP.1.2, hP.2⟩

end
end Koala7054.Contact

end FullOneBudget7054

section FullStored7054

set_option maxHeartbeats 820000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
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


variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {γ : K} {D w S A B τ v W : ℕ}


def singleBudget (h S k D w A v : ℕ) :=
  0 < ((A + 1 : ℤ) * (((S : ℤ) * 178846 - (v:ℤ)) * triCount D w w (w/2) -
    (k : ℤ) * triDegreeSum D w w (w/2) + triIndexSum D w w (w/2) -
      (Fintype.card I : ℤ) * triRank S D w w (w/2)) +
    (h : ℤ) * ((A + 1 : ℤ) * pluckerU D w w (w/2) (D + w) 0 - pluckerG D w w (w/2) (D + w) 0))

structure Stored (M : P1.ModelAt 35523 u del) {Γ : Finset K}
    (F : P1.FamilyAt 178846 M Γ) (D w A B τ v : ℕ) where
  code : Source2
  width : ℕ
  alive : code ≠ 0
  narrow : width ≤ p7000
  span : code ∈ TriWeightedAmbient D w w (w/2) A B (b7000+M.overhead.toNat) width
  credit : ∀ γ ∈ Γ, reserve (liftIdeal (mark M F γ)) τ (3*M.overhead.toNat) v (entry code)

lemma mixed_single {k : ℕ} (hp : P ∈ TriWeightedAmbient D w w (w/2) A 0 k W) (i j : ℕ) :
    mixed i (j+1) P = 0 := by
  have h₁ : (sourceToPoly5 (mixed i j P)).natDegree ≤ 0 :=
    (sourceToPoly5_caps (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ (mixed_amb hp i j))).1
  have h₂ := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h₁)
  have hv : entry (src 1 (mixed i j P)) = 0 := by
    rw [←label_v,entry,pack_v,h₂,Polynomial.derivative_C,map_zero]
  rw [mixed,Function.iterate_succ_apply']
  by_contra hn
  exact sourceToPoly5_ne_zero hn ((pack BaseField).injective (hv.trans (map_zero _).symm))

lemma no_second {k : ℕ} (hp : P ∈ TriWeightedAmbient D w w (w/2) A 0 k W) (i j : ℕ)
    (z : K) (σ : Polynomial L) (d : ℕ) : OrderAt (specialize (mixed i (j+1) P) z) σ d := by
  rw [mixed_single hp]
  simp [OrderAt,shiftJet,specialize]


end
end Koala7054.Contact

end FullStored7054

section FullRetain7054

set_option maxHeartbeats 1150000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Contact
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


variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {γ : K} {D w S A B τ v W : ℕ}


theorem keep_one (hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 3809)
    (hv : v < S*178846+M.overhead.toNat*(D+w))
    (hW : S*178846+M.overhead.toNat*(D+w)-v ≤ p7000)
    (hp : singleBudget M.overhead.toNat S (b7000+M.overhead.toNat) D w A v) :
    Nonempty (Stored M F D w A 0 47777 v) := by
  set h := M.overhead.toNat
  have hhlo : 0 < h := by omega
  have hhhi : h < K1.p := by change h < 2130706433;omega
  obtain ⟨Dpole, ⟨Crt⟩, hnode, hres⟩ := Lower6960.Far7000PoleChart.of_family M F
  let wordL : I → L := fun i => algebraMap K L (M.word i)
  have hdeg_mark : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ b7000 + h := by
    intro γ hγ
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hhits_mark : ∀ γ (hγ : γ ∈ Γ), ∀ j ∈ (F.mark γ hγ).bad.support,
      (liftPoly (F.scalar γ)).eval (nodeL j) = wordL j := by
    intro γ hγ j hj
    dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ hγ).scalar_hits j hj]


  obtain ⟨P,hpne,hamb,hphys,h0⟩ := one_donor hhlo hhhi Dpole Crt wordL S 178846
    (b7000+h) D w w (w/2) 0 A v hp
  refine ⟨P,_,hpne,hW,hamb,?_⟩
  intro γ hγ
  apply reserve.of_motion (by omega)
  intro i j d hd
  refine ⟨_,(entry_steps P i j).symm,?_⟩
  cases j with
  | succ j => exact no_second hamb i j _ _ _
  | zero =>
    have hk : b7000 = 131071 := rfl
    apply one_order (τ:=47777) (v:=v) hamb (by omega) (by omega) hphys
      (hdeg_mark γ hγ) (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement
      (hhits_mark γ hγ) (hres γ hγ) hnode h0
    · omega
    · exact le_of_eq (Nat.sub_add_cancel hv.le)
    · exact hd

theorem keep_two (hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 3809)
    (hv : v < S*178846+2*M.overhead.toNat*(D+w))
    (hW : S*178846+2*M.overhead.toNat*(D+w)-v ≤ p7000)
    (hp : Budget M.overhead.toNat S 178846 (b7000+M.overhead.toNat) D w w (w/2) 0 0 A A v) :
    Nonempty (Stored M F D w A A (47777+M.overhead.toNat) v) := by
  set h := M.overhead.toNat
  have hhlo : 0 < h := by omega
  have hhhi : h < K1.p := by change h < 2130706433;omega
  obtain ⟨Dpole, ⟨Crt⟩, hnode, hres⟩ := Lower6960.Far7000PoleChart.of_family M F
  let wordL : I → L := fun i => algebraMap K L (M.word i)
  have hdeg_mark : ∀ γ ∈ Γ, (liftPoly (F.scalar γ)).natDegree ≤ b7000 + h := by
    intro γ hγ
    have hm := (F.mark γ hγ).scalar_degree
    rw [liftPoly, Polynomial.natDegree_map]
    rcases hm with h0 | hle
    · simp [h0]
    · have hk_val : (P1.k : ℤ) - 1 = (b7000 : ℤ) := by decide
      omega
  have hhits_mark : ∀ γ (hγ : γ ∈ Γ), ∀ j ∈ (F.mark γ hγ).bad.support,
      (liftPoly (F.scalar γ)).eval (nodeL j) = wordL j := by
    intro γ hγ j hj
    dsimp only [liftPoly, nodeL, wordL]
    rw [Polynomial.eval_map_apply, (F.mark γ hγ).scalar_hits j hj]


  obtain ⟨P,hpne,hamb,hphys,h0,h1⟩ := two_donor hhlo hhhi Dpole Crt wordL S 178846
    (b7000+h) D w w (w/2) 0 0 A A v hp
  refine ⟨P,_,hpne,hW,hamb,?_⟩
  intro γ hγ
  apply reserve.of_motion (by omega)
  intro i j d hd
  refine ⟨_,(entry_steps P i j).symm,?_⟩
  have hk : b7000 = 131071 := rfl
  exact two_order (r:=0) (l:=0) (τ:=47777+h) (v:=v) hamb (by omega) (by omega) hphys
    (hdeg_mark γ hγ) (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement
    (hhits_mark γ hγ) (hres γ hγ) hnode h0 h1 le_rfl le_rfl (by omega)
    (le_of_eq (Nat.sub_add_cancel hv.le)) hd


end
end Koala7054.Contact

end FullRetain7054
