import ProximityPrize.SubmissionLower.FractionWindow7063
import ProximityPrize.SubmissionLower.BookLayerLead7059

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4300000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer.Two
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


open Module
variable {ss tt : ℕ}

abbrev Ambient (D w A B k W : ℕ) := TriWeightedAmbient D w w (w/2) A B k W
abbrev row (U : Submodule L Source2) (D w A B k W r : ℕ) :=
  Ambient D w A B k (W-r) ⊓ U

/- Keep the full dimension surplus when both pole conditions are imposed. -/
set_option maxSynthPendingDepth 16 in
theorem account
    {h : ℕ} (hlo : 0 < h) (hhi : h < K1.p) (Dpole : PoleData h) (Crt : CRTLift Dpole)
    (word : I → L) (S T k D w t u g f A B v : ℕ)
    (hpos : 0 < ((A + 1 : ℤ) * (B + 1 : ℤ) *
        (((S : ℤ) * T - (v:ℤ)) * triCount D w t u - (k : ℤ) * triDegreeSum D w t u +
        triIndexSum D w t u - (Fintype.card I : ℤ) * triRank S D w t u) +
      (B + 1 : ℤ) * (h : ℤ) * ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) +
      (A + 1 : ℤ) * (h : ℤ) * ((B + 1 : ℤ) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f))) :
    (A+1)*(B+1)*triCount D w t u*v <
      Module.finrank L ↥(((TriWeightedAmbient D w t u A B k (S*T+2*h*(D+w)) ⊓ physical2 word S) ⊓
        singleBlockPoleSliceSpace Crt 0 (D+w) g) ⊓ singleBlockPoleSliceSpace Crt 1 (D+w) f) := by
  let Amb := TriWeightedAmbient D w t u A B k (S * T + 2 * h * (D + w))
  have ⟨hfin_Amb, hdim_Amb⟩ := triWeightedAmbient_finite_and_finrank D w t u A B k (S * T + 2 * h * (D + w))
  have : Module.Finite L Amb := hfin_Amb
  let U1 : Submodule L Source2 := Amb ⊓ physical2 word S
  have hcodim1 := triPhysical_codim_le (S := S) (triWeightedAmbient_le_rect D w t u A B k (S * T + 2 * h * (D + w))) word
  haveI : Module.Finite L U1 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU1_le : U1 ≤ TriRectAmbient D w t u A B :=
    inf_le_left.trans (triWeightedAmbient_le_rect D w t u A B k (S * T + 2 * h * (D + w)))
  have hcodim2 := singleBlockPole_codim_le hlo hhi Dpole Crt 0 (D + w) D w t u g A B hU1_le
  simp only [↓reduceIte] at hcodim2
  let U2 : Submodule L Source2 := U1 ⊓ singleBlockPoleSliceSpace Crt 0 (D + w) g
  haveI : Module.Finite L U2 := Module.Finite.of_injective (Submodule.inclusion inf_le_left)
    (Submodule.inclusion_injective inf_le_left)
  have hU2_le : U2 ≤ TriRectAmbient D w t u A B := inf_le_left.trans hU1_le
  have hcodim3 := singleBlockPole_codim_le hlo hhi Dpole Crt 1 (D + w) D w t u f A B hU2_le
  simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte] at hcodim3
  let U3 : Submodule L Source2 := U2 ⊓ singleBlockPoleSliceSpace Crt 1 (D + w) f
  have hsub (A g : ℕ) : (((A + 1) * (D + w) * triCount D w t u - ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) ≤
        ((A + 1 : ℤ) * (D + w) * triCount D w t u -
          ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g)) := by
    set P0 := (A + 1) * pluckerU D w t u (D + w) g
    set G0 := pluckerG D w t u (D + w) g
    set M0 := (A + 1) * (D + w) * triCount D w t u
    have hbd : P0 - G0 ≤ M0 := by
      have h1 := simple_pole_kernel_finrank_ge L 0 A (D + w) D w t u g 0 1 0 one_ne_zero
      have ⟨hfin_s, hdim_s⟩ := singleSeedSlice_finite_and_finrank L 0 A (D + w) D w t u
      haveI := hfin_s
      exact h1.trans ((Submodule.finrank_le _).trans_eq hdim_s)
    change ((M0 - (P0 - G0) : ℕ) : ℤ) ≤ _
    have hP0 : (P0 : ℤ) = (A + 1 : ℤ) * pluckerU D w t u (D + w) g := by simp [P0]
    have hM0 : (M0 : ℤ) = (A + 1 : ℤ) * (D + w) * triCount D w t u := by simp [M0]
    rw [← hP0, ← hM0]; omega
  have hU3_pos : (A+1)*(B+1)*triCount D w t u*v < Module.finrank L U3 := by
    have hc1 : (Module.finrank L Amb : ℤ) ≤
        (Fintype.card I : ℤ) * (((A + 1 : ℤ) * (B + 1 : ℤ)) * triRank S D w t u) + (Module.finrank L U1 : ℤ) := by
      exact_mod_cast hcodim1
    have hc2 : (Module.finrank L U1 : ℤ) ≤
        ((B + 1 : ℤ) * (h : ℤ)) * (((A + 1) * (D + w) * triCount D w t u -
          ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) +
        (Module.finrank L U2 : ℤ) := by
      exact_mod_cast hcodim2
    have hc3 : (Module.finrank L U2 : ℤ) ≤
        ((A + 1 : ℤ) * (h : ℤ)) * (((B + 1) * (D + w) * triCount D w t u -
          ((B + 1) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f) : ℕ) : ℤ) +
        (Module.finrank L U3 : ℤ) := by
      exact_mod_cast hcodim3
    have h2 : ((B + 1 : ℤ) * (h : ℤ)) * (((A + 1) * (D + w) * triCount D w t u -
          ((A + 1) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g) : ℕ) : ℤ) ≤
        ((B + 1 : ℤ) * (h : ℤ)) * ((A + 1 : ℤ) * (D + w) * triCount D w t u -
          ((A + 1 : ℤ) * pluckerU D w t u (D + w) g - pluckerG D w t u (D + w) g)) :=
      mul_le_mul_of_nonneg_left (hsub A g) (by positivity)
    have h3 : ((A + 1 : ℤ) * (h : ℤ)) * (((B + 1) * (D + w) * triCount D w t u -
          ((B + 1) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f) : ℕ) : ℤ) ≤
        ((A + 1 : ℤ) * (h : ℤ)) * ((B + 1 : ℤ) * (D + w) * triCount D w t u -
          ((B + 1 : ℤ) * pluckerU D w t u (D + w) f - pluckerG D w t u (D + w) f)) :=
      mul_le_mul_of_nonneg_left (hsub B f) (by positivity)
    push_cast at hdim_Amb
    have hpos_U3 : ((A+1:ℤ)*(B+1)*triCount D w t u*v) < (Module.finrank L U3 : ℤ) := by
      linarith only [hc1,hc2,hc3,h2,h3,hdim_Amb,hpos]
    exact_mod_cast hpos_U3
  exact hU3_pos

lemma down_amb (h : W ≤ v) : Ambient D w A B k W ≤ Ambient D w A B k v := by
  intro P hP x a u hn
  exact hP x a u (fun hx => hn ⟨hx.1,hx.2.1,hx.2.2.trans_le (Nat.add_le_add_right h _)⟩)

lemma empty_amb (hk : 2 ≤ k) (h : P ∈ Ambient D w A B k 0) : P = 0 := by
  ext x a u
  apply h
  intro hc
  have hu := Nat.mul_le_mul_left (grade2 x) hk
  have hv := hc.2.2
  unfold grade2 jetOrder2 at *
  omega

lemma tag_right {x : Index} {u : Tag} (h : P ∈ Ambient D w A B k (W+1))
    (ha : coeffAt2 P x a u ≠ 0) (hb : ¬triWeightedEligible D w w (w/2) A B k W x a u) :
    u 0 ≤ A ∧ u 1 ≤ B ∧ a + grade2 x * k = W + jetOrder2 x := by
  have hh : triWeightedEligible D w w (w/2) A B k (W+1) x a u := by
    by_contra hn
    exact ha (h _ _ _ hn)
  have hn : ¬ a+grade2 x*k < W+jetOrder2 x := fun he => hb ⟨hh.1,hh.2.1,he⟩
  have hd := hh.2.2
  exact ⟨hh.2.1.1,hh.2.1.2,by omega⟩

lemma row_gone {U : Submodule L Source2} (hk : 2 ≤ k) (h : W ≤ r) :
    row U D w A B k W r = ⊥ := by
  apply le_bot_iff.mp
  intro P hP
  have hu := hP.1
  rw [Nat.sub_eq_zero_of_le h] at hu
  exact (Submodule.mem_bot _).mpr (empty_amb hk hu)

lemma slot_sum {ι : Type} (s : Finset ι) (b : ι → BaseField) (q : ι → Poly5) (i j : ℕ)
    (h : ∑ l ∈ s, b l • q l = 0) :
    ∑ l ∈ s, b l • zCoeff i ((q l).coeff j) = 0 := by
  ext x
  have hz4 (y : Fin 4 →₀ ℕ) : (0 : Poly4).coeff y = 0 := rfl
  have hz5 : (0 : Poly5).coeff j = 0 := rfl
  have hh := congrArg (fun p : Poly5 => (p.coeff j).coeff (x + Finsupp.single 3 i)) h
  simp only [Polynomial.finsetSum_coeff,Polynomial.coeff_smul,hz5,
    MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,hz4] at hh
  by_cases hx : x 3 = 0
  · simpa only [MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,
      Koala7000.FloorBeforeFrob.coeff_zCoeff,ite_eq_left hx,hz4] using hh
  simp only [MvPolynomial.coeff_sum,MvPolynomial.coeff_smul,
    Koala7000.FloorBeforeFrob.coeff_zCoeff,ite_eq_right hx,smul_zero,sum_const_zero,hz4]

variable [Fintype ι] {f : ι → Source2}

private lemma free_of_sum {𝕂 V : Type} [Field 𝕂] [AddCommGroup V] [Module 𝕂 V] (v : ι → V)
    (h : ∀ c : ι → 𝕂, (∑ i, c i • v i) = 0 → ∀ i, c i = 0) : LinearIndependent 𝕂 v :=
  Fintype.linearIndependent_iff.mpr h

lemma relation (hf : ∀ i, f i ∈ Ambient D w A B k (W+1)) (b : ι → Polynomial L)
    (hb : ∀ i, (b i).natDegree ≤ r)
    (hz : ∑ i, algebraMap (Polynomial L) BaseField (b i) • sourceToPoly5 (f i) = 0) :
    (∑ i, (b i).coeff r • f i) ∈ Ambient D w A B k W := by
  intro x a u hn
  rw [read_sum]
  by_cases hc : ∀ i, coeffAt2 (f i) x a u = 0
  · simp [hc]
  push Not at hc
  obtain ⟨i, hi⟩ := hc
  obtain ⟨ha,hj,he⟩ := tag_right (hf i) hi hn
  have hu : ∀ i t, a < t → coeffAt2 (f i) x t u = 0 := by
    intro i t h
    apply hf i
    intro hq
    have hv := hq.2.2
    omega
  have hz' : ∑ i, zvCoeff4 (f i) (u 0) (u 1) * multi (b i) r = 0 := by
    apply embedL4_injective
    have hzv := slot_sum univ _ _ (u 0) (u 1) hz
    rw [map_sum, map_zero embedL4, ←hzv]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, multi_eq _ (hb i), zCoeff_coeff_sourceToPoly5,
        MvPolynomial.smul_eq_C_mul, mul_comm]
  have hn' := congrArg (fun q : Slice => q.coeff (part x (a+r))) hz'
  rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at hn'
  refine Eq.trans ?_ hn'
  exact sum_congr rfl fun i _ => (high_eq x a u (b i) r (hu i)).symm

lemma free_source (hf : ∀ i, f i ∈ Ambient D w A B k (W+1))
    (ht : ∀ c : ι → L, (∑ i, c i • f i) ∈ Ambient D w A B k W → ∀ i, c i = 0) :
    LinearIndependent BaseField (fun i => sourceToPoly5 (f i)) := by
  refine free_of_sum (𝕂:=BaseField) (V:=Poly5) (fun i => sourceToPoly5 (f i)) ?_
  intro c hc k
  by_contra hk
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Polynomial L)) c
  simp only [IsLocalization.IsInteger, RingHom.mem_rangeS,Algebra.smul_def] at hd
  choose b hb using hd
  have hd0 := (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mpr
    (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
  have hbk : b k ≠ 0 := by
    intro h
    have h' := hb k
    rw [h,map_zero] at h'
    exact mul_ne_zero hd0 hk h'.symm
  let S := univ.filter fun i => b i ≠ 0
  have hS : S.Nonempty := ⟨k, mem_filter.mpr ⟨mem_univ _,hbk⟩⟩
  let r := S.sup fun i => (b i).natDegree
  obtain ⟨i,hi,hr⟩ := exists_mem_eq_sup S hS fun i => (b i).natDegree
  have hu : ∀ l, (b l).natDegree ≤ r := by
    intro l
    by_cases h : b l = 0
    · simp [h]
    exact le_sup (f := fun i => (b i).natDegree) (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hz : ∑ i, algebraMap (Polynomial L) BaseField (b i) • sourceToPoly5 (f i) = 0 := by
    simp_rw [hb,mul_smul]
    rw [←Finset.smul_sum,hc,smul_zero]
  have he := ht _ (relation hf b hu hz) i
  change r = _ at hr
  rw [hr, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_eq_zero] at he
  exact (mem_filter.mp hi).2 he

private lemma finite_below {𝕂 V : Type} [Field 𝕂] [AddCommGroup V] [Module 𝕂 V]
    (lower upper : Submodule 𝕂 V) (h : lower ≤ upper) (hf : Module.Finite 𝕂 upper) : Module.Finite 𝕂 lower := by
  haveI : Module.Finite 𝕂 upper := hf
  exact Submodule.finiteDimensional_of_le h

lemma one_rank (U : Submodule L Source2) (V : System)
    [Module.Finite BaseField V] (hU : U ≤ Ambient D w A B k (W+1))
    (hV : ∀ P ∈ U, sourceToPoly5 P ∈ V) :
    finrank L U ≤ finrank L ↥(U ⊓ Ambient D w A B k W) + finrank BaseField V := by
  have hu : Module.Finite L U :=
    finite_below (𝕂:=L) (V:=Source2) U (Ambient D w A B k (W+1)) hU
      (triWeightedAmbient_finite_and_finrank D w w (w/2) A B k (W+1)).1
  have hr := @project 0 L BaseField Source2 Poly5 _ _ _ _ _ _ U (Ambient D w A B k W)
    V hu inferInstance (fun P _ => sourceToPoly5 P) (fun P hP _ _ => hV P hP)
    (fun {_} _ g hg he => LinearIndependent.of_comp
      (LinearMap.proj (0 : Fin (0+1))) (free_source (fun i => hU (hg i)) he))
  simpa only [Nat.zero_add,one_mul] using hr

def Supply (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (D w A B m ss tt : ℕ) : Prop :=
  ∃ (U : Submodule L Source2) (W : ℕ),
    (A+1)*(B+1)*triCount D w w (w/2)*(3*M.overhead.toNat*m) <
        finrank L ↥(row U D w A B (b7000+M.overhead.toNat) W 0) ∧
    ∀ r j, (3*M.overhead.toNat)*j ≤ r →
      ∀ P ∈ row U D w A B (b7000+M.overhead.toNat) W r,
        sourceToPoly5 P ∈ denseFrac M F Γ (cutBox D w A) B ss tt (tt*j)

theorem income (hlo : 216 ≤ M.overhead) (hhi : M.overhead ≤ 3809)
    (ht : 0 < tt)
    (hprice : (47729+M.overhead.toNat)*tt ≤ ss*(3*M.overhead.toNat))
    (hm : (3*M.overhead.toNat)*m ≤ v)
    (hp : Budget M.overhead.toNat S 178798 (b7000+M.overhead.toNat) D w w (w/2) 0 0 A B v) :
    Supply M F D w A B m ss tt := by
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

  refine ⟨(physical2 wordL S ⊓ singleBlockPoleSliceSpace Crt 0 (D+w) 0) ⊓
    singleBlockPoleSliceSpace Crt 1 (D+w) 0,S*178798+2*h*(D+w),?_,?_⟩
  · unfold row Ambient
    rw [Nat.sub_zero,←inf_assoc,←inf_assoc]
    exact (Nat.mul_le_mul_left _ hm).trans_lt (account hhlo hhhi Dpole Crt wordL S 178798
      (b7000+h) D w w (w/2) 0 0 A B v hp)
  intro r j hj P hP
  have hk : b7000 = 131071 := rfl
  by_cases hpn : P = 0
  · rw [hpn,map_zero]
    exact Submodule.zero_mem _
  have hv : r < S*178798+2*h*(D+w) := by
    by_contra! hx
    rw [row_gone (by omega) hx] at hP
    exact hpn ((Submodule.mem_bot _).mp hP)
  obtain ⟨hamb,⟨hphys,h0⟩,h1⟩ := hP
  obtain ⟨hdeg,hcap⟩ := sourceToPoly5_caps (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hamb)
  have hs : Size (sourceToPoly5 P) (cap4OfRow D w w (w/2),A) B := ⟨hdeg,hcap⟩
  rw [cap4OfRow,min_eq_left (Nat.le_add_right _ _)] at hs
  apply dense_of_orderFrac hs
  intro γ hγ i l d hd
  apply two_order (r:=0) (l:=0) (τ:=47729+h) (v:=r) hamb (by omega) (by omega) hphys
    (hdeg_mark γ hγ) (F.mark γ hγ).bad.support (F.mark γ hγ).bad.agreement
    (hhits_mark γ hγ) (hres γ hγ) hnode h0 h1 le_rfl le_rfl
  · omega
  · exact le_of_eq (Nat.sub_add_cancel hv.le)
  · exact frac_spend ht hprice hd hj

end
end Koala7054.Layer.Two
