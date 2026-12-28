import ProximityPrize.SubmissionLower.LegacyPart183
import ProximityPrize.SubmissionLower.CropPoleMass
import ProximityPrize.SubmissionLower.LiftOrder
import ProximityPrize.SubmissionLower.LiftPrereq
import ProximityPrize.SubmissionLower.Sky021
import ProximityPrize.SubmissionLower.Sky022
set_option linter.all false
set_option Elab.async false

section AgMerge_Sky028
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasTop71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 hasseZ5)
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}
variable {D w S A B τ v W k r i j l t : ℕ}
open Koala7000.StaticSurface (embedL4 zvCoeff4)
open Koala7000.StaticDiff (zCoeff)
open Koala7000.FloorBeforeFrob (Poly5 coeff_zCoeff zCoeff_coeff_sourceToPoly5 coeff_zvCoeff4 embedL4_injective)
abbrev Index := Fin 3 →₀ ℕ
abbrev Tag := Fin 2 →₀ ℕ
abbrev Slice := MvPolynomial (Fin 4) L
abbrev Amb (D w A B k W : ℕ) := TriWeightedAmbient D w w (w/2) A B k W
def slice (P : Source2) (i j : ℕ) := zCoeff i ((sourceToPoly5 P).coeff j)
def part (x : Index) (a : ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 (x 0) + Finsupp.single 1 (x 1) + Finsupp.single 2 (x 2) +
    Finsupp.single 3 a
lemma read (P : Source2) (x : Index) (a : ℕ) (u : Tag) :
    (zvCoeff4 P (u 0) (u 1)).coeff (part x a) = coeffAt2 P x a u := by
  rw [coeff_zvCoeff4]
  have he_eq : jetMon3 (part x a 0) (part x a 1) (part x a 2) = x := by
    ext k; fin_cases k <;> simp [part, jetMon3]
  have hm3 : part x a 3 = a := by simp [part]
  have hu_eq : Finsupp.single (0 : Fin 2) (u 0) + Finsupp.single 1 (u 1) = u := by
    ext k; fin_cases k <;> simp
  rw [he_eq,hm3,hu_eq]
lemma down_amb (h : W ≤ v) : Amb D w A B k W ≤ Amb D w A B k v := by
  intro P hP x a u hn
  exact hP x a u (fun hx => hn ⟨hx.1,hx.2.1,hx.2.2.trans_le (Nat.add_le_add_right h _)⟩)
lemma empty_amb (hk : 2 ≤ k) (h : P ∈ Amb D w A B k 0) : P = 0 := by
  ext x a u
  apply h
  intro hc
  have hu := Nat.mul_le_mul_left (grade2 x) hk
  have hv := hc.2.2
  unfold grade2 jetOrder2 at *
  omega
lemma tag_right {x : Index} {u : Tag} (h : P ∈ Amb D w A B k (W+1))
    (ha : coeffAt2 P x a u ≠ 0) (hb : ¬triWeightedEligible D w w (w/2) A B k W x a u) :
    u 0 ≤ A ∧ u 1 ≤ B ∧ a + grade2 x * k = W + jetOrder2 x := by
  have hh : triWeightedEligible D w w (w/2) A B k (W+1) x a u := by
    by_contra hn
    exact ha (h _ _ _ hn)
  have hn : ¬ a+grade2 x*k < W+jetOrder2 x := fun he => hb ⟨hh.1,hh.2.1,he⟩
  have hd := hh.2.2
  exact ⟨hh.2.1.1,hh.2.1.2,by omega⟩
def multi (b : Polynomial L) (r : ℕ) : Slice :=
 ∑ l ∈ range (r+1), MvPolynomial.monomial (Finsupp.single 3 l) (b.coeff l)
lemma multi_eq (b : Polynomial L) (hr : b.natDegree ≤ r) :
    embedL4 (multi b r) = MvPolynomial.C (algebraMap (Polynomial L) BaseField b) := by
  have hh := Polynomial.as_sum_range_C_mul_X_pow' b (Nat.lt_succ_of_le hr)
  unfold multi
  rw [map_sum]
  conv => rhs; rw [hh, map_sum, map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [Koala7000.FloorBeforeFrob.embedL4_monomial,Polynomial.C_mul_X_pow_eq_monomial]
  simp [MvPolynomial.monomial_zero']
lemma part_add (x : Index) (a : ℕ) (hl : l ≤ r) :
    part x (a+r) = part x (a+(r-l)) + Finsupp.single 3 l := by
  unfold part
  conv => rhs; rw [add_assoc, ←Finsupp.single_add, show a+(r-l)+l=a+r by omega]
lemma high_eq (x : Index) (a : ℕ) (u : Tag) (b : Polynomial L) (r : ℕ)
    (hn : ∀ t : ℕ, a < t → coeffAt2 P x t u = 0) :
    (zvCoeff4 P (u 0) (u 1) * multi b r).coeff (part x (a+r)) =
      b.coeff r * coeffAt2 P x a u := by
  rw [multi, mul_sum, MvPolynomial.coeff_sum]
  rw [sum_eq_single_of_mem r (by simp)]
  · rw [part_add x a (le_refl r), MvPolynomial.coeff_mul_monomial,read,
        Nat.sub_self, Nat.add_zero,mul_comm]
  · intro l hl hd
    replace hl := Nat.le_of_lt_succ (mem_range.mp hl)
    rw [part_add x a hl, MvPolynomial.coeff_mul_monomial,read, hn _ (by omega), zero_mul]
lemma read_sum (T : Finset ι) (c : ι → L) (f : ι → Source2) (x : Index) (a : ℕ) (u : Tag) :
    coeffAt2 (∑ i ∈ T, c i • f i) x a u = ∑ i ∈ T, c i * coeffAt2 (f i) x a u := by
  induction T using Finset.induction_on with
  | empty => simp [Koala6971.Order2.coeffAt2_zero]
  | insert i s h ih =>
    rw [sum_insert h,sum_insert h,Koala6971.Order2.coeffAt2_add,
      Koala6971.Order2.coeffAt2_smul,ih]
variable [Fintype ι] {f : ι → Source2}
lemma relation (hf : ∀ i, f i ∈ Amb D w A B k (W+1)) (b : ι → Polynomial L)
    (hb : ∀ i, (b i).natDegree ≤ r)
    (hz : ∀ j l : ℕ, ∑ i, algebraMap (Polynomial L) BaseField (b i) • slice (f i) j l = 0) :
    (∑ i, (b i).coeff r • f i) ∈ Amb D w A B k W := by
  intro x a u hn
  rw [read_sum]
  by_cases hc : ∀ i, coeffAt2 (f i) x a u = 0
  · simp [hc]
  push Not at hc
  obtain ⟨i, hi⟩ := hc
  obtain ⟨_ha,_hj,he⟩ := tag_right (hf i) hi hn
  have hu : ∀ i t, a < t → coeffAt2 (f i) x t u = 0 := by
    intro i t h
    apply hf i
    intro hq
    have hv := hq.2.2
    omega
  have hz' : ∑ i, zvCoeff4 (f i) (u 0) (u 1) * multi (b i) r = 0 := by
    apply embedL4_injective
    rw [map_sum, map_zero embedL4, ←hz (u 0) (u 1)]
    refine sum_congr rfl fun i _ => ?_
    rw [map_mul, multi_eq _ (hb i), slice, zCoeff_coeff_sourceToPoly5,
        MvPolynomial.smul_eq_C_mul, mul_comm]
  have hn' := congrArg (fun q : Slice => q.coeff (part x (a+r))) hz'
  rw [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at hn'
  refine Eq.trans ?_ hn'
  exact sum_congr rfl fun i _ => (high_eq x a u (b i) r (hu i)).symm
lemma free_layer (hf : ∀ i, f i ∈ Amb D w A B k (W+1))
    (ht : ∀ c : ι → L, (∑ i, c i • f i) ∈ Amb D w A B k W → ∀ i, c i = 0) :
    LinearIndependent BaseField (fun i (j l : ℕ) => slice (f i) j l) := by
  rw [Fintype.linearIndependent_iff]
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
  have hz : ∀ j l : ℕ, ∑ i, algebraMap (Polynomial L) BaseField (b i) • slice (f i) j l = 0 := by
    intro j l
    have h' := congrFun (congrFun hc j) l
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h'
    simp_rw [hb,mul_smul]
    rw [← Finset.smul_sum,h',smul_zero]
  have he := ht _ (relation hf b hu hz) i
  change r = _ at hr
  rw [hr, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_eq_zero] at he
  exact (mem_filter.mp hi).2 he
end
end Atlas71.Physical
end

/- AtlasLayers71 -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Koala7000.Plucker
open Koala6971.Order2 (Source2)
open Koala7000.FloorBeforeFrob (Poly5 sourceToPoly5)
open Koala7000.IsolatedJet22J (BaseField)
open K1 (I K p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Module Finset
variable {h i j : ℕ} {U : Submodule L Source2}
instance finite_layer (U : Submodule L Source2) (h i : ℕ) : Module.Finite L (layer U h i) := by
  unfold layer
  have hf : Module.Finite L (TriWeightedAmbient 88021 28892 28892 (28892/2) 3611999
    277199 (131071+h) (horizon h - i)) := (triWeightedAmbient_finite_and_finrank 88021 28892 28892 (28892/2) 3611999
    277199 (131071+h) (horizon h - i)).1
  exact Submodule.finiteDimensional_of_le (K:=L) (V:=Source2)
    (S₂:=TriWeightedAmbient 88021 28892 28892 (28892/2) 3611999 277199 (131071+h) (horizon h-i)) inf_le_left
theorem layer_le (hij : i ≤ j) : layer U h j ≤ layer U h i := by
  exact inf_le_inf_right _ (down_amb (Nat.sub_le_sub_left hij _))
theorem vanish (U : Submodule L Source2) (h : ℕ) : layer U h (horizon h) = ⊥ := by
  apply le_bot_iff.mp
  intro P hp
  apply (Submodule.mem_bot _).mpr
  have ht := hp.1
  rw [Nat.sub_self] at ht
  exact empty_amb (by omega) ht
def drop (U : Submodule L Source2) (h i : ℕ) :=
  finrank L (layer U h i) - finrank L (layer U h (i+1))
theorem drops (U : Submodule L Source2) (h n : ℕ) :
    (∑ i ∈ range n, drop U h i) + finrank L (layer U h n) = finrank L (layer U h 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,add_assoc,drop,Nat.sub_add_cancel,ih]
    exact Submodule.finrank_mono (layer_le (Nat.le_succ _))
theorem full_sum (U : Submodule L Source2) (h : ℕ) :
    ∑ i ∈ range (horizon h), drop U h i = finrank L (layer U h 0) := by
  have hx := drops U h (horizon h)
  rw [vanish, finrank_bot,add_zero] at hx
  exact hx
theorem split_basis {E M : Type} [Field E] [AddCommGroup M] [Module E M]
    (V W : Submodule E M) [Module.Finite E V] :
    ∃ (n : ℕ) (f : Fin n → M),
      finrank E V = finrank E ↥(V ⊓ W) + n ∧
      (∀ i, f i ∈ V) ∧ ∀ c : Fin n → E, (∑ i, c i • f i) ∈ W → ∀ i, c i = 0 := by
  let T := W.comap V.subtype
  obtain ⟨C,hc⟩ := T.exists_isCompl
  have hz := (Submodule.equivMapOfInjective V.subtype V.subtype_injective T).finrank_eq
  dsimp only [T] at hz
  rw [Submodule.map_comap_subtype] at hz
  let b := finBasis E C
  let f := fun i => V.subtype (C.subtype (b i))
  have hf : ∀ i, f i ∈ V := fun _ => Subtype.property _
  refine ⟨finrank E C,f,?_,hf,?_⟩
  · rw [← hz]
    exact (Submodule.finrank_add_eq_of_isCompl hc).symm
  intro c he
  apply Fintype.linearIndependent_iff.mp b.linearIndependent c
  apply C.subtype_injective
  rw [map_zero]
  apply Submodule.disjoint_def.mp hc.disjoint _ _ (Subtype.property _)
  change V.subtype (C.subtype _) ∈ W
  simp only [map_sum,map_smul]
  exact he
theorem choose_layer (hi : i < horizon h) :
    ∃ f : Fin (drop U h i) → Source2, (∀ a, f a ∈ layer U h i) ∧
      LinearIndependent BaseField (fun a (j l : ℕ) => slice (f a) j l) := by
  let W := horizon h - (i+1)
  let T := Amb 88021 28892 3611999 277199 (131071+h)
  have le : layer U h i ≤ T (W+1) := by
    rw [show W+1 = horizon h-i by unfold W; omega]
    exact inf_le_left
  obtain ⟨n,f,hn,hf,ht⟩ := split_basis (E:=L) (M:=Source2) (layer U h i) (T W)
  have li := free_layer (fun a => le (hf a)) ht
  have eq : layer U h i ⊓ T W = layer U h (i+1) := by
    apply le_antisymm
    · exact fun _ h => ⟨h.2,h.1.2⟩
    · exact le_inf (layer_le (Nat.le_succ _)) inf_le_left
  rw [eq] at hn
  rw [show drop U h i = n by unfold drop; omega]
  exact ⟨f,hf,li⟩
end Atlas71.Physical
end
end

/- AtlasCap71 -/
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Koala7000.Plucker
open Koala6971.Order2 (Source2)
open Koala7000.FloorBeforeFrob (Poly5 sourceToPoly5)
open Koala7000.IsolatedJet22J (BaseField)
open K1 (I K p)
open K1_14 (L)
open K1_14_1 (PoleData CRTLift)
open Module Finset
variable {h i j : ℕ} {U : Submodule L Source2}
open Koala6971.Order2 (grade2 jetOrder2 coeffAt2)
open Koala7000.TriNodeRank (triCount)
open scoped Classical
theorem raw_bound {D w A B k W n : ℕ} {f : Fin n → Source2}
    (hf : ∀ a, f a ∈ Amb D w A B k (W+1))
    (ht : ∀ c : Fin n → L, (∑ i, c i • f i) ∈ Amb D w A B k W → ∀ i, c i = 0) :
    n ≤ triCount D w w (w/2) * ((A+1)*(B+1)) := by
  let E := triSupportFinset D w w (w/2)
  let G : Fin n → (↥E × Fin (A+1) × Fin (B+1)) → L := fun a x =>
    coeffAt2 (f a) x.1.val (W + jetOrder2 x.1.val - grade2 x.1.val*k)
      (Finsupp.single 0 x.2.1.val + Finsupp.single 1 x.2.2.val)
  have li : LinearIndependent L G := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply ht
    intro x j u hn
    rw [read_sum]
    by_cases hall : ∀ a, coeffAt2 (f a) x j u = 0
    · simp [hall]
    push Not at hall
    obtain ⟨a,ha⟩ := hall
    obtain ⟨h₀,h₁,hj⟩ := tag_right (hf a) ha hn
    have he : triWeightedEligible D w w (w/2) A B k (W+1) x j u :=
      by by_contra h; exact ha (hf a _ _ _ h)
    have hx : x ∈ E := mem_triSupportFinset.mpr he.1
    have hu : Finsupp.single (0:Fin 2) (u 0) + Finsupp.single 1 (u 1) = u := by
      ext i; fin_cases i <;> simp
    have hi := congrFun hc (⟨x,hx⟩,⟨u 0,by omega⟩,⟨u 1,by omega⟩)
    simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,G,hu,smul_eq_mul,
      show W + jetOrder2 x - grade2 x*k = j by omega] at hi
    exact hi
  simpa only [finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,E,
    card_triSupportFinset] using li.fintype_card_le_finrank
theorem drop_cap (hi : i < horizon h) : 6 * drop U h i ≤ denominator := by
  let W := horizon h - (i+1)
  let T := Amb 88021 28892 3611999 277199 (131071+h)
  have le : layer U h i ≤ T (W+1) := by
    rw [show W+1 = horizon h-i by unfold W; omega]
    exact inf_le_left
  obtain ⟨n,f,hn,hf,ht⟩ := split_basis (E:=L) (M:=Source2) (layer U h i) (T W)
  have li := raw_bound (fun a => le (hf a)) ht
  have eq : layer U h i ⊓ T W = layer U h (i+1) := by
    apply le_antisymm
    · exact fun _ h => ⟨h.2,h.1.2⟩
    · exact le_inf (layer_le (Nat.le_succ _)) inf_le_left
  rw [eq] at hn
  rw [show drop U h i = n by unfold drop; omega]
  have he : triCount 88021 28892 28892 (28892/2) = 15356474362984 := by
    exact_mod_cast count
  rw [he] at li
  unfold denominator
  omega
end Atlas71.Physical
end
end

/- AtlasSupply71 -/
section
set_option maxHeartbeats 1550000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Koala6971.Order2 (Source2)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData CRTLift nodeL)
open K1_13 (OrderAt)
open Koala7054.Contact (two_order specialize mixed)
open Module Finset
open Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K}
variable {a h : ℕ} {w : K} {U : Submodule L Source2}
structure Supply (g : Decoders) (w : K) (t : Finset K) (h : ℕ) (U : Submodule L Source2) : Prop where
  lo : 980 ≤ h
  hi : h ≤ 5433
  rank : Atlas71.Crop.mass h ≤ (finrank L (layer U h 0) : ℤ)
  contact : ∀ i < horizon h, ∀ P ∈ layer U h i, ∀ z ∈ t,
    ∀ a b m : ℕ, (45478+h)*m + 3*h*(a+b) ≤ i →
      OrderAt (specialize (mixed a b P) (z-w)) (liftPoly (g z)) (m+1)
theorem obtain_supply (c : Chord r g t B V F a w)
    (agree : ∀ z ∈ t, 178363 ≤ (marks r (g z)).card)
    (lo : a+980 ≤ B.natDegree) (hi : B.natDegree ≤ a+5433)
    (hlift : Atlas71.Lift.HasLift g w t (B.natDegree-a) (45478+(B.natDegree-a))
      (3*(B.natDegree-a))) :
    ∃ U, Supply g w t (B.natDegree-a) U := by
  let h := B.natDegree-a
  have hlo : 980 ≤ h := by unfold h; omega
  have hhi : h ≤ 5433 := by unfold h; omega
  obtain ⟨hₗ,hcap,Dpole,⟨Crt⟩,hnode,hres,q,hsize,hsplit⟩ := hlift
  obtain ⟨m₀⟩ := (hsplit 0).motion
  obtain ⟨m₁⟩ := (hsplit 1).motion
  let word : I → L := fun i => algebraMap K L (r i)
  refine ⟨allowed Crt word,hlo,hhi,Atlas71.Crop.layer_rank hlo hhi Crt word,?_⟩
  intro i ih P hP z hz u v m hm
  have hdeg : (liftPoly (g z)).natDegree ≤ 131071+h := by
    rw [liftPoly,Polynomial.natDegree_map]
    have hh := c.degree z hz
    unfold h
    omega
  have hit : ∀ j ∈ marks r (g z), (liftPoly (g z)).eval (nodeL j) = word j := by
    intro j hj
    have he := (Finset.mem_filter.mp hj).2
    dsimp only [liftPoly,nodeL,word]
    rw [Polynomial.eval_map_apply,he]
  obtain ⟨ha,⟨hp,h₀⟩,h₁⟩ := hP
  exact Atlas71.Lift.order_motion m₀ m₁ ha (by omega) (by omega) hp hdeg
    (marks r (g z)) (agree z hz) hit (hres z hz) hnode h₀ h₁ hsize hₗ hcap
    (ih.trans (small_height hhi)) (Nat.sub_add_cancel ih.le).le hm
def levelRank (U : Submodule L Source2) (h i : ℕ) : ℚ :=
  6 * (drop U h i : ℚ) / denominator
def Supply.layers (s : Supply g w t h U) (M : ℕ)
    (hl : M*denominator*(3*h*88024) ≤ 100000000*6*finrank L (layer U h 0)) :
    Iris71.Layers (M/100000000 : ℚ) where
  n := horizon h
  scale := (3*h*88024 : ℕ)
  R := levelRank U h
  pos := by
    exact_mod_cast (show 0 < 3*h*88024 by have := s.lo; omega)
  lower := fun i _ => by unfold levelRank; positivity
  upper := by
    intro i hi
    have hd : 0 < (denominator : ℚ) := by exact_mod_cast (show 0 < denominator by decide)
    apply (div_le_iff₀ hd).mpr
    rw [one_mul]
    exact_mod_cast drop_cap (U:=U) hi
  total := by
    have hd : 0 < (denominator : ℚ) := by exact_mod_cast (show 0 < denominator by decide)
    unfold levelRank
    rw [← Finset.sum_div,← Finset.mul_sum,← Nat.cast_sum,full_sum]
    apply (le_div_iff₀ hd).mpr
    have hq := (Nat.cast_le (α:=ℚ)).mpr hl
    push_cast at hq ⊢
    linarith only [hq]
def Supply.first (s : Supply g w t h U) : Iris71.Layers (12238600/100000000 : ℚ) :=
  s.layers 12238600 (Atlas71.Crop.level880 s.lo s.rank)
def Supply.second (s : Supply g w t h U) (h' : 1515 ≤ h) :
    Iris71.Layers (14194000/100000000 : ℚ) :=
  s.layers 14194000 (Atlas71.Crop.level1080 h' s.rank)
end Atlas71.Physical
end
end

/- AtlasPack71 -/
section
/- Transport lemmas adapted from FiveBase7044, LiftPack7049 and LiftHasse7049. -/
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open MvPolynomial Finset
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7000.FloorBeforeFrob (Poly5 hasseZ5 hasseZ4 coeff_hasseZ5 coeff_hasseZ4
  hasseZ4_zero hasseZ5_add)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_apply_castSucc emb45Exp_apply_last)
open Koala7014.Bezout4Cap (HasCap4)
open scoped Classical
abbrev Jets5 := MvPolynomial (Fin 5) BaseField
variable {d t u w a b : ℕ} {F : Poly5}
def pack (K : Type*) [Field K] :
    Polynomial (MvPolynomial (Fin 4) K) ≃ₐ[K] MvPolynomial (Fin 5) K :=
  let j : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 5) K := MvPolynomial.rename Fin.castSucc
  AlgEquiv.ofAlgHom
    (Polynomial.eval₂AlgHom j (MvPolynomial.X 4) (fun _ => Commute.all _ _))
    (MvPolynomial.aeval ![Polynomial.C (MvPolynomial.X 0), Polynomial.C (MvPolynomial.X 1),
      Polynomial.C (MvPolynomial.X 2), Polynomial.C (MvPolynomial.X 3), Polynomial.X])
    (by apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [j])
    (by
      apply Polynomial.algHom_ext'
      · apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [j]
      · simp)
lemma pack_C {K : Type*} [Field K] (p : MvPolynomial (Fin 4) K) :
    pack K (Polynomial.C p) = MvPolynomial.rename Fin.castSucc p := by simp [pack]
lemma pack_X {K : Type*} [Field K] :
    pack K Polynomial.X = MvPolynomial.X 4 := by simp [pack]
lemma box5 (hf : F.natDegree ≤ b ∧ ∀ i, HasCap4 (F.coeff i) ((d,t,u,w),a)) {r : Fin 5 →₀ ℕ}
    (hr : r ∈ (pack BaseField F).support) :
    r 0 + r 1 + r 2 ≤ d ∧ r 2 ≤ u ∧ r 1 + 2*r 2 ≤ w ∧ r 3 ≤ a ∧ r 4 ≤ b := by
  rw [F.as_sum_range_C_mul_X_pow,map_sum] at hr
  obtain ⟨i,hi,hr⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hr)
  rw [map_mul,map_pow,pack_C,pack_X,MvPolynomial.X_pow_eq_monomial] at hr
  obtain ⟨s,hs,l,hl,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hr)
  have he : l = Finsupp.single (4 : Fin 5) i := by
    simpa [MvPolynomial.support_monomial] using hl
  subst l
  have hd : i ≤ b := Nat.le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) hf.1
  rw [MvPolynomial.support_rename_of_injective (Fin.castSucc_injective 4)] at hs
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hs
  have h := hf.2 i _ hk
  have hh : ∀ j : Fin 4, (emb45Exp k + Finsupp.single (4 : Fin 5) i) j.castSucc = k j := by
    intro j
    rw [Finsupp.add_apply,emb45Exp_apply_castSucc,Finsupp.single_eq_of_ne (show j.castSucc ≠ (4:Fin 5) from Fin.castSucc_ne_last j),add_zero]
  have hj : (emb45Exp k + Finsupp.single (4 : Fin 5) i) 4 = i := by
    rw [Finsupp.add_apply,emb45Exp_apply_last,Finsupp.single_eq_same,zero_add]
  let x := emb45Exp k + Finsupp.single (4 : Fin 5) i
  change x (0:Fin 4).castSucc + x (1:Fin 4).castSucc + x (2:Fin 4).castSucc ≤ d ∧
    x (2:Fin 4).castSucc ≤ u ∧ x (1:Fin 4).castSucc + 2*x (2:Fin 4).castSucc ≤ w ∧
    x (3:Fin 4).castSucc ≤ a ∧ x 4 ≤ b
  dsimp only [x]
  simp only [hh,hj]
  exact ⟨h.2.2.2.2,h.2.1,h.2.2.2.1,h.1,hd⟩
lemma pd_last (f : Poly4) : pderiv 4 (rename Fin.castSucc f) = 0 := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add,map_add,hf,hg,add_zero]
  | mul_X f i hf =>
    rw [map_mul,rename_X,Derivation.leibniz,hf,pderiv_X_of_ne (show i.castSucc ≠ (4:Fin 5) from Fin.castSucc_ne_last i)]
    simp
lemma pack_v (F : Poly5) :
    pderiv 4 (pack BaseField F) = pack BaseField (Polynomial.derivative F) := by
  induction F using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | monomial n a =>
    rw [←Polynomial.C_mul_X_pow_eq_monomial,Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow,map_mul,map_pow,pack_C,pack_X,Derivation.leibniz,
      pd_last,pderiv_pow,pderiv_X_self]
    simp [pack_C,pack_X]
lemma zstep (i : ℕ) (q : Poly4) :
    pderiv 3 (hasseZ4 i q) = (↑(i+1 : ℕ) : Poly4) * hasseZ4 (i+1) q := by
  ext m
  rw [coeff_pderiv,coeff_hasseZ4,← map_natCast (MvPolynomial.C : BaseField →+* Poly4),
    coeff_C_mul,coeff_hasseZ4,add_assoc,← Finsupp.single_add,add_comm 1 i,
    Finsupp.add_apply,Finsupp.single_eq_same,add_assoc,add_comm 1 i,← add_assoc]
  have he : (m 3 + 1) * (m 3 + i + 1).choose i =
      (m 3 + i + 1).choose (i+1) * (i+1) := by
    have h1 := Nat.add_one_mul_choose_eq (m 3+i) i
    have h2 := Nat.choose_mul_succ_eq (m 3+i) i
    rw [show m 3 + i + 1 - i = m 3 + 1 by omega] at h2
    rw [← h1, mul_comm, ← h2,mul_comm]
  have he' := congrArg (fun n : ℕ => (n : BaseField)) he
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one] at he'
  rw [Nat.cast_add,Nat.cast_one]
  linear_combination (q.coeff (m + Finsupp.single 3 (i+1))) * he'
lemma slice_mono (a : Poly4) (n i : ℕ) :
    hasseZ5 i (Polynomial.monomial n a) = Polynomial.monomial n (hasseZ4 i a) := by
  apply Polynomial.ext
  intro k
  rw [coeff_hasseZ5,Polynomial.coeff_monomial,Polynomial.coeff_monomial]
  simp only [Finsupp.single_apply]; split <;> simp
lemma pack_z (i : ℕ) (H : Poly5) : pderiv 3 (pack BaseField (hasseZ5 i H)) =
    (i+1) • pack BaseField (hasseZ5 (i+1) H) := by
  induction H using Polynomial.induction_on' with
  | add f g hf hg => rw [hasseZ5_add,map_add,map_add,hf,hg,hasseZ5_add,map_add]; simp only [nsmul_eq_mul,mul_add]
  | monomial n a =>
    rw [slice_mono,slice_mono,←Polynomial.C_mul_X_pow_eq_monomial,
      ←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,pack_C,pack_X,Derivation.leibniz,
      pderiv_pow,pderiv_X_of_ne (by decide : (4:Fin 5) ≠ 3)]
    have h := pderiv_rename (Fin.castSucc_injective 4) 3 (hasseZ4 i a)
    change pderiv 3 (rename Fin.castSucc (hasseZ4 i a)) = _ at h
    rw [h,zstep,map_mul,map_natCast,map_mul,map_pow,pack_C,pack_X,nsmul_eq_mul]
    simp only [smul_eq_mul]
    ring
lemma pack_z_iter (i : ℕ) (H : Poly5) : (pderiv 3)^[i] (pack BaseField H) =
    i.factorial • pack BaseField (hasseZ5 i H) := by
  induction i with
  | zero =>
    have h : hasseZ5 0 H = H := by ext j; rw [coeff_hasseZ5,hasseZ4_zero]
    simp [h]
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,map_nsmul,pack_z,smul_smul,Nat.factorial_succ,mul_comm]
lemma pack_v_iter (j : ℕ) (H : Poly5) : (pderiv 4)^[j] (pack BaseField H) =
    j.factorial • pack BaseField (Polynomial.hasseDeriv j H) := by
  have h : (pderiv 4)^[j] (pack BaseField H) = pack BaseField ((Polynomial.derivative)^[j] H) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply',ih,pack_v,Function.iterate_succ_apply']
  rw [h,←Polynomial.factorial_smul_hasseDeriv]
  change pack BaseField (j.factorial • Polynomial.hasseDeriv j H) = _
  rw [map_nsmul]
end Atlas71.Physical
end
end

/- AtlasEntry71 -/
section
/- Physical derivative transport adapted from FullDecay7054 and FullTransport7054. -/
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical
open Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 hasseZ5)
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}
private def shiftMap (S:Polynomial Geom):Row 3 →+* Row 3:=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun i => MvPolynomial.X i + MvPolynomial.C (jet S i))
private theorem shift_partial (S:Polynomial Geom) (i:Fin 3) (P:Row 3) :
    shiftJet (MvPolynomial.pderiv i P) S = MvPolynomial.pderiv i (shiftJet P S):=by
  classical
  change shiftMap S (MvPolynomial.pderiv i P) = MvPolynomial.pderiv i (shiftMap S P)
  induction P using MvPolynomial.induction_on with
  | C c => simp [shiftMap]
  | add P Q hP hQ => simp [map_add,hP,hQ]
  | mul_X P j ih =>
    rw [MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,ih,map_mul,
      MvPolynomial.pderiv_mul]
    by_cases hj:j = i
    · subst j
      simp [shiftMap,map_add]
    · simp [shiftMap,map_add,MvPolynomial.pderiv_X_of_ne hj]
private theorem atJet_eq_shift_constant (P : Row 3) (S : (Polynomial Geom)) :
    atJet P S = (shiftJet P S).coeff 0 := by
  let f := MvPolynomial.C (σ := Fin 3) (R := (Polynomial Geom))
  let g : Fin 3 → Row 3 := fun i => MvPolynomial.X i + MvPolynomial.C (jet S i)
  change (MvPolynomial.eval (jet S)) P =
    (MvPolynomial.constantCoeff.comp (MvPolynomial.eval₂Hom f g)) P
  congr 1
  ext <;> simp [f, g]
theorem orderAt_vanishes {P : Row 3} {S : (Polynomial Geom)} {l : ℕ}
    (hl : 0 < l) (h : OrderAt P S l) : atJet P S = 0 := by
  rw [atJet_eq_shift_constant]
  by_contra he
  have h0 := h 0 (MvPolynomial.mem_support_iff.mpr he)
  simp at h0
  omega
lemma step_vanish (i : Fin 3) {T : Row 3} {S : Polynomial Geom}
    (h : OrderAt T S (m+1)) : OrderAt (MvPolynomial.pderiv i T) S m := by
  intro t ht
  rw [shift_partial,MvPolynomial.mem_support_iff,MvPolynomial.coeff_pderiv] at ht
  have ht' : (shiftJet T S).coeff (t + Finsupp.single i 1) ≠ 0 :=
    fun hz => ht (by simp [hz])
  have hl := h _ (MvPolynomial.mem_support_iff.mpr ht')
  rw [Finsupp.sum_add_index' (by simp) (by simp),Finsupp.sum_single_index (by simp)] at hl
  omega
lemma row_partial (P : Source2) (i : Fin 3) (z : K) :
    specialize (MvPolynomial.pderiv i P) z = MvPolynomial.pderiv i (specialize P z) := by
  unfold specialize
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => rw [map_add,map_add,map_add,map_add,hf,hg]
  | mul_X f j ih =>
    rw [MvPolynomial.pderiv_mul,map_add,map_mul,map_mul,ih,map_mul,MvPolynomial.pderiv_mul]
    by_cases hj : j = i
    · subst j; simp
    · simp [MvPolynomial.pderiv_X_of_ne hj]
lemma zero_at (P : Source2) (z : K) (σ : Polynomial K)
    (h : OrderAt (specialize P z) (liftPoly σ) 1) : evalAt2 P z σ = 0 := by
  have h0 := orderAt_vanishes (by decide) h
  rwa [atJet_eq] at h0
abbrev entry (P : Source2) : Jets5 := pack BaseField (sourceToPoly5 P)
lemma label_z (P : Source2) :
    MvPolynomial.pderiv 3 (entry P) = entry (src 0 P) := by
  have h := pack_z_iter 1 (sourceToPoly5 P)
  rw [← sourceToPoly5_hasseZ,hasse_seed] at h
  simpa [entry] using h
lemma label_v (P : Source2) :
    MvPolynomial.pderiv 4 (entry P) = entry (src 1 P) := by
  have h := pack_v_iter 1 (sourceToPoly5 P)
  rw [← sourceToPoly5_hasseV,hasse_seed] at h
  simpa [entry] using h
def head3 (i : Fin 3) : Fin 5 := i.castSucc.castSucc
lemma on_seed (i : Fin 3) (u : SeedPoly) :
    MvPolynomial.pderiv (head3 i) (pack BaseField (seedToPoly5 u)) = 0 := by
  induction u using MvPolynomial.induction_on with
  | C c => simp [seedToPoly5,pack_C]
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg,add_zero]
  | mul_X f j hf =>
    have he : MvPolynomial.pderiv (head3 i) (pack BaseField (seedToPoly5 (MvPolynomial.X j))) = 0 := by
      fin_cases j <;> fin_cases i <;>
        simp [seedToPoly5,pack_X,pack_C,head3,MvPolynomial.pderiv_X]
    rw [map_mul,map_mul,MvPolynomial.pderiv_mul,hf,he]
    simp
lemma on_coefficient (i : Fin 3) (v : Polynomial SeedPoly) :
    MvPolynomial.pderiv (head3 i) (pack BaseField (polySeedToPoly5 v)) = 0 := by
  induction v using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg,add_zero]
  | monomial m r =>
    have hc : polySeedToPoly5 (Polynomial.C r) = seedToPoly5 r := by simp [polySeedToPoly5]
    have hx : polySeedToPoly5 Polynomial.X =
        Polynomial.C (MvPolynomial.C (algebraMap (Polynomial L) BaseField Polynomial.X)) :=
      by simp [polySeedToPoly5]
    rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,hc,hx,map_mul,map_pow,
      MvPolynomial.pderiv_mul,on_seed,pack_C]
    simp [MvPolynomial.pderiv_pow]
lemma head_entry (j : Fin 3) : entry (MvPolynomial.X j) = MvPolynomial.X (head3 j) := by
  fin_cases j <;> simp [entry,head3,sourceToPoly5,pack_C]
lemma head_partial (i : Fin 3) (P : Source2) :
    MvPolynomial.pderiv (head3 i) (entry P) = entry (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa [entry,sourceToPoly5] using on_coefficient i r
  | add f g hf hg =>
    unfold entry at *
    rw [map_add,map_add,map_add,map_add,map_add,map_add,hf,hg]
  | mul_X f j hf =>
    have he : MvPolynomial.pderiv (head3 i) (entry (MvPolynomial.X j)) =
        entry (MvPolynomial.pderiv i (MvPolynomial.X j)) := by
      rw [head_entry]
      by_cases h : j = i
      · subst j;simp [entry]
      have hj : head3 j ≠ head3 i := fun eq => h (Fin.castSucc_injective 3 (Fin.castSucc_injective 4 eq))
      rw [MvPolynomial.pderiv_X_of_ne h,MvPolynomial.pderiv_X_of_ne hj]
      simp [entry]
    unfold entry at *
    rw [map_mul,map_mul,MvPolynomial.pderiv_mul,hf,he,MvPolynomial.pderiv_mul,map_add,
      map_add,map_mul,map_mul,map_mul,map_mul]
end
end Atlas71.Physical
end

/- AtlasPhysicalEntry71 -/
section
set_option maxHeartbeats 1450000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Physical
open Koala7054.Contact
noncomputable section
open Koala6971.Order2.Seal83 (RingDeriv liftDerivFrac liftDerivFrac_alg polyCoeffDeriv
  polyCoeffDeriv_coeff)
open MvPolynomial Polynomial Finset
open K1 (I K p node)
open K1_14 (L liftPoly)
open K1_14_1 (SeedPoly SeedField PoleData CRTLift poleProduct nodeL seedPair MarkResidues
  residueAt otherBlock seedInField)
open Koala6971.Order2 (Source2 RawSource2 TrueSource2 JetPolys2 hasse2 hasse2_C hasse2_X
  hasse2_add hasse2_mul hasse2_map grade2 jetOrder2 coeffAt2 atPhysical2
  physical2 evalSeedAt evalAt2 sourceHasse2 coeffAt2_sourceHasse2
  seedCoeff_coeff_eq atPhysical2_sourceHasse2 forward2Raw)
open Koala7000.TriNodeRank (TriSupport RectParam TriRectAmbient triRank triCount triDegreeSum
  triIndexSum triPhysical_codim_le)
open Koala7000.Plucker
open scoped Classical Polynomial BigOperators
variable {R : Type} [CommRing R] {ι : Type}
open K1_13 (Geom Row jet OrderAt atJet shiftJet)
open Koala7000.IsolatedJet22J (BaseField Poly4)
open Koala7000.FloorBeforeFrob (sourceToPoly5 sourceToPoly5_hasseZ sourceToPoly5_hasseV
  seedToPoly5 polySeedToPoly5 hasseZ5)
variable {P : Source2} {z : K} {h a b d m n e : ℕ} {σ : Polynomial K}
open Koala73.Slices Koala73.Slices.Orbit
open Koala7000.FloorBeforeFrob (coeff_zCoeff sourceToPoly5_caps)
open Iris71.Geo (slots physicalPoint)
variable {U : Submodule L Source2} {i : ℕ}
theorem entry_independent {f : Fin n → Source2}
    (hf : LinearIndependent BaseField (fun a (j l : ℕ) => slice (f a) j l)) :
    LinearIndependent BaseField (entry ∘ f) := by
  rw [Fintype.linearIndependent_iff] at hf ⊢
  intro c hc
  have he := congrArg (pack BaseField).symm hc
  simp only [map_sum,map_smul,Function.comp_apply,entry,AlgEquiv.symm_apply_apply,map_zero] at he
  apply hf
  funext j l
  ext u
  simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,MvPolynomial.coeff_sum,
    MvPolynomial.coeff_smul,slice,coeff_zCoeff,Finsupp.zero_apply,AddMonoidAlgebra.coeff_zero]
  split_ifs with hu
  · have h' := congrArg (fun F : Koala7000.FloorBeforeFrob.Poly5 =>
      (F.coeff l).coeff (u + Finsupp.single (3 : Fin 4) j)) he
    simpa only [Polynomial.finsetSum_coeff,Polynomial.coeff_smul,MvPolynomial.coeff_sum,
      MvPolynomial.coeff_smul,Polynomial.coeff_zero,Finsupp.zero_apply,AddMonoidAlgebra.coeff_zero] using h'
  · simp
theorem entry_box (hp : P ∈ layer U h i) :
    entry P ∈ boxSpace slots BaseField 88021 28892 ![3611999,277199] := by
  have hh := sourceToPoly5_caps (triWeightedAmbient_le_rect _ _ _ _ _ _ _ _ hp.1)
  apply (mem_restrictSupport_iff _).mpr
  intro r hr
  obtain ⟨hd,_,hw,ha,hb⟩ := box5 (d:=88021) (w:=28892) (t:=28892)
    (u:=28892/2) (a:=3611999) (b:=277199) hh hr
  refine ⟨hd,hw,?_⟩
  intro j; fin_cases j
  · exact ha
  · exact hb
abbrev emb := algebraMap (Polynomial L) BaseField
theorem eval_seed_at (u : SeedPoly) (v : L) (n : ℕ) (a b c : BaseField) :
    MvPolynomial.aeval ![a,b,c,emb (Polynomial.C v),(emb (Polynomial.C v))^n]
      (pack BaseField (seedToPoly5 u)) =
      emb (Polynomial.C (MvPolynomial.aeval (R:=L) ![v,v^n] u)) := by
  induction u using MvPolynomial.induction_on with
  | C x => simp [seedToPoly5,pack_C,emb]
  | add f j hf hj => simp only [map_add,hf,hj]
  | mul_X f j hf =>
    rw [map_mul,map_mul,map_mul,hf,map_mul,map_mul,map_mul]
    congr 1
    fin_cases j <;> simp [seedToPoly5,pack_C,pack_X]
theorem eval_seed (g : Decoders) (w z : K) (u : SeedPoly) :
    aeval (physicalPoint g w z) (pack BaseField (seedToPoly5 u)) =
      emb (Polynomial.C (evalSeedAt (z-w) u)) := by
  have hh := eval_seed_at u (algebraMap K L (z-w)) p
    (emb (liftPoly (g z))) (emb (liftPoly (g z)).derivative)
    (emb (Polynomial.hasseDeriv 2 (liftPoly (g z))))
  unfold physicalPoint evalSeedAt seedPair
  rw [show Iris71.Geo.p7000 = p by rfl]
  exact hh
theorem eval_coefficient (g : Decoders) (w z : K) (u : Polynomial SeedPoly) :
    aeval (physicalPoint g w z) (pack BaseField (polySeedToPoly5 u)) =
      emb (u.map (evalSeedAt (z-w))) := by
  induction u using Polynomial.induction_on' with
  | add f j hf hj => simp only [map_add,hf,hj,Polynomial.map_add]
  | monomial n r =>
    have hc : polySeedToPoly5 (Polynomial.C r) = seedToPoly5 r := by simp [polySeedToPoly5]
    have hx : polySeedToPoly5 Polynomial.X =
        Polynomial.C (MvPolynomial.C (emb Polynomial.X)) := by simp [polySeedToPoly5,emb]
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,hc,hx,map_mul,map_pow,
      map_mul,map_pow,eval_seed,pack_C,rename_C,MvPolynomial.aeval_C,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_C,map_mul,map_pow]
    rfl
theorem eval_entry (g : Decoders) (w z : K) (P : Source2) :
    aeval (physicalPoint g w z) (entry P) = emb (evalAt2 P (z-w) (g z)) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [Koala6971.Order2.evalAt2_C]
    simpa only [entry,sourceToPoly5,MvPolynomial.eval₂Hom_C] using eval_coefficient g w z c
  | add f j hf hj => simp only [entry,map_add,Koala6971.Order2.evalAt2_add] at *;rw [hf,hj]
  | mul_X f j hf =>
    rw [Koala6971.Order2.evalAt2_mul,map_mul]
    have h : entry (f * MvPolynomial.X j) = entry f * entry (MvPolynomial.X j) := by simp [entry]
    rw [h,map_mul,hf,head_entry,MvPolynomial.aeval_X]
    congr 1
    fin_cases j <;> simp [physicalPoint,head3,evalAt2,hasse2,emb]
end
end Atlas71.Physical
end

/- AtlasContact71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7054.Contact (specialize mixed seed_comm src)
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala6971.Order2 (Source2)
open K1_13 (OrderAt)
open K1_14 (L liftPoly)
open K1 (K)
open Iris71.Geo (physicalPoint)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m a b : ℕ} {U : Submodule L Source2} {P : Source2}
variable {g : Decoders} {t : Finset K} {w z : K} {d : Fin 5 →₀ ℕ}
def headSize (d : Fin 5 →₀ ℕ) := d 0 + d 1 + d 2
def tailSize (d : Fin 5 →₀ ℕ) := d 3 + d 4
theorem remove_support {x : Fin 5 → BaseField} {j : Fin 5} {F : Jets5}
    (hd : d ∈ (around x F).support) (hp : 0 < d j) (hc : d j < p7000) :
    d - Finsupp.single j 1 ∈ (around x (pderiv j F)).support := by
  rw [around_partial]
  exact support_remove hd hp fun hh => (not_le.mpr hc)
    (Nat.le_of_dvd hp ((CharP.cast_eq_zero_iff BaseField p7000 _).mp hh))
theorem jet_support (hz : tailSize d = 0) (he : headSize d = m) (hm : m < p7000)
    (ho : OrderAt (specialize P (z-w)) (liftPoly (g z)) (m+1))
    (hd : d ∈ (around (physicalPoint g w z) (entry P)).support) : False := by
  induction m generalizing P d with
  | zero =>
    have h₀ : d = 0 := by
      unfold headSize at he
      unfold tailSize at hz
      ext j
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> simp only [Finsupp.zero_apply] <;> omega
    rw [h₀,mem_support_iff,around_eval,eval_entry,zero_at P (z-w) (g z) ho,map_zero] at hd
    exact hd rfl
  | succ m ih =>
    have hex : ∃ j : Fin 3, 0 < d (head3 j) := by
      unfold headSize at he
      have : 0 < d 0 ∨ 0 < d 1 ∨ 0 < d 2 := by omega
      rcases this with h|h|h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    obtain ⟨j,hj⟩ := hex
    have h₀ : head3 j = 0 ∨ head3 j = 1 ∨ head3 j = 2 := by
      fin_cases j <;> decide
    have hc : d (head3 j) < p7000 := by
      unfold headSize at he;rcases h₀ with h|h|h <;> rw [h] <;> omega
    have hd' := remove_support hd hj hc
    rw [head_partial] at hd'
    refine ih ?_ ?_ (by omega) ?_ hd'
    · rcases h₀ with h|h|h <;> simpa [tailSize,h] using hz
    · unfold headSize at he
      rcases h₀ with h|h|h <;> rw [h] at hj <;> simp [headSize,h] <;> omega
    · rw [row_partial]
      exact step_vanish _ ho
theorem z_mixed (P : Source2) (a b : ℕ) :
    pderiv 3 (entry (mixed a b P)) = entry (mixed (a+1) b P) := by
  rw [label_z,Koala7054.Contact.mixed,Koala7054.Contact.mixed,(seed_comm 0 1).iterate_right b _,Function.iterate_succ_apply']
theorem v_mixed (P : Source2) (a b : ℕ) :
    pderiv 4 (entry (mixed a b P)) = entry (mixed a (b+1) P) := by
  rw [label_v,Koala7054.Contact.mixed,Koala7054.Contact.mixed,Function.iterate_succ_apply']
theorem Supply.tag_support (s : Supply g w t h U) (hi : i < horizon h) (hp : P ∈ layer U h i)
    (hz : z ∈ t) (ht : tailSize d = m)
    (hm : (45478+h)*headSize d + 3*h*(m+a+b) ≤ i)
    (hd : d ∈ (around (physicalPoint g w z) (entry (mixed a b P))).support) : False := by
  have hx : i < 6*p7000 := hi.trans (small_height s.hi)
  have hh : 6 ≤ 3*h := by have := s.lo;omega
  induction m generalizing a b d with
  | zero =>
    have hm' : headSize d < p7000 := by
      have h₀ := Nat.mul_le_mul_right (headSize d) (by omega : 6 ≤ 45478+h)
      omega
    exact jet_support ht rfl hm' (s.contact i hi P hp z hz a b _ (by simpa using hm)) hd
  | succ m ih =>
    have hc : m+1 < p7000 := by
      have h₀ := Nat.mul_le_mul_left (3*h) (by omega : m+1 ≤ m+1+a+b)
      have h₁ := Nat.mul_le_mul_right (m+1) hh
      omega
    unfold tailSize at ht
    by_cases hz₃ : 0 < d 3
    · have hd' := remove_support hd hz₃ (by omega)
      rw [z_mixed] at hd'
      refine ih ?_ ?_ hd'
      · simp [tailSize];omega
      · simp [headSize] at hm ⊢
        rw [show m+(a+1)=m+1+a by omega];exact hm
    · have hd' := remove_support hd (by omega : 0 < d 4) (by omega)
      rw [v_mixed] at hd'
      refine ih ?_ ?_ hd'
      · simp [tailSize];omega
      · simp [headSize] at hm ⊢
        rw [show m+a+(b+1)=m+1+a+b by omega];exact hm
def loadWeights (G C : ℕ) : Fin 5 → ℕ := ![G,G,G,C,C]
theorem weight_formula (G C : ℕ) (d : Fin 5 →₀ ℕ) :
    Finsupp.weight (loadWeights G C) d = G*headSize d + C*tailSize d := by
  simp [Finsupp.weight_eq_sum,Fin.sum_univ_five,loadWeights,headSize,tailSize]
  ring
theorem Supply.level_order (s : Supply g w t h U) (hi : i < horizon h) (hp : P ∈ layer U h i)
    (hz : z ∈ t) :
    WOrd (loadWeights (45478+h) (3*h)) (physicalPoint g w z) (entry P) (i+1) := by
  intro d hd
  rw [weight_formula]
  by_contra! hc
  exact s.tag_support (a:=0) (b:=0) hi hp hz rfl (by simpa using Nat.le_of_lt_succ hc) hd
end Atlas71.Physical
end
end

/- AtlasFiltration71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ ι K L : Type} [Field K] [Field L]
local notation "R" => MvPolynomial σ K
variable {w : σ → ℕ} {d : σ →₀ ℕ} {f g : MvPolynomial σ K} {s t : ℕ}
variable {I J : Ideal (MvPolynomial σ K)}
variable (e : (Fin 3 ⊕ ι) ≃ σ) (A : ι → ℕ) (Γ : Set (σ → K))
def sections (w : σ → ℕ) (t : ℕ) : Submodule K R where
  carrier := {f | f ∈ boxSpace e K 88021 28892 A ∧ ∀ x ∈ Γ, WOrd w x f t}
  zero_mem' := ⟨Submodule.zero_mem _,fun _ _ => WOrd.zero _ _ _⟩
  add_mem' hf hg := ⟨Submodule.add_mem _ hf.1 hg.1,fun x hx => (hf.2 x hx).add (hg.2 x hx)⟩
  smul_mem' c _ hf := ⟨Submodule.smul_mem _ c hf.1,fun x hx => (hf.2 x hx).smul c⟩
theorem sections_le (w : σ → ℕ) (t : ℕ) :
    sections e A Γ w t ≤ boxSpace e K 88021 28892 A := fun _ hf => hf.1
instance finite_sections [Fintype σ] [Fintype ι] (w : σ → ℕ) (t : ℕ) :
    Module.Finite K (sections e A Γ w t) := by
  have := (box_good e K 88021 28892 A).2
  exact Submodule.finiteDimensional_of_le (sections_le e A Γ w t)
def filtration (T : ℕ) (hw : ∀ i, 0 < w i) : Net K σ where
  w := w
  T := T
  V := sections e A Γ w
  initial := ⟨box_one e,fun _ _ _ _ => Nat.zero_le _⟩
  nested := fun _ _ h _ hf => ⟨hf.1,fun x hx => (hf.2 x hx).lower h⟩
  derive := fun _ _ hf i => ⟨box_partial e hf.1 i,fun x hx => (hf.2 x hx).partial i⟩
  bound := hw
theorem sample_top {x : σ → K} (hx : x ∈ Γ) (T : ℕ) (hw : ∀ i, 0 < w i) :
    (filtration e A Γ T hw).top (RingHom.ker ((aeval x : MvPolynomial σ K →ₐ[K] K))) = 0 := by
  let N := filtration e A Γ T hw
  let I := RingHom.ker ((aeval x : MvPolynomial σ K →ₐ[K] K))
  have hh : I ≠ ⊤ := by
    intro h
    have h₁ : aeval x (1 : R) = 0 := (Ideal.eq_top_iff_one I).mp h
    simp at h₁
  obtain ⟨f,hf,hn⟩ := N.attain hh
  exact Nat.eq_zero_of_not_pos fun ht => hn ((hf.2 x hx).vanish ht)
theorem sections_rank [Fintype σ] [Fintype ι] [Algebra L K] (ord : MonomialOrder σ)
    (n : ℕ) (p : Fin n → MvPolynomial σ L)
    (li : LinearIndependent L p) (hb : ∀ j, p j ∈ boxSpace e L 88021 28892 A)
    (ho : ∀ j x, x ∈ Γ → ∃ y : σ → L, algebraMap L K ∘ y = x ∧ WOrd w y (p j) t) :
    n ≤ Module.finrank K (sections e A Γ w t) := by
  let V := Submodule.span L (Set.range p)
  have hn : n = Module.finrank L V := by
    simpa [V] using (finrank_span_eq_card li).symm
  rw [hn]
  have : Module.Finite L V := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  apply larger_rank K ord
  have h : V ≤ ((sections e A Γ w t).restrictScalars L).comap
      (MvPolynomial.mapAlgHom (Algebra.ofId L K)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    change MvPolynomial.map (algebraMap L K) (p j) ∈ sections e A Γ w t
    refine ⟨(mem_restrictSupport_iff _).mpr
      (Set.Subset.trans (support_map_subset _ _) ((mem_restrictSupport_iff _).mp (hb j))),?_⟩
    intro x hx
    obtain ⟨y,rfl,hy⟩ := ho j x hx
    exact hy.map _
  exact fun f hf => h hf
end Atlas71.Multi
end
end
end AgMerge_Sky028

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasSchedule71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7054.Contact (specialize mixed seed_comm src)
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala6971.Order2 (Source2)
open K1_13 (OrderAt)
open K1_14 (L liftPoly)
open K1 (K)
open Iris71.Geo (physicalPoint slots point Ω)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m a b : ℕ} {U : Submodule L Source2} {P : Source2}
variable {g : Decoders} {t : Finset K} {w z : K} {d : Fin 5 →₀ ℕ}
open Module
def limits : Fin 2 → ℕ := ![3611999,277199]
def marks5 (g : Decoders) (w : K) (t : Finset K) := point g w '' (t : Set K)
structure Scale (h a b : ℕ) : Prop where
  low : 980 ≤ h
  high : h ≤ 5433
  pos : 0 < b
  heavy : b < a
  cover : b*(45478+h) ≤ 3*h*a
theorem scale_first (lo : 980 ≤ h) (hi : h ≤ 5433) : Scale h 15803 1000 :=
  ⟨lo,hi,by decide,by decide,by omega⟩
theorem scale_second (lo : 1515 ≤ h) (hi : h ≤ 5433) : Scale h 404 27 :=
  ⟨by omega,hi,by decide,by decide,by omega⟩
def weights (h a b : ℕ) := loadWeights (3*h*a) (3*h*b)
theorem Scale.dominates (s : Scale h a b) (j : Fin 5) :
    b * loadWeights (45478+h) (3*h) j ≤ weights h a b j := by
  fin_cases j <;> simp [weights,loadWeights] <;> first | exact s.cover | exact (mul_comm _ _).le
theorem Scale.le (s : Scale h a b) (j : Fin 5) : 3*h*b ≤ weights h a b j := by
  fin_cases j <;> simp [weights,loadWeights] <;> exact Nat.mul_le_mul_left _ s.heavy.le
theorem Scale.positive (s : Scale h a b) (j : Fin 5) : 0 < weights h a b j := by
  have := s.pos
  have := s.low
  exact lt_of_lt_of_le (by positivity) (s.le j)
def Scale.net (s : Scale h a b) (g : Decoders) (w : K) (t : Finset K) : Net Ω (Fin 5) :=
  filtration slots limits (marks5 g w t) (b*horizon h) s.positive
theorem Scale.valid (s : Scale h a b) : (s.net g w t).Valid p7000 := by
  intro j
  have hq : horizon h ≤ p7000*(3*h) := by
    have := s.low
    unfold horizon
    change _ ≤ 2130706433*(3*h)
    omega
  refine le_trans ?_ (Nat.mul_le_mul_left p7000 (s.le j))
  change b*horizon h ≤ _
  rw [mul_comm b,mul_assoc p7000 _ b |>.symm]
  exact Nat.mul_le_mul_right b hq
theorem Scale.sample (s : Scale h a b) (hz : z ∈ t) :
    (s.net g w t).top (RingHom.ker (aeval (R:=Ω) (point g w z))) = 0 :=
  sample_top slots limits (marks5 g w t) ⟨z,hz,rfl⟩ (b*horizon h) s.positive
theorem Supply.rank_at (s : Supply g w t h U) (r : Scale h a b)
    (hi : i < horizon h) :
    drop U h i ≤ finrank Ω ((r.net g w t).V (b*(i+1))) := by
  obtain ⟨p,hp,li⟩ := choose_layer (U:=U) hi
  refine sections_rank slots limits (marks5 g w t) MonomialOrder.lex _ (entry ∘ p)
    (entry_independent li) (fun j => entry_box (hp j)) ?_
  rintro j _ ⟨z,hz,rfl⟩
  exact ⟨physicalPoint g w z,rfl,(s.level_order hi (hp j) hz).raise b r.dominates⟩
end Atlas71.Physical
end
end

/- AtlasFrames71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Atlas71.Multi Koala73.Geometry MvPolynomial
open Koala7054.Contact (specialize mixed seed_comm src)
open Koala7000.IsolatedJet22J (BaseField p7000)
open Koala6971.Order2 (Source2)
open K1_13 (OrderAt)
open K1_14 (L liftPoly)
open K1 (K)
open Iris71.Geo (physicalPoint slots point Ω slotsT slotsS System R Generic)
open Koala73.Slices Koala73.Slices.Orbit
open scoped Classical
variable {h i m a b : ℕ} {U : Submodule L Source2} {P : Source2}
variable {g : Decoders} {t : Finset K} {w z : K} {d : Fin 5 →₀ ℕ}
open Module
def threeSlots : (Fin 3 ⊕ Fin 0) ≃ Fin 3 := finSumFinEquiv
def fourSlots : (Fin 3 ⊕ Fin 1) ≃ Fin 4 := finSumFinEquiv
def orderBoth : (Fin 0 ⊕ Fin 2) ≃ Fin 2 := finSumFinEquiv
def orderT : (Fin 1 ⊕ Fin 1) ≃ Fin 2 := finSumFinEquiv
def orderS : (Fin 1 ⊕ Fin 1) ≃ Fin 2 := orderT.trans (Equiv.swap 0 1)
theorem alignBoth : Aligned slots threeSlots slots orderBoth :=
  ⟨by intro j;fin_cases j <;> rfl,fun j => Fin.elim0 j,by intro j;fin_cases j <;> rfl⟩
theorem alignT : Aligned slots fourSlots slotsT orderT :=
  ⟨by intro j;fin_cases j <;> rfl,by intro j;fin_cases j;rfl,by intro j;fin_cases j;rfl⟩
theorem alignS : Aligned slots fourSlots slotsS orderS :=
  ⟨by intro j;fin_cases j <;> rfl,by intro j;fin_cases j;rfl,by intro j;fin_cases j;rfl⟩
abbrev full (r : Scale h a b) (g : Decoders) (w : K) (t : Finset K) (i : ℕ) :=
  sections slots limits (marks5 g w t) (weights h a b) (b*(i+1))
theorem Supply.bound_at (s : Supply g w t h U) (r : Scale h a b) (hi : i < horizon h) :
    levelRank U h i ≤ 6 * (finrank Ω (full r g w t i):ℚ) /
      (92151602049024 * ∏ j, ((limits j:ℚ)+1)) := by
  have hx : (92151602049024 * ∏ j, ((limits j:ℚ)+1)) = (denominator:ℚ) := by
    norm_num [limits,Fin.prod_univ_two,denominator]
  rw [hx,levelRank]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (s.rank_at r hi)) (by norm_num)
theorem Supply.five (s : Supply g w t h U) (r : Scale h a b) (hi : i < horizon h)
    (hr : 0 < levelRank U h i) :
    ∃ d, LayerData slots limits (full r g w t i) 5 (levelRank U h i) d := by
  have hv := s.bound_at r hi
  refine data_exists MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) ?_ hv
  intro hz
  rw [hz,finrank_bot,Nat.cast_zero,mul_zero,zero_div] at hv
  exact not_lt_of_ge hv hr
theorem Supply.three (s : Supply g w t h U) (r : Scale h a b) (hi : i < horizon h)
    (hr : 0 < levelRank U h i) :
    ∃ d, LayerData threeSlots (rest orderBoth limits)
      (liftSystem (Generic 2) (generic slots Ω) (full r g w t i)) 3 (levelRank U h i) d :=
  alignBoth.data MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) hr (s.bound_at r hi)
theorem Supply.fourS (s : Supply g w t h U) (r : Scale h a b) (hi : i < horizon h)
    (hr : 0 < levelRank U h i) :
    ∃ d, LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (full r g w t i)) 4 (levelRank U h i) d :=
  alignS.data MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) hr (s.bound_at r hi)
theorem Supply.fourT (s : Supply g w t h U) (r : Scale h a b) (hi : i < horizon h)
    (hr : 0 < levelRank U h i) :
    ∃ d, LayerData fourSlots (rest orderT limits)
      (liftSystem (Generic 1) (generic slotsT Ω) (full r g w t i)) 4 (levelRank U h i) d :=
  alignT.data MonomialOrder.lex (by simp) (sections_le _ _ _ _ _) hr (s.bound_at r hi)
end Atlas71.Physical
end
end

/- AtlasPay71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {δ : MvPolynomial σ K →ₐ[K] L} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable [Fintype σ] {N : Net K σ}
variable [Finite τ] {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable {D : Submodule F (MvPolynomial τ F)} {S : List (Ideal (MvPolynomial τ F))} [Infinite F]
variable {ι : Type} {U : Finset ι} {J' : ι → Ideal (MvPolynomial τ F)} {m : ι → ℕ} {v : ι → ℚ}
theorem Probe.prime (P : Probe N π J n b) : J.IsPrime := P.center ▸ P.T.prime
theorem Probe.squared (P : Probe N π J (n+2) b) (hd : dim J = n)
    (hS : Removed (discount (enlarge (liftSystem F π (N.V t))) x) n S)
    (ht : t ≤ N.T) (hf : f ≠ 0) (he : π f = x*y) :
    ((t - N.top (J.comap π) - van N (J.comap π) f : ℕ) : ℚ)^2 ≤
      (S.map (P.T.mass n)).sum := by
  let l := t - N.top (J.comap π) - van N (J.comap π) f
  have ho := P.removed t ht x y f he hf
  by_cases hl : 0 < l
  · have h := hS.localTest P.T (by rw [P.center,hd])
      (by rw [P.center]; exact Ideal.span_le.mpr fun g hg => P.vanish _ _ (ho g hg) hl) l ho
    rwa [P.initial,mul_one] at h
  · change ((l : ℚ)^2) ≤ _
    rw [Nat.eq_zero_of_not_pos hl,Nat.cast_zero,zero_pow (by decide)]
    apply List.sum_nonneg
    intro q hq
    obtain ⟨Q,hh,rfl⟩ := List.mem_map.mp hq
    exact P.T.nonneg (hS.has Q hh).2.2.le
theorem paid_squares
    (hD : Good D) (hd : ∀ i ∈ U, dim (J' i) = n)
    (hj : Set.InjOn J' U)
    (P : ∀ i, Probe N π (J' i) (n+2) (m i))
    (hw : ∀ i ∈ U, 0 ≤ v i) (hm : ∀ i ∈ U, v i * m i ≤ deg (J' i) D)
    (hS : Removed (discount (enlarge (liftSystem F π (N.V t))) x) n S)
    (ht : t ≤ N.T) (hf : f ≠ 0) (he : π f = x*y) :
    (∑ i ∈ U, v i * ((t - N.top ((J' i).comap π) - van N ((J' i).comap π) f : ℕ) : ℚ)^2) ≤
      fee D S := by
  refine collect (T:=fun i => (P i).T) (v:=v) (n:=n) hD
    (fun Q hQ => ⟨(hS.has Q hQ).1,(hS.has Q hQ).2.2⟩) ?_ ?_ ?_ ?_
  · intro i hi;rw [(P i).center,hd i hi]
  · intro i hi j hk he
    change (P i).T.center = (P j).T.center at he
    rw [(P i).center,(P j).center] at he
    exact hj hi hk he
  · intro i hi
    rw [(P i).center]
    have hb := (P i).bound
    rw [hd i hi] at hb
    exact (mul_le_mul_of_nonneg_left hb (hw i hi)).trans (hm i hi)
  · exact fun i hi => mul_le_mul_of_nonneg_left
      ((P i).squared (hd i hi) hS ht hf he) (hw i hi)
end Atlas71.Multi
end
end

/- AtlasCascade71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K ι : Type} [Field K] [Finite σ] [Infinite K]
local notation "A" => MvPolynomial σ K
variable {I J P : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)}
variable {n m r j t : ℕ} {S : List (Ideal (MvPolynomial σ K))}
variable {U : Finset ι} {T : ι → JetTest σ K}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
def spreadCost (U : Finset ι) (T : ι → JetTest σ K) (v : ℕ → ι → ℚ) (j : ℕ) (P : Ideal A) :=
  ∑ i ∈ U, v j i * (T i).mass j P
structure Cascade (D : Submodule K A) (U : Finset ι) (T : ι → JetTest σ K)
    (v : ℕ → ι → ℚ) (n : ℕ) : Prop where
  good : Good D
  nonneg : ∀ j ≤ n, ∀ i ∈ U, 0 ≤ v j i
  nested : ∀ i ∈ U, ∀ k ∈ U, (T i).center ≤ (T k).center → i = k
  single : ∀ i ∈ U, let j := dim (T i).center
    v j i * (T i).mass j (T i).center ≤ deg (T i).center D
  choose : ∀ j < n, ∀ P : Ideal A, P.IsPrime → dim P = j+1 → (∃ i ∈ U, P < (T i).center) →
    ∃ x ∈ D, x ∉ P ∧ ∀ i ∈ U, P < (T i).center →
      ∃ t : ℕ, (T i).order x t ∧ v (j+1) i ≤ v j i * t
omit [Infinite K] in
theorem Cascade.list (_h : Cascade D U T v n)
    (hS : ∀ Q ∈ S, Q.IsPrime ∧ dim Q = j) (_hj : j ≤ n)
    (h₀ : ∀ Q : Ideal A, Q.IsPrime → dim Q = j → spreadCost U T v j Q ≤ deg Q D) :
    (∑ i ∈ U, v j i * (S.map ((T i).mass j)).sum) ≤ fee D S :=
  list_bound (g:=fun P => deg P D) (m:=fun i => (T i).mass j) fun Q hQ =>
    h₀ Q (hS Q hQ).1 (hS Q hQ).2
theorem Cascade.bound (h : Cascade D U T v n) (hj : j ≤ n)
    (hp : P.IsPrime) (hd : dim P = j) : spreadCost U T v j P ≤ deg P D := by
  induction j generalizing P
  all_goals
    by_cases hx : ∃ i ∈ U, (T i).center = P
    · obtain ⟨i,hi,rfl⟩ := hx
      rw [spreadCost,sum_eq_single_of_mem i hi]
      · simpa [hd] using h.single i hi
      intro k hk hn
      have he : ¬ (T i).center ≤ (T k).center := fun ht => hn (h.nested i hi k hk ht).symm
      rw [(T k).away he,mul_zero]
    by_cases hi : ∃ i ∈ U, P < (T i).center
    rotate_left
    · rw [spreadCost,sum_eq_zero]
      · exact deg_nonneg h.good _
      intro i hu
      have he : ¬ P ≤ (T i).center := by
        intro hl
        rcases hl.eq_or_lt with he|he
        · exact hx ⟨i,hu,he.symm⟩
        exact hi ⟨i,hu,he⟩
      rw [(T i).away he,mul_zero]
  next =>
    obtain ⟨i,_,hi⟩ := hi
    have := dim_strict hp hi (T i).prime.ne_top
    omega
  next j ih =>
    obtain ⟨x,hx',hx₀,hs⟩ := h.choose j hj P hp hd hi
    obtain ⟨S,hS⟩ := proper_cut hp hx₀ hd
    have hu := hS.globals (List.replicate j D) D (ProperList.replicate h.good j)
      (by simp) h.good hx'
    rw [← fee_eq (fun Q hQ => (hS.has Q hQ).2.2.2)] at hu
    have hh : fee D S ≤ deg P D := by rw [deg,hd,List.replicate_succ];exact hu
    have hc := h.list (S:=S) (fun Q hQ => ⟨(hS.has Q hQ).1,(hS.has Q hQ).2.2.2⟩)
      (by omega) (fun Q hQ hQ' => ih (by omega) hQ hQ')
    apply le_trans _ (hc.trans hh)
    apply sum_le_sum
    intro i hU
    by_cases he : P ≤ (T i).center
    · obtain ⟨t,ht,hv⟩ := hs i hU (lt_of_le_of_ne he (fun h => hx ⟨i,hU,h.symm⟩))
      calc
        _ ≤ v j i * t * (T i).mass (j+1) P :=
          mul_le_mul_of_nonneg_right hv ((T i).nonneg hd.le)
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hS.germs _ _ ht) (h.nonneg _ (by omega) i hU)
    rw [(T i).away he,mul_zero]
    apply mul_nonneg (h.nonneg _ (by omega) i hU)
    apply List.sum_nonneg
    intro q hq
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp hq
    exact (T i).nonneg (hS.has Q hQ).2.2.2.le
end Atlas71.Multi
end
end

/- AtlasFlow71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K ι : Type} [Field K] [Finite σ] [Infinite K]
local notation "A" => MvPolynomial σ K
variable {I J P : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)}
variable {n m r j t : ℕ} {S : List (Ideal (MvPolynomial σ K))}
variable {U : Finset ι} {T : ι → JetTest σ K}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
def reserve (b : ℕ → ℚ) : ℕ → (ℕ → ℕ) → ℚ
| 0, _ => 0
| n+1, d => b n * ((d 0 : ℚ) - (d 1 : ℚ)) + reserve b n (fun i => d (i+1))
structure Flow (D E : Submodule K A) (U : Finset ι) (T : ι → JetTest σ K)
    (v : ℕ → ι → ℚ) (c b : ℕ → ℚ) (n : ℕ) : Prop extends Cascade D U T v n where
  sub : E ≤ D
  scale : ∀ j ≤ n, 0 ≤ c j
  price : ∀ j < n, 0 ≤ b j
  through : ∀ i ∈ U, ∀ x ∈ E, x ∈ (T i).center
  level : ∀ j < n, ∀ i ∈ U, dim (T i).center ≤ j →
    ∃ t : ℕ, (∀ x ∈ E, (T i).order x t) ∧ c (j+1) * v (j+1) i ≤ c j * v j i * t
  incident : ∀ j < n, ∀ P : Ideal A, P.IsPrime → dim P = j → hull E ≤ P →
    (∃ i ∈ U, P ≤ (T i).center) → c j ≤ b j
theorem Flow.fee_le (h : Flow D E U T v c b n) (hj : j < n)
    (hs : ∀ P ∈ S, P.IsPrime ∧ dim P = j ∧ hull E ≤ P) :
    (∑ i ∈ U, c j * v j i * (S.map ((T i).mass j)).sum) ≤ b j * fee D S := by
  have he : b j * fee D S = (S.map (fun P => b j * deg P D)).sum := by
    simp [fee,List.sum_map_mul_left]
  rw [he]
  apply list_bound (m:=fun i => (T i).mass j)
  intro P hP
  obtain ⟨hp,hd,hx⟩ := hs P hP
  by_cases hi : ∃ i ∈ U, P ≤ (T i).center
  · have hu := h.toCascade.bound hj.le hp hd
    have hl := h.incident _ hj P hp hd hx hi
    calc
      _ = c j * spreadCost U T v j P := by simp only [spreadCost,mul_sum,mul_assoc]
      _ ≤ c j * deg P D := mul_le_mul_of_nonneg_left hu (h.scale j hj.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right hl (deg_nonneg h.good _)
  rw [sum_eq_zero]
  · exact mul_nonneg (h.price j hj) (deg_nonneg h.good _)
  intro i hi'
  rw [(T i).away (fun h => hi ⟨i,hi',h⟩),mul_zero]
theorem Flow.zero (h : Flow D E U T v c b n) (p : Stage D E I j d)
    (i : ι) (hi : i ∈ U) (hd : j ≤ dim (T i).center) : (T i).mass j I = 0 := by
  obtain ⟨x,hx,hn⟩ := p.free
  exact hn.mass_zero _ (h.through i hi _ hx) p.dim_le hd
theorem Flow.piece (h : Flow D E U T v c b n) (p : Stage D E I (j+1) d)
    (hj : j < n) (s : OrbitStep D E I J j S) (i : ι) (hi : i ∈ U) :
    c (j+1) * v (j+1) i * (T i).mass (j+1) I ≤
    c j * v j i * (S.map ((T i).mass j)).sum + c j * v j i * (T i).mass j J := by
  have hv := mul_nonneg (h.scale j hj.le) (h.nonneg j hj.le i hi)
  rw [← mul_add]
  rcases lt_or_ge j (dim (T i).center) with hd|hd
  · rw [h.zero p i hi hd,mul_zero]
    apply mul_nonneg hv
    refine add_nonneg (List.sum_nonneg ?_) ((T i).nonneg s.dim_le)
    intro q hq
    obtain ⟨Q,hQ,rfl⟩ := List.mem_map.mp hq
    exact (T i).nonneg (s.has Q hQ).2.2.2.le
  obtain ⟨t,ht,hv'⟩ := h.level j hj i hi hd
  apply le_trans (mul_le_mul_of_nonneg_right hv' ((T i).nonneg p.dim_le))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (s.germs _ _ ht) hv
theorem Flow.bound (h : Flow D E U T v c b n) (p : Stage D E I j d) (hj : j ≤ n) :
    c j * spreadCost U T v j I ≤ reserve b j d := by
  induction j generalizing I d with
  | zero =>
    rw [spreadCost,sum_eq_zero,mul_zero,reserve]
    intro i hi;rw [h.zero p i hi (Nat.zero_le _),mul_zero]
  | succ j ih =>
    obtain ⟨J,S,hs,p'⟩ := p.next
    have h₁ := h.fee_le (S:=S) hj (fun P hP =>
      ⟨(hs.has _ hP).1,(hs.has _ hP).2.2.2,(hs.has _ hP).2.2.1⟩)
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (p.budget hs h.sub) (h.price _ hj))
    have h₃ := ih p' (by omega)
    have hu := sum_le_sum (h.piece p hj hs)
    rw [sum_add_distrib] at hu
    rw [reserve]
    simp only [spreadCost,mul_sum,← mul_assoc] at h₃ ⊢
    exact hu.trans (add_le_add h₂ h₃)
end Atlas71.Multi
end
end

/- AtlasStream71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K ι : Type} [Field K] [Finite σ] [Infinite K]
local notation "A" => MvPolynomial σ K
variable {I J P : Ideal (MvPolynomial σ K)}
variable {D E : Submodule K (MvPolynomial σ K)}
variable {n m r j t : ℕ} {S : List (Ideal (MvPolynomial σ K))}
variable {U : Finset ι} {T : ι → JetTest σ K}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ}
def stream (b : ℕ → ℚ) : ℕ → (ℕ → ℚ) → ℚ
| 0, _ => 0
| n+1, d => b n * (d 0 - d 1) + stream b n (fun i => d (i+1))
theorem reserve_div (b : ℕ → ℚ) (n : ℕ) (d : ℕ → ℕ) (w : ℚ) :
    reserve b n d / w = stream b n (fun i => (d i:ℚ) / w) := by
  induction n generalizing d with
  | zero => rw [reserve,stream,zero_div]
  | succ n ih =>
    rw [reserve,stream,add_div,ih,mul_div_assoc,sub_div]
def scaledCash (n : ℕ) (Λ W : ℚ) (v : ℕ → ι → ℚ) (j : ℕ) (i : ι) :=
  v j i * W / Λ^(n-j)
theorem scaled_transfer (hΛ : 0 < Λ) (hW : 0 ≤ W)
    (hj : j < n) {a z : ℚ} {i : ι}
    (hc : z * v (j+1) i ≤ a * v j i * (t/Λ)) :
    z * scaledCash n Λ W v (j+1) i ≤ a * scaledCash n Λ W v j i * t := by
  rw [scaledCash,scaledCash,show n-j = (n-(j+1))+1 by omega,pow_succ]
  have ht := mul_le_mul_of_nonneg_right hc (div_nonneg hW (pow_pos hΛ (n-(j+1))).le)
  convert ht using 1 <;> ring
theorem Flow.stream_cost (h : Flow D E U T (scaledCash n Λ (d 0) v) c b n)
    (p : Stage D E ⊥ n d) (hc : c n = 1) (ht : ∀ i ∈ U, (T i).mass n ⊥ = 1) :
    ∑ i ∈ U, v n i ≤ stream b n (ratio d) := by
  have hh := h.bound p le_rfl
  rw [hc,one_mul,spreadCost] at hh
  simp only [scaledCash,Nat.sub_self,pow_zero,div_one] at hh
  unfold ratio
  rw [← reserve_div]
  apply (le_div_iff₀ (by exact_mod_cast p.positive 0 (Nat.zero_le _))).mpr
  rw [sum_mul]
  apply le_trans _ hh
  apply sum_le_sum
  intro i hi
  rw [ht _ hi,mul_one]
end Atlas71.Multi
end
end

/- AtlasClip71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {δ : MvPolynomial σ K →ₐ[K] L} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable [Fintype σ] {N : Net K σ}
variable [Finite τ] {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
def Net.clip (N : Net K σ) (c : ℕ) (hc : 0 < c) : Net K σ where
  T := 0
  w i := min (N.w i) c
  V _ := ⊤
  initial := Submodule.mem_top
  nested := fun _ _ _ => le_rfl
  derive := fun _ _ _ _ => Submodule.mem_top
  bound := fun i => lt_min (N.bound i) hc
theorem Net.clipped (N : Net K σ) (hc : 0 < c) (hf : f ≠ 0) :
    min (van N I f) c ≤ van (N.clip c hc) I f := by
  by_cases hi : I.IsPrime
  case neg => simp [van,hi]
  rw [van_eq _ hi,van_eq _ hi,orderAt_iff hf]
  intro d hd
  have hh := ((orderAt_iff (δ:=geomPoint I) (w:=N.w) hf).mp le_rfl) _ hd
  by_cases h : ∃ i ∈ d.support, c ≤ N.w i
  · obtain ⟨i,hi,he⟩ := h
    refine (min_le_right _ _).trans ?_
    rw [Finsupp.weight_eq_sum]
    refine le_trans ?_ (single_le_sum (f:=fun j => d j • (N.clip c hc).w j)
      (fun _ _ => Nat.zero_le _) (mem_univ i))
    rw [smul_eq_mul,show (N.clip c hc).w i = c from min_eq_right he]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
  push Not at h
  have he : Finsupp.weight (N.clip c hc).w d = Finsupp.weight N.w d := by
    simp only [Finsupp.weight_apply,Finsupp.sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [show (N.clip c hc).w i = N.w i from min_eq_left (h _ hi).le]
  rw [he]
  exact (min_le_left _ _).trans hh
theorem probe_one [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (hπ : Restriction π) (hj : J.IsPrime) (ha : N.Valid p)
    (hf : f ∈ J.comap π) {i : σ} (hi : pderiv i f ∉ J.comap π)
    (hb : ∀ j, N.w j ≤ c) (hd : dim (J.comap π) + 2 = Fintype.card σ)
    (hn : dim J+r = dim (J.comap π)) (hn' : Fintype.card σ = n+r) :
    Nonempty (Probe N π J n (N.w i * c)) := by
  have he : (univ.erase i).card = Fintype.card σ - 1 := by simp
  refine get_probe (u:=univ.erase i) hπ hj ha ?_ (fun j _ => hb j) (by omega) hn hn' ?_
  · letI := hj.comap π
    apply solves_one (f:=f) N.bound
    · rwa [ker_geomPoint]
    · rwa [ker_geomPoint]
  · rw [normalProduct_erase _ (mem_univ i),show normalProduct N.w univ = 1 by
      simp [normalProduct],one_mul,show (univ.erase i).card - dim (J.comap π) = 1 by omega,pow_one]
theorem probe_two [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (hπ : Restriction π) (hj : J.IsPrime) (ha : N.Valid p)
    (hf : f ∈ J.comap π) (hg : g ∈ J.comap π) {i j : σ} (hij : i ≠ j)
    (hi : pderiv i f * pderiv j g - pderiv j f * pderiv i g ∉ J.comap π)
    (hb : ∀ j, N.w j ≤ c) (hd : dim (J.comap π) + 2 + b = Fintype.card σ)
    (hn : dim J+r = dim (J.comap π)) (hn' : Fintype.card σ = n+r) :
    Nonempty (Probe N π J n (N.w i * N.w j * c^b)) := by
  have hm : j ∈ (univ.erase i) := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have he : ((univ.erase i).erase j).card = Fintype.card σ - 1 - 1 := by
    rw [card_erase_of_mem hm,card_erase_of_mem (mem_univ _),card_univ]
  refine get_probe (u:=(univ.erase i).erase j) hπ hj ha ?_ (fun k _ => hb k) (by omega) hn hn' ?_
  · letI := hj.comap π
    apply solves_two (f:=f) (g:=g) N.bound _ _ hij
    all_goals rwa [ker_geomPoint]
  · rw [normalProduct_erase _ hm,normalProduct_erase _ (mem_univ i),
      show normalProduct N.w univ = 1 by simp [normalProduct],one_mul,
      show ((univ.erase i).erase j).card - dim (J.comap π) = b by omega]
end Atlas71.Multi
end
end

/- AtlasCopies71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ k ι : Type} [Field k] [Finite σ]
local notation "R" => MvPolynomial σ k
variable {I P : Ideal (MvPolynomial σ k)}
variable {D : Submodule k (MvPolynomial σ k)}
variable {n : ℕ} {S : List (Ideal (MvPolynomial σ k))}
variable {U : Finset ι} {T : ι → JetTest σ k}
variable {v b : ι → ℚ} {g : Ideal (MvPolynomial σ k) → ℚ}
variable [Infinite k] {J : ι → Ideal (MvPolynomial σ k)} {x y : MvPolynomial σ k}
variable {E : Submodule k (MvPolynomial σ k)}
def copies (S : List (Ideal R)) (P : Ideal R) :=
  (S.map (fun Q => if Q = P then (1:ℚ) else 0)).sum
theorem copies_nonneg (S : List (Ideal R)) (P : Ideal R) : 0 ≤ copies S P := by
  induction S with
  | nil => simp [copies]
  | cons Q S ih =>
    simp only [copies,List.map_cons,List.sum_cons] at *
    exact add_nonneg (by split <;> norm_num) ih
theorem copies_tally (T : JetTest σ k) (hd : dim T.center = n)
    (hs : ∀ P ∈ S, P.IsPrime ∧ dim P = n) :
    (S.map (T.mass n)).sum = copies S T.center * T.mass n T.center := by
  induction S with
  | nil => simp [copies]
  | cons Q S ih =>
    have ht := hs Q (by simp)
    have hq : T.mass n Q = (if Q = T.center then (1:ℚ) else 0) * T.mass n T.center := by
      split
      · next he => rw [he,one_mul]
      next he =>
        rw [zero_mul];exact T.away fun h => he
          (prime_eq_of_dim ht.1 T.prime.ne_top h (by rw [hd,ht.2]))
    rw [List.map_cons,List.sum_cons,ih (fun P hp => hs _ (by simp [hp])),hq]
    simp [copies,add_mul]
theorem Joint.tally (H : Joint I n S) (T : JetTest σ k) (hd : dim T.center = n) :
    T.mass n I ≤ copies S T.center * T.mass n T.center :=
  (H.germs T).trans_eq (copies_tally T hd fun P hP => ⟨(H.has P hP).1,(H.has P hP).2.2⟩)
theorem copies_collect (hD : Good D)
    (hinj : Set.InjOn J U) :
    (∑ i ∈ U, copies S (J i) * deg (J i) D) ≤ fee D S := by
  induction S with
  | nil => simp [copies,fee]
  | cons P S ih =>
    have h : (∑ i ∈ U, (if P = J i then (1:ℚ) else 0) * deg (J i) D) ≤ deg P D := by
      by_cases he : ∃ i ∈ U, P = J i
      · obtain ⟨i,hi,rfl⟩ := he
        rw [sum_eq_single_of_mem i hi]
        · simp
        intro j hj hne
        rw [if_neg (fun he => hne (hinj hj hi he.symm)),zero_mul]
      push Not at he
      rw [sum_eq_zero fun i hi => by rw [if_neg (he i hi),zero_mul]]
      exact deg_nonneg hD _
    simp only [copies,fee,List.map_cons,List.sum_cons,add_mul,sum_add_distrib] at *
    exact add_le_add h ih
theorem Joint.total (H : Joint I n S) (hD : Good D) :
    fee D S ≤ mixed I (List.replicate n D) := by
  rw [fee_eq (n:=n) (fun P hp => (H.has P hp).2.2),mixed_list,mixed]
  exact Int.cast_le.mpr (H.budget _ (ProperList.replicate hD n) (by simp))
def pairIdeal (x y : R) := Ideal.span {x} ⊔ Ideal.span {y}
theorem pair_total (hD : Good D) (hE : Good E)
    (hd : dim (⊥ : Ideal R) ≤ n+2) (hx : x ≠ 0) (hy : NZ (Ideal.span {x}) y)
    (hx' : x ∈ E) (hy' : y ∈ E) :
    ∃ S, Joint (pairIdeal x y) n S ∧
      fee D S ≤ mixed ⊥ (E :: E :: List.replicate n D) := by
  have h₁ := (NZ.bot hx).cut_dim hd
  rw [bot_sup_eq] at h₁
  obtain ⟨S,hs⟩ := weighted_cycle _ (hy.cut_dim h₁)
  refine ⟨S,hs,(hs.total hD).trans ?_⟩
  have hl := ProperList.replicate hD n
  refine (hy.mixed_cut hl (by simpa using h₁) hE hy').trans ?_
  have hf := (NZ.bot hx).mixed_cut (hl.cons hE) (by simpa using hd) hE hx'
  rwa [bot_sup_eq] at hf
theorem Joint.pair_local (H : Joint (pairIdeal x y) n S)
    (hd : dim (⊥ : Ideal R) ≤ n+2) (hx : x ≠ 0) (hy : NZ (Ideal.span {x}) y)
    (T : JetTest σ k) (ht : dim T.center = n) (hi : T.mass (n+2) ⊥ = 1)
    {a b : ℕ} (ha : T.order x a) (hb : T.order y b) :
    (a:ℚ)*b ≤ copies S T.center * T.mass n T.center := by
  have h₁ := (NZ.bot hx).cut_dim hd
  have hu := T.cut_mass ha hd h₁
  rw [bot_sup_eq] at h₁ hu
  rw [hi,mul_one] at hu
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)).trans
    ((T.cut_mass hb h₁ (hy.cut_dim h₁)).trans (H.tally T ht))
end Atlas71.Multi
end
end

/- AtlasLight71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L τ F : Type} [Field K] [Field L] [Algebra K L] [Field F] [Algebra K F]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
local notation "Germ" => MvPolynomial σ L
variable {w : σ → ℕ} {s t : ℕ}
variable {f g : MvPolynomial σ K} {x y : MvPolynomial τ F}
variable {I : Ideal (MvPolynomial σ K)} {J : Ideal (MvPolynomial τ F)}
variable {δ : MvPolynomial σ K →ₐ[K] L} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable [Fintype σ] {N : Net K σ}
variable [Finite τ] {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable [Infinite F] {S : List (Ideal (MvPolynomial τ F))} {i : σ}
theorem Probe.pair (P : Probe N π J (n+2) b)
    (hp : Restriction π) (hd : dim J = n) (hd' : dim (⊥ : Ideal B) ≤ n+2)
    (H : Joint (pairIdeal (π f) (π (pderiv i f))) n S)
    (hf : f ≠ 0) (hi : pderiv i f ≠ 0) (hy : NZ (Ideal.span {π f}) (π (pderiv i f))) :
    (van N (J.comap π) f:ℚ) * ((van N (J.comap π) f - N.w i : ℕ):ℚ) ≤
      copies S J * b := by
  have h₁ := (map_ne_zero_iff π hp.1).mpr hf
  have ht := H.pair_local hd' h₁ hy P.T (by rw [P.center,hd]) P.initial
    (P.direct _ hf) (P.direct _ hi)
  rw [P.center] at ht
  have hm := P.bound
  rw [hd] at hm
  have hv := van_partial N ((P.center ▸ P.T.prime : J.IsPrime).comap π) hf hi
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) (Nat.cast_nonneg _)).trans
    (ht.trans (mul_le_mul_of_nonneg_left hm (copies_nonneg _ _)))
theorem light_pair (p : ℕ) [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (hp : Restriction π) (hj : J.IsPrime) (hd : dim J = n) (hd' : dim (⊥ : Ideal B) ≤ n+2)
    (H : Joint (pairIdeal (π f) (π (pderiv i f))) n S)
    (hf : f ≠ 0) (hi : pderiv i f ≠ 0) (hy : NZ (Ideal.span {π f}) (π (pderiv i f)))
    (hg : g ∈ J.comap π) {j : σ} (hjg : pderiv j g ∉ J.comap π) (he : N.w j = N.w i)
    (hc : dim (J.comap π)+2 = Fintype.card σ)
    (hn : dim J+r = dim (J.comap π)) :
    (van N (J.comap π) f:ℚ) - N.w i ≤ copies S J * N.w i := by
  let a := van N (J.comap π) f
  by_cases ha : 0 < a
  case neg =>
    change (a:ℚ) - _ ≤ _
    rw [Nat.eq_zero_of_not_pos ha,Nat.cast_zero]
    exact (sub_nonpos.mpr (Nat.cast_nonneg _)).trans (mul_nonneg (copies_nonneg _ _) (Nat.cast_nonneg _))
  let N' := N.clip a ha
  obtain ⟨P⟩ := probe_one (p:=p) (n:=n+2) (N:=N') (c:=a) hp hj
    (fun _ => Nat.zero_le _) hg hjg (fun k => min_le_right _ _) hc hn (by omega)
  have h := P.pair hp hd hd' H hf hi hy
  have hx : a ≤ van N' (J.comap π) f := by
    have hh := N.clipped (I:=J.comap π) ha hf
    exact (min_eq_right (le_refl a)).symm.le.trans hh
  have hw : N'.w i ≤ N.w i := min_le_left _ _
  have h' : a - N.w i ≤ van N' (J.comap π) f - N'.w i := by omega
  have hk : N'.w j ≤ N.w i := (min_le_left _ _).trans_eq he
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr ha : (0:ℚ) < a)
  have hh : (a:ℚ) - N.w i ≤ ((a - N.w i:ℕ):ℚ) := by
    rw [sub_le_iff_le_add];exact_mod_cast (show a ≤ a - N.w i + N.w i by omega)
  refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans
    ((mul_le_mul (Nat.cast_le.mpr hx) (Nat.cast_le.mpr h') (Nat.cast_nonneg _)
        (Nat.cast_nonneg _)).trans (h.trans ?_))
  rw [Nat.cast_mul]
  change _ ≤ (a:ℚ) * _
  rw [mul_comm (a:ℚ),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (Nat.cast_nonneg _)) (copies_nonneg _ _)
end Atlas71.Multi
end
end

/- AtlasIncident71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry Module
open scoped Classical
variable {σ τ ι K : Type} [Field K] [Fintype τ] [Fintype ι]
variable (e : (τ ⊕ ι) ≃ σ)
variable {A : ι → ℕ} {F : Set (σ →₀ ℕ)} {H : Set (τ →₀ ℕ)}
variable {V : Submodule K (MvPolynomial σ K)} {f : MvPolynomial σ K}
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ (Param K ι)
local notation "π" => generic e K
variable {J : Ideal (MvPolynomial τ (Param K ι))} {g : MvPolynomial σ K} {i : σ}
theorem incident_independent (hj : J ≠ ⊤) (hf : π f ∈ J) :
    independent e (Ideal.span {f}) := by
  unfold independent
  apply bot_unique
  intro a ha
  have hinc : Ideal.span {f} ≤ J.comap π :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (show f ∈ J.comap π from hf))
  have hx : aeval (R:=K) (seedPoly e K) a ∈ J.comap π :=
    hinc (show aeval (R:=K) (seedPoly e K) a ∈ Ideal.span {f} from ha)
  rw [Ideal.mem_comap] at hx
  have he : π (aeval (R:=K) (seedPoly e K) a) =
      C (σ:=τ) (coeffMap K ι a) := by
    change MvPolynomial.map (coeffMap K ι).toRingHom (splitEquiv e K
      (aeval (R:=K) (seedPoly e K) a)) = _
    rw [split_coeff,map_C] <;> rfl
  rw [he] at hx
  apply Ideal.mem_bot.mpr
  by_contra hh
  have hn := (map_ne_zero_iff (coeffMap K ι) (IsFractionRing.injective _ _)).mpr hh
  exact hj (Ideal.eq_top_of_isUnit_mem _ hx ((isUnit_iff_ne_zero.mpr hn).map C))
theorem incident_prime (hp : Prime f) (hj : J ≠ ⊤) (hf : π f ∈ J) :
    (Ideal.span {π f}).IsPrime ∧ (Ideal.span {π f}).comap π = Ideal.span {f} := by
  have h := generic_prime e (Ideal.isPrime_span_singleton_of_prime hp)
    (incident_independent e hj hf)
  rw [Ideal.map_span, Set.image_singleton] at h
  exact h
theorem incident_dvd (hp : Prime f) (hj : J ≠ ⊤) (hf : π f ∈ J) (h : π f ∣ π g) :
    f ∣ g := by
  rw [← Ideal.mem_span_singleton,← (incident_prime e hp hj hf).2,Ideal.mem_comap,
    Ideal.mem_span_singleton]
  exact h
theorem incident_nz (hp : Prime f) (hj : J ≠ ⊤) (hf : π f ∈ J) (hi : pderiv i f ≠ 0) :
    NZ (Ideal.span {π f}) (π (pderiv i f)) := by
  intro a ha
  refine ((incident_prime e hp hj hf).1.mem_or_mem ha).resolve_left ?_
  intro he
  have h := incident_dvd e hp hj hf (Ideal.mem_span_singleton.mp he)
  exact (partial_smaller hi).not_ge (totalDegree_le_of_dvd_of_isDomain h hi)
theorem change_enlarged (F : Type) [Field F] [Algebra K F] {π' : A →ₐ[K] MvPolynomial τ F}
    (hf : f ∈ V) : π' f ∈ enlarge (liftSystem F π' V) := by
  have h := enlarged (change_mem F π' hf) (e:=0) (by simp)
  simpa using h
theorem incident_factor (hv : V ≠ ⊥) (hp : Prime f) (hj : J ≠ ⊤) (hf : π f ∈ J)
    (hi : ∀ g ∈ enlarge (liftSystem (Param K ι) π V), π f ∣ g) :
    ∃ g ∈ V, g ≠ 0 ∧ f ∣ g := by
  obtain ⟨g,hg,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hv
  exact ⟨g,hg,hn,incident_dvd e hp hj hf (hi _ (change_enlarged _ hg))⟩
end Atlas71.Multi
end
end

/- AtlasRoute71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
def panel (N : Net K σ) (π : A →ₐ[K] B) (t : ℕ) := enlarge (liftSystem F π (N.V t))
def height (N : Net K σ) (π : A →ₐ[K] B) (Λ : ℚ) (P : Ideal B) : ℚ :=
  (N.top (P.comap π):ℚ) / Λ
structure Route (N : Net K σ) (π : A →ₐ[K] B) (U : Finset ι) (T : ι → JetTest τ F)
    (D : Submodule F B) (Λ W : ℚ) (n : ℕ) (z : ι → ℚ) (low : ι → ℕ → ℚ) : Prop where
  unit : 0 < Λ
  vol : 0 < W
  good : Good D
  cap : ∀ j ≤ N.T, panel N π j ≤ D
  nested : ∀ i ∈ U, ∀ k ∈ U, (T i).center ≤ (T k).center → i = k
  initial : ∀ i ∈ U, (T i).mass n ⊥ = 1
  ceiling : ∀ i ∈ U, height N π Λ (T i).center ≤ z i
  depth : ∀ i ∈ U, ∀ P : Ideal B, P.IsPrime → P < (T i).center → dim P ≤ n →
    low i (dim P) ≤ height N π Λ P
  order : ∀ i ∈ U, ∀ t ≤ N.T, ∀ x ∈ panel N π t, (T i).order x (t-N.top ((T i).center.comap π))
  vanish : ∀ i ∈ U, ∀ t ≤ N.T, z i < (t:ℚ)/Λ → ∀ x ∈ panel N π t, x ∈ (T i).center
structure Rates (U : Finset ι) (T : ι → JetTest τ F) (D : Submodule F B)
    (Λ W : ℚ) (n : ℕ) (z : ι → ℚ) (low : ι → ℕ → ℚ) (v : ℕ → ι → ℚ) : Prop where
  nonneg : ∀ j ≤ n, ∀ i ∈ U, 0 ≤ v j i
  base : ∀ i ∈ U, let k := dim (T i).center
    scaledCash n Λ W v k i * (T i).mass k (T i).center ≤ deg (T i).center D
  rise : ∀ i ∈ U, ∀ j < n, dim (T i).center ≤ j → v (j+1) i ≤ v j i * (low i (j+1) - z i)
structure Shift (U : Finset ι) (T : ι → JetTest τ F) (n : ℕ) (z : ι → ℚ)
    (low : ι → ℕ → ℚ) (v : ℕ → ι → ℚ) (a : ℚ) (c b : ℕ → ℚ) : Prop where
  one : c n = 1
  scale : ∀ j ≤ n, 0 ≤ c j
  price : ∀ j < n, 0 ≤ b j
  active : ∀ i ∈ U, z i < a
  shift : ∀ i ∈ U, ∀ j < n, dim (T i).center ≤ j →
    c (j+1) * v (j+1) i ≤ c j * v j i * (a - z i)
  post : ∀ i ∈ U, ∀ j < n, dim (T i).center ≤ j → (dim (T i).center = j ∨ low i j < a) → c j ≤ b j
theorem division_gap {a b : ℚ} {k m : ℕ} (hΛ : 0 < Λ)
    (hk : a ≤ (k:ℚ)/Λ) (hm : (m:ℚ)/Λ ≤ b) : a-b ≤ ((k-m:ℕ):ℚ)/Λ := by
  refine (sub_le_sub hk hm).trans ?_
  rw [← sub_div]
  apply div_le_div_of_nonneg_right _ hΛ.le
  rcases le_total m k with h|h
  · rw [Nat.cast_sub h]
  rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
  exact sub_nonpos.mpr (Nat.cast_le.mpr h)
theorem Route.cascade (h : Route N π U T D Λ W n z low)
    (q : Rates U T D Λ W n z low v) :
    Cascade D U T (scaledCash n Λ W v) n := by
  refine ⟨h.good,?_,h.nested,q.base,?_⟩
  · intro j hj i hi
    exact div_nonneg (mul_nonneg (q.nonneg _ hj i hi) h.vol.le) (pow_pos h.unit _).le
  intro j hj P hp hd _
  let s := N.top (P.comap π)
  have hs := N.top_le (P.comap π)
  obtain ⟨f,hf,h₀⟩ := N.witness hp le_rfl
  have he : π f ∈ panel N π s := change_enlarged F hf
  refine ⟨π f,h.cap s hs he,h₀,?_⟩
  intro i hi hP
  have hu := h.depth i hi P hp hP (by omega)
  rw [hd] at hu
  have hv := q.rise i hi j hj (by have := dim_strict hp hP (T i).prime.ne_top;omega)
  refine ⟨_,h.order i hi _ hs _ he,?_⟩
  have hx := hv.trans (mul_le_mul_of_nonneg_left
    (division_gap h.unit hu (h.ceiling i hi)) (q.nonneg _ hj.le i hi))
  have ho := scaled_transfer (a:=1) (z:=1) (v:=v) (i:=i) (t:=s-N.top ((T i).center.comap π))
    h.unit h.vol.le hj (by simpa only [one_mul] using hx)
  simpa only [one_mul] using ho
end Atlas71.Multi
end
end

/- AtlasCircuit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
theorem panel_before (hp : P.IsPrime) (he : hull (panel N π t) ≤ P) :
    N.top (P.comap π) < t := by
  by_contra! hn
  obtain ⟨f,hf,hg⟩ := N.witness hp hn
  exact hg (he (Ideal.subset_span (show π f ∈ panel N π t from change_enlarged F hf)))
theorem Route.flow (h : Route N π U T D Λ W n z low) (ht : t ≤ N.T)
    (q : Rates U T D Λ W n z low v) (s : Shift U T n z low v (t/Λ) c b) :
    Flow D (panel N π t) U T (scaledCash n Λ W v) c b n := by
  refine ⟨h.cascade q,h.cap _ ht,s.scale,s.price,fun i hi => h.vanish i hi _ ht (s.active i hi),?_,?_⟩
  · intro j hj i hi hd
    have hu := s.shift i hi j hj hd
    have hx := hu.trans (mul_le_mul_of_nonneg_left
      (division_gap h.unit le_rfl (h.ceiling i hi))
      (mul_nonneg (s.scale j hj.le) (q.nonneg _ hj.le _ hi)))
    exact ⟨_,h.order i hi t ht,scaled_transfer h.unit h.vol.le hj hx⟩
  intro j hj P hp hd he hh
  obtain ⟨i,hi,hP⟩ := hh
  refine s.post i hi j hj ((dim_anti hP).trans hd.le) ?_
  rcases hP.eq_or_lt with rfl|hP
  · exact .inl hd
  right
  rw [← hd]
  apply lt_of_le_of_lt (h.depth i hi P hp hP (by omega))
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (panel_before hp he)) h.unit
theorem Route.bound [Infinite F] (h : Route N π U T D Λ (d 0) n z low)
    (ht : t ≤ N.T) (p : Stage D (panel N π t) ⊥ n d)
    (q : Rates U T D Λ (d 0) n z low v) (s : Shift U T n z low v (t/Λ) c b) :
    (∑ i ∈ U, v n i) ≤ stream b n (ratio d) :=
  (h.flow ht q s).stream_cost p s.one h.initial
theorem Route.cut [Infinite F] (h : Route N π U T D Λ W n z low)
    (hp : P.IsPrime) (hd : dim P = j) (hj : j ≤ n)
    (q : Rates U T D Λ W n z low v) :
    (∑ i ∈ U, scaledCash n Λ W v j i * (T i).mass j P) ≤ deg P D :=
  (h.cascade q).bound hj hp hd
variable {m₀ : ι → ℕ} {J' : ι → Ideal (MvPolynomial τ F)}
theorem make_route (P : ∀ i, Probe N π (J' i) n (m₀ i))
    (hu : 0 < Λ) (hv : 0 < W) (hD : Good D)
    (hcap : ∀ j ≤ N.T, panel N π j ≤ D)
    (hn : ∀ i ∈ U, ∀ k ∈ U, J' i ≤ J' k → i = k)
    (hc : ∀ i ∈ U, height N π Λ (J' i) ≤ z i)
    (hd : ∀ i ∈ U, ∀ Q : Ideal B, Q.IsPrime → Q < J' i → dim Q ≤ n →
      low i (dim Q) ≤ height N π Λ Q) :
    Route N π U (fun i => (P i).T) D Λ W n z low := by
  refine ⟨hu,hv,hD,hcap,?_,fun i _ => (P i).initial,?_,?_,?_,?_⟩
  · intro i hi k hk;rw [(P i).center,(P k).center];exact hn _ hi _ hk
  · intro i hi;rw [(P i).center];exact hc _ hi
  · intro i hi Q hq;rw [(P i).center];exact hd _ hi Q hq
  · intro i hi j hj x hx;rw [(P i).center];exact (P i).level j hj x hx
  intro i hi j hj hz x hx
  rw [(P i).center]
  have hv' := (hc i hi).trans_lt hz
  have hs := (Nat.cast_lt (α:=ℚ)).mp ((div_lt_div_iff_of_pos_right hu).mp hv')
  exact (P i).vanish _ _ ((P i).level j hj x hx) (Nat.sub_pos_of_lt hs)
end Atlas71.Multi
end
end

/- AtlasBalances71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
def rise (a x : ℚ) (y : ℕ → ℚ) (q : ℚ) (l : ℕ) : ℕ → ℚ
| 0 => q
| j+1 => if l ≤ j then rise a x y q l j * (min a (y (j+1)) - x) else q
def gains (a : ℚ) (z : ι → ℚ) (low : ι → ℕ → ℚ) (q : ι → ℚ) (k : ι → ℕ) (j : ℕ) (i : ι) :=
  rise a (z i) (low i) (q i) (k i) j
structure BaseRates (U : Finset ι) (T : ι → JetTest τ F) (D : Submodule F B)
    (Λ W : ℚ) (n : ℕ) (z : ι → ℚ) (low : ι → ℕ → ℚ) (q : ι → ℚ) (k : ι → ℕ) : Prop where
  nonneg : ∀ i ∈ U, 0 ≤ q i
  size : ∀ i ∈ U, dim (T i).center = k i
  base : ∀ i ∈ U, q i * W / Λ^(n-k i) * (T i).mass (k i) (T i).center ≤ deg (T i).center D
  deep : ∀ i ∈ U, ∀ j < n, k i ≤ j → z i ≤ low i (j+1)
structure Balance (n : ℕ) (a x : ℚ) (y : ℕ → ℚ) (l : ℕ) (c b : ℕ → ℚ) : Prop where
  active : x < a
  shift : ∀ j < n, l ≤ j → c (j+1) * (min a (y (j+1)) - x) ≤ c j * (a-x)
  post : ∀ j < n, l ≤ j → (l = j ∨ y j < a) → c j ≤ b j
structure Factors (n : ℕ) (c b : ℕ → ℚ) : Prop where
  one : c n = 1
  scale : ∀ j ≤ n, 0 ≤ c j
  price : ∀ j < n, 0 ≤ b j
theorem rise_init (a x : ℚ) (y : ℕ → ℚ) (w : ℚ) (l : ℕ) : rise a x y w l l = w := by
  cases l with
  | zero => rfl
  | succ l => rw [rise,ite_eq_right (by omega)]
theorem BaseRates.gain_nonneg (s : BaseRates U T D Λ W n z low q k)
    {i : ι} (hi : i ∈ U) (ha : z i ≤ a) (hj : j ≤ n) : 0 ≤ gains a z low q k j i := by
  unfold gains
  induction j with
  | zero => exact s.nonneg i hi
  | succ j ih =>
    rw [rise]
    split
    next hk => exact mul_nonneg (ih (by omega)) (sub_nonneg.mpr (le_min ha (s.deep i hi j hj hk)))
    exact s.nonneg i hi
theorem BaseRates.rates (s : BaseRates U T D Λ W n z low q k)
    (ha : ∀ i ∈ U, z i ≤ a) : Rates U T D Λ W n z low (gains a z low q k) := by
  refine ⟨fun j hj i hi => s.gain_nonneg hi (ha i hi) hj,?_,?_⟩
  · intro i hi;dsimp only
    rw [s.size _ hi,scaledCash,gains,rise_init]
    exact s.base _ hi
  intro i hi j hj hk
  rw [s.size _ hi] at hk
  rw [gains,rise,ite_eq_left hk]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (min_le_right _ _) le_rfl) (s.gain_nonneg hi (ha i hi) hj.le)
theorem BaseRates.shift (s : BaseRates U T D Λ W n z low q k)
    (h : Factors n c b) (ha : ∀ i ∈ U, Balance n a (z i) (low i) (k i) c b) :
    Shift U T n z low (gains a z low q k) a c b := by
  refine ⟨h.one,h.scale,h.price,fun i hi => (ha i hi).active,?_,?_⟩
  · intro i hi j hj hk
    rw [s.size _ hi] at hk
    rw [gains,rise,ite_eq_left hk]
    have hu := mul_le_mul_of_nonneg_right ((ha i hi).shift j hj hk)
      (s.gain_nonneg hi (ha i hi).active.le hj.le)
    unfold gains at hu ⊢
    linarith only [hu]
  intro i hi j hj hk hu
  rw [s.size _ hi] at hk hu
  exact (ha i hi).post j hj hk hu
theorem Route.sum_bound [Infinite F] (h : Route N π U T D Λ (d 0) n z low)
    (ht : t ≤ N.T) (p : Stage D (panel N π t) ⊥ n d) (he : (t:ℚ)/Λ = a)
    (s : BaseRates U T D Λ (d 0) n z low q k)
    (hc : Factors n c b) (ha : ∀ i ∈ U, Balance n a (z i) (low i) (k i) c b) :
    (∑ i ∈ U, rise a (z i) (low i) (q i) (k i) n) ≤ stream b n (ratio d) := by
  have hh := s.shift hc ha
  rw [← he] at hh
  subst a
  exact h.bound ht p (s.rates (fun i hi => (ha i hi).active.le)) hh
end Atlas71.Multi
end
end

/- AtlasQuad71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {a b s r z x u y q l m : ℚ} {j : ℕ} {d : ℕ → ℕ}
def run4 (a b c : ℚ) : ℕ → ℚ
| 0 => c
| 1 => b
| 2 => a
| _ => 1
def fee4 (a b c u s : ℚ) : ℕ → ℚ
| 3 => if u ≤ s then 0 else 1
| j => run4 a b c j
theorem run4_pos {c : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (u s : ℚ) :
    Factors 4 (run4 a b c) (fee4 a b c u s) := by
  refine ⟨rfl,?_,?_⟩
  · intro j hj
    interval_cases j <;> simp [run4,ha,hb,hc]
  intro j hj
  interval_cases j <;> simp [fee4,run4,ha,hb,hc]
  split <;> norm_num
theorem run4_post {c : ℚ} {L : ℕ → ℚ} {k : ℕ}
    (hk : k ≤ 2) (hl : z+s ≤ L 3)
    (hj : j < 4) (h : k = j ∨ L j < z+u) :
    run4 a b c j ≤ fee4 a b c u s j := by
  interval_cases j <;> try exact le_rfl
  rcases h with h|h
  · omega
  rw [fee4,ite_eq_right (by linarith)]
  exact le_rfl
def clip (u s : ℚ) := min u s / u
theorem clip_eq (hu : 0 < u) (hs : u ≤ s) : clip u s = 1 := by
  rw [clip,min_eq_left hs,div_self hu.ne']
theorem clip_pos (hu : 0 < u) (hs : 0 < s) : 0 < clip u s :=
  div_pos (lt_min hu hs) hu
theorem clip_shift (hu : 0 < u) (hb : 0 ≤ b) :
    clip u s ≤ clip (u+b) (s+b) := by
  rw [clip,clip,min_add_add_right,div_le_div_iff₀ hu (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (min_le_left u s) hb]
theorem clip_scale (hu : 0 < u) (hs : 0 ≤ x) :
    min u s - x ≤ clip u s * (u-x) := by
  rw [clip,div_mul_eq_mul_div]
  apply (le_div_iff₀ hu).mpr
  linarith only [mul_le_mul_of_nonneg_right (min_le_left u s) hs]
theorem clip_mul (hu : 0 < u) (s : ℚ) : clip u s * u = min u s := by
  rw [clip,div_mul_cancel₀ _ hu.ne']
def parentFloor (a z s : ℚ) : ℕ → ℚ
| 3 => z+s
| _ => a
theorem parent_shift (hu : 0 < u) (hx : z ≤ x) (ha : x < z+u) (s : ℚ) :
    Balance 4 (z+u) x (parentFloor (z+u) z s) 2
      (run4 (clip u s) 0 0) (fee4 (clip u s) 0 0 u s) := by
  refine ⟨ha,?_,fun _ hj _ hh => run4_post (by decide : 2 ≤ 2) le_rfl hj hh⟩
  intro j hj hk
  interval_cases j
  · simp only [run4,parentFloor,one_mul]
    rw [min_add_add_left]
    linarith only [clip_scale (x:=x-z) (s:=s) hu (by linarith)]
  simp [run4,parentFloor]
theorem parent_rise (a x z s q : ℚ) :
    rise a x (parentFloor a z s) q 2 4 = q * ((a-x) * (min a (z+s)-x)) := by
  simp [rise,parentFloor];ring
end Atlas71.Multi
end
end

/- AtlasTerminal71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {a b s r z x u y q m : ℚ} {j l : ℕ} {d : ℕ → ℕ}
def childFloor (a z s r : ℚ) : ℕ → ℚ
| 3 => z+s
| 2 => z+r
| 1 => z
| _ => a
def band (u s b : ℚ) := clip (u+b) (s+b)
def childBand (u s b : ℚ) :=
  band u (if u ≤ s then s else Iris71.childCap s) b
def endRun (u s b : ℚ) := run4 (band u s b) (band u s b * childBand u s b) (band u s b * childBand u s b * (b/(u+b)))
def endFee (u s b : ℚ) := fee4 (band u s b) (band u s b * childBand u s b) (band u s b * childBand u s b * (b/(u+b))) u s
theorem band_pos (hu : 0 < u) (hs : 0 < s) (hb : 0 ≤ b) : 0 < band u s b :=
  clip_pos (by positivity) (by positivity)
theorem childBand_pos (hu : 0 < u) (hs : 0 < s) (hb : 0 ≤ b) : 0 < childBand u s b :=
  band_pos hu (by split; exact hs; exact Iris71.childCap_pos hs) hb
theorem end_factors (hu : 0 < u) (hs : 0 < s) (hb : 0 ≤ b) :
    Factors 4 (endRun u s b) (endFee u s b) := by
  have := band_pos hu hs hb
  have hd := childBand_pos hu hs hb
  exact run4_pos this.le (mul_pos this hd).le (by positivity) _ _
theorem band_bound (hu : 0 < u) (hs : r ≤ s) (hx : z-b ≤ x) (hz : x ≤ z) :
    min (z+u) (z+r) - x ≤ band u s b * (z+u-x) := by
  have hb : 0 ≤ b := by linarith only [hx,hz]
  have h := clip_scale (s:=s+b) (x:=x-(z-b)) (add_pos_of_pos_of_nonneg hu hb) (by linarith only [hx])
  rw [min_add_add_right] at h
  rw [band,min_add_add_left]
  linarith only [h,min_le_min_left u hs]
theorem end_bound (hu : 0 < u) (hx : z-b ≤ x) (hz : x ≤ z) :
    z-x ≤ b/(u+b) * (z+u-x) := by
  have hb : 0 ≤ b := by linarith only [hx,hz]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left hx hu.le]
theorem child_shift (hu : 0 < u) (hs : 0 < s)
    (hx : z-b ≤ x) (hz : x ≤ z) (hl : l ≤ 1) (hr : r ≤ Iris71.childCap s) :
    Balance 4 (z+u) x (childFloor (z+u) z s r) l (endRun u s b) (endFee u s b) := by
  have hb : 0 ≤ b := by linarith
  have ha := band_pos hu hs hb
  have hd := childBand_pos hu hs hb
  have hrc : r ≤ (if u ≤ s then s else Iris71.childCap s) := by
    split
    · exact hr.trans (Iris71.childCap_le s)
    exact hr
  refine ⟨by linarith,?_,fun _ hj _ hh => run4_post (by omega : l ≤ 2) le_rfl hj hh⟩
  intro j hj _
  interval_cases j
  · simp only [endRun,run4,childFloor,min_eq_right (show z ≤ z+u by linarith)]
    rw [mul_assoc (band u s b * childBand u s b) (b/(u+b))]
    exact mul_le_mul_of_nonneg_left (end_bound hu hx hz) (mul_pos ha hd).le
  · simp only [endRun,run4,childFloor,mul_assoc]
    exact mul_le_mul_of_nonneg_left (band_bound hu hrc hx hz) ha.le
  · simp only [endRun,run4,childFloor,one_mul]
    exact band_bound hu le_rfl hx hz
  simp [endRun,run4,childFloor]
theorem surface_rise (z u s r q : ℚ) :
    rise (z+u) z (childFloor (z+u) z s r) q 1 4 = q*u*min u s*min u r := by
  simp [rise,childFloor,min_add_add_left]
  ring
theorem curve_rise (hu : 0 < u) (z s b r q : ℚ) :
    rise (z+u) (z-b) (childFloor (z+u) z s r) q 0 4 =
      q*(u+b)*min (u+b) (s+b)*b*min (u+b) (r+b) := by
  have hl : z ≤ z+u := by linarith only [hu]
  simp only [rise,childFloor,Nat.zero_le,↓reduceIte,min_self,min_add_add_left,min_add_add_right,
    min_eq_right hl]
  ring
end Atlas71.Multi
end
end

/- AtlasStreamFour71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {a b s r z x u y q m : ℚ} {j l : ℕ} {d : ℕ → ℕ}
variable {σ κ K : Type} [Fintype σ] [Fintype κ] [Field K]
variable {E : (Fin 3 ⊕ κ) ≃ σ} {A : κ → ℕ} {V : Submodule K (MvPolynomial σ K)}
variable {R : ℚ}
theorem stream_four (a b c u s : ℚ) (f : ℕ → ℚ) :
    stream (fee4 a b c u s) 4 f =
    (if u ≤ s then 0 else 1) * (f 0 - f 1) + a * (f 1-f 2) +
      b * (f 2-f 3) + c * (f 3-f 4) := by
  simp [stream,fee4,run4,add_assoc]
theorem LayerData.stream_terminal (p : LayerData E A V 4 R d) (hu : 0 < u) (hb : 0 ≤ b) (s : ℚ) :
    stream (endFee u s b) 4 (ratio d) =
    if u ≤ s then p.four.pre (b/(u+b)) else p.four.post ((s+b)/(u+b)) ((Iris71.childCap s+b)/(u+b)) (b/(u+b)) := by
  rw [endFee,stream_four,p.unit]
  simp only [Iris71.Residual4.pre,Iris71.Residual4.post,LayerData.four,LayerData.three]
  split
  next hs =>
    rw [childBand, if_pos hs, band,clip_eq (show 0 < u+b by positivity) (by linarith only [hs])]
    ring
  next hs =>
    have hcs := Iris71.childCap_le s
    simp only [childBand, if_neg hs, band,clip,
      min_eq_right (by linarith only [hs] : s+b ≤ u+b),
      min_eq_right (by linarith only [hs,hcs] : Iris71.childCap s+b ≤ u+b)]
    ring
theorem LayerData.stream_parents (p : LayerData E A V 4 R d) (hu : 0 < u) (s : ℚ) :
    stream (fee4 (clip u s) 0 0 u s) 4 (ratio d) =
    if u ≤ s then p.four.r₁ - p.four.r₂ else (1-p.four.r₁)+(s/u)*(p.four.r₁-p.four.r₂) := by
  rw [stream_four,p.unit]
  simp only [LayerData.four,LayerData.three]
  split
  next hs => rw [clip_eq hu hs];ring
  next hs => rw [clip,min_eq_right (le_of_not_ge hs)];ring
end Atlas71.Multi
end
end

/- AtlasSite71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Koala73.Geometry
open scoped Classical
variable {σ K τ F ι : Type} [Field K] [Field F] [Algebra K F] [Fintype σ] [Fintype τ]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial τ F
variable {J P : Ideal (MvPolynomial τ F)}
variable {D E : Submodule F (MvPolynomial τ F)}
variable {n m r j t : ℕ}
variable {U : Finset ι} {T : ι → JetTest τ F}
variable {v : ℕ → ι → ℚ} {c b : ℕ → ℚ} {d : ℕ → ℕ}
variable {Λ W : ℚ} {N : Net K σ} {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {z : ι → ℚ} {low : ι → ℕ → ℚ}
variable {q : ι → ℚ} {k : ι → ℕ} {a x : ℚ} {y : ℕ → ℚ} {l : ℕ}
variable {L : ι → Ideal (MvPolynomial τ F)}
structure Site (N : Net K σ) (π : A →ₐ[K] B) (D : Submodule F B)
    (Λ W : ℚ) (n : ℕ) (P : Ideal B) (x q : ℚ) (k : ℕ) (y : ℕ → ℚ) : Prop where
  size : dim P = k
  nonneg : 0 ≤ q
  probe : ∃ m : ℕ, Nonempty (Probe N π P n m) ∧ q * W / Λ^(n-k) * m ≤ deg P D
  ceiling : height N π Λ P ≤ x
  depth : ∀ Q : Ideal B, Q.IsPrime → Q < P → dim Q < n → y (dim Q) ≤ height N π Λ Q
structure Clocked (N : Net K σ) (π : A →ₐ[K] B) (D : Submodule F B) (Λ : ℚ) : Prop where
  unit : 0 < Λ
  cap : ∀ j ≤ N.T, panel N π j ≤ D
variable [Infinite F]
theorem Site.prime (h : Site N π D Λ W n P x a l y) : P.IsPrime := by
  obtain ⟨_,⟨p⟩,_⟩ := h.probe
  exact p.prime
theorem Stage.high (p : Stage D (panel N π t) ⊥ n d) (ht : t ≤ N.T) :
    t ≤ N.top ((⊥ : Ideal B).comap π) := by
  by_contra! hh
  obtain ⟨x,hx,hn⟩ := p.free
  have he : x ∈ (⊥ : Ideal B) := N.avoids (show (⊥ : Ideal B).IsPrime from inferInstance) hh ht (Ideal.subset_span hx)
  have hv := hn.dim_lt (le_refl (⊥ : Ideal B)) he (show (⊥ : Ideal B).IsPrime from inferInstance).ne_top
  exact lt_irrefl _ hv
theorem Site.ready (h : Site N π D Λ W n P x a l y) (hu : 0 < Λ)
    (p : Stage D (panel N π t) ⊥ n d) (ht : t ≤ N.T) (hy : y n ≤ (t:ℚ)/Λ)
    (Q : Ideal B) (hp : Q.IsPrime) (hq : Q < P) (hd : dim Q ≤ n) :
    y (dim Q) ≤ height N π Λ Q := by
  rcases hd.lt_or_eq with hd|hd
  · exact h.depth Q hp hq hd
  have he := prime_eq_of_dim (show (⊥ : Ideal B).IsPrime from inferInstance) hp.ne_top bot_le (p.dim_le.trans hd.ge)
  rw [hd,← he]
  exact hy.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (p.high ht)) hu.le)
theorem Clocked.sum (H : Clocked N π D Λ) (ht : t ≤ N.T)
    (p : Stage D (panel N π t) ⊥ n d) (he : (t:ℚ)/Λ = a)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, Site N π D Λ (d 0) n (L i) (z i) (q i) (k i) (low i))
    (hd : ∀ i ∈ U, ∀ j < n, k i ≤ j → z i ≤ low i (j+1))
    (hy : ∀ i ∈ U, low i n ≤ a)
    (hc : Factors n c b) (ha : ∀ i ∈ U, Balance n a (z i) (low i) (k i) c b) :
    (∑ i ∈ U, rise a (z i) (low i) (q i) (k i) n) ≤ stream b n (ratio d) := by
  choose m hp hm using fun i : U => (hh i i.property).probe
  let P := fun i : U => (hp i).some
  have hW : (0:ℚ) < d 0 := Nat.cast_pos.mpr (p.positive _ (Nat.zero_le _))
  have hr := make_route (U:=U.attach) (z:=fun i => z i) (low:=fun i => low i)
    P H.unit hW p.good H.cap
    (fun i _ j _ h => Subtype.ext (hn i i.property j j.property h))
    (fun i _ => (hh i i.property).ceiling)
    (fun i _ => (hh i i.property).ready H.unit p ht (he.symm ▸ hy i i.property))
  have hs : BaseRates U.attach (fun i => (P i).T) D Λ (d 0) n
      (fun i => z i) (fun i => low i) (fun i => q i) (fun i => k i) := by
    refine ⟨fun i _ => (hh i i.property).nonneg,?_,?_,fun i _ => hd i i.property⟩
    · intro i _;rw [(P i).center];exact (hh i i.property).size
    intro i _
    rw [(P i).center]
    have hu := (P i).bound
    rw [(hh i i.property).size] at hu
    refine le_trans (mul_le_mul_of_nonneg_left hu ?_) (hm i)
    exact div_nonneg (mul_nonneg (hh i i.property).nonneg hW.le) (pow_pos H.unit _).le
  rw [← Finset.sum_attach]
  exact hr.sum_bound ht p he hs hc (fun i _ => ha i i.property)
end Atlas71.Multi
end
end
