import ProximityPrize.SubmissionLower.CropPoleMass
import ProximityPrize.SubmissionLower.LiftOrder
import ProximityPrize.SubmissionLower.LegacyPart183
import ProximityPrize.SubmissionLower.Sky024
set_option Elab.async false
set_option linter.all false

section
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
end

section
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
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
end

section
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Atlas71.Multi
open MvPolynomial
variable {σ K τ F : Type} [Field K] [Field F] [Algebra K F]
variable {V W : Submodule K (MvPolynomial σ K)} {g : MvPolynomial σ K}
variable {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F} {x : MvPolynomial τ F}

/-- Multiplication by π g carries the enlarged restricted system back into
the enlarged original system. Consequently one can also remove x. -/
theorem section_discount_le (hsub : V ≤ discount W g) :
    discount (enlarge (liftSystem F π V)) x ≤
      discount (enlarge (liftSystem F π W)) (π g*x) := by
  have hl : liftSystem F π V ≤ discount (liftSystem F π W) (π g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    change π g * π u ∈ liftSystem F π W
    rw [←_root_.map_mul]
    exact change_mem F π (show g*u ∈ W from hsub hu)
  have hwide : enlarge (liftSystem F π V) ≤ discount (enlarge (liftSystem F π W)) (π g) := by
    apply enlarge_le
    intro u hu e he
    change π g * (u * monomial e 1) ∈ enlarge (liftSystem F π W)
    rw [←mul_assoc]
    exact enlarged (show π g * u ∈ liftSystem F π W from hl hu) he
  intro z hz
  change π g*x*z ∈ enlarge (liftSystem F π W)
  rw [mul_assoc]
  exact hwide (show x*z ∈ enlarge (liftSystem F π V) from hz)

end Atlas71.Multi
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 1500000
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
variable {V : Submodule K (MvPolynomial σ K)}
theorem Probe.section_squared (P : Probe N π J (n+2) b) (hd : dim J = n)
    (hS : Removed (discount (enlarge (liftSystem F π V)) x) n S)
    (ht : t ≤ N.T) (hf : f ≠ 0) (he : π f = x*y)
    (hg : g ≠ 0) (hsub : V ≤ discount (N.V t) g)
    (hout : g ∉ J.comap π) :
    ((t - N.top (J.comap π) - van N (J.comap π) f : ℕ) : ℚ)^2 ≤
      (S.map (P.T.mass n)).sum := by
  let l := t - N.top (J.comap π) - van N (J.comap π) f
  have hv : van N (J.comap π) g = 0 :=
    Nat.eq_zero_of_not_pos (mt (van_pos N (P.prime.comap π) hg).mp hout)
  have hprod : π (g*f) = (π g*x)*y := by rw [_root_.map_mul,he,mul_assoc]
  have ho' := P.removed t ht (π g*x) y (g*f) hprod (mul_ne_zero hg hf)
  rw [van_mul N _ hg hf,hv,zero_add] at ho'
  have ho : ∀ z ∈ discount (enlarge (liftSystem F π V)) x, P.T.order z l :=
    fun z hz => ho' z (section_discount_le (π:=π) (x:=x) hsub hz)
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
theorem section_paid_squares
    (hD : Good D) (hd : ∀ i ∈ U, dim (J' i) = n)
    (hj : Set.InjOn J' U)
    (P : ∀ i, Probe N π (J' i) (n+2) (m i))
    (hw : ∀ i ∈ U, 0 ≤ v i) (hm : ∀ i ∈ U, v i * m i ≤ deg (J' i) D)
    (hS : Removed (discount (enlarge (liftSystem F π V)) x) n S)
    (ht : t ≤ N.T) (hf : f ≠ 0) (he : π f = x*y)
    (hg : g ≠ 0) (hsub : V ≤ discount (N.V t) g)
    (hout : ∀ i ∈ U, g ∉ (J' i).comap π) :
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
      ((P i).section_squared (hd i hi) hS ht hf he hg hsub (hout i hi)) (hw i hi)
end Atlas71.Multi
end
end
end
end

section
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasCoarse71 -/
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
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
theorem Clocked.parent_bound (H : Clocked N π D Λ) (ht : t ≤ N.T)
    (p : Stage D (panel N π t) ⊥ 4 d) (he : (t:ℚ)/Λ = «Z»+u)
    (hu : 0 < u) (hs : 0 < s)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, Site N π D Λ (d 0) 4 (L i) (z i) (q i) 2 (parentFloor («Z»+u) «Z» s))
    (hz : ∀ i ∈ U, «Z» ≤ z i) :
    Iris71.parentDebit U q z («Z»+u) («Z»+s) ≤ stream (fee4 (clip u s) 0 0 u s) 4 (ratio d) := by
  let U' := U.filter (fun i => z i < min («Z»+u) («Z»+s))
  have hl : U' ⊆ U := filter_subset _ _
  have hx (i) (hi : i ∈ U') : z i < «Z»+u ∧ z i < «Z»+s := lt_min_iff.mp (mem_filter.mp hi).2
  have h₁ := H.sum (L:=L) (U:=U') (low:=fun _ => parentFloor («Z»+u) «Z» s) (k:=fun _ => 2)
    ht p he (fun i hi j hj => hn i (hl hi) j (hl hj)) (fun i hi => hh i (hl hi))
    (by
      intro i hi j hj hk
      interval_cases j
      · exact (hx i hi).2.le
      exact (hx i hi).1.le)
    (by intros;exact le_rfl) (run4_pos (clip_pos hu hs).le le_rfl le_rfl u s)
    (fun i hi => parent_shift hu (hz i (hl hi)) (hx i hi).1 s)
  apply le_of_eq_of_le _ h₁
  unfold Iris71.parentDebit
  refine (sum_subset hl ?_).symm.trans (sum_congr rfl ?_)
  · intro i hi ho
    have he : min («Z»+u) («Z»+s) ≤ z i := le_of_not_gt (fun h => ho (mem_filter.mpr ⟨hi,h⟩))
    rw [max_eq_left (sub_nonpos.mpr he),mul_zero,mul_zero]
  intro i hi
  rw [parent_rise,max_eq_right (sub_nonneg.mpr (hx i hi).1.le),
    max_eq_right (sub_nonneg.mpr (mem_filter.mp hi).2.le)]
theorem Clocked.parent_layer (H : Clocked N π (paddedBox e F lim) Λ) (ht : t ≤ N.T)
    (p : LayerData e lim (liftSystem F π (N.V t)) 4 R d)
    (he : (t:ℚ)/Λ = a) (hu : «Z» < a) (hs : 0 < s) (hS : 0 < S)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (d 0) 4 (L i) (z i) (q i/S) 2 (parentFloor a «Z» s))
    (hz : ∀ i ∈ U, «Z» ≤ z i) :
    Iris71.parentDebit U q z a («Z»+s) ≤ S *
      (if a-«Z» ≤ s then p.four.r₁ - p.four.r₂ else
        (1-p.four.r₁)+(s/(a-«Z»))*(p.four.r₁-p.four.r₂)) := by
  have ha : (t:ℚ)/Λ = «Z»+(a-«Z») := by rw [he];ring
  have hh' := H.parent_bound (q:=fun i => q i/S) ht p.stage ha (sub_pos.mpr hu) hs hn
    (by simpa only [add_sub_cancel] using hh) hz
  rw [add_sub_cancel,p.stream_parents (sub_pos.mpr hu)] at hh'
  rw [mul_comm S,← div_le_iff₀ hS]
  unfold Iris71.parentDebit at hh' ⊢
  rw [div_eq_mul_inv,sum_mul]
  refine le_of_eq_of_le (Finset.sum_congr rfl ?_) hh'
  intro i _
  ring
end Atlas71.Multi
end
end

/- AtlasPressure71 -/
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
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
def baseTime («Z» B₀ : ℚ) (k : ℕ) := if k = 0 then «Z»-B₀ else «Z»
def share (B₀ : ℚ) (k : ℕ) (r q : ℚ) := if k = 0 then (r+B₀)*B₀*q else r*q
theorem share_nn (hb : 0 ≤ B₀) (hl : 0 ≤ u) (hq : 0 ≤ x) (n : ℕ) :
    0 ≤ share B₀ n u x := by unfold share;split <;> positivity
theorem share_cost (k : ℕ) (hk : k ≤ 1) («Z» : ℚ) (hu : 0 < u) (hs : 0 < s) (hb : 0 ≤ B₀)
    (hl : 0 ≤ x) (hr : x ≤ Iris71.childCap s) (hq : 0 ≤ a) :
    share B₀ k x a * u * min u s * min u (Iris71.childCap s) / Iris71.childCap s ≤
      rise («Z»+u) (baseTime «Z» B₀ k) (childFloor («Z»+u) «Z» s x) a k 4 := by
  interval_cases k
  · simp only [share,baseTime,ite_true]
    rw [curve_rise hu]
    exact Iris71.charge_curve hu.le hs hl hr hb hq
  simp only [share,baseTime,one_ne_zero,ite_false,surface_rise]
  exact Iris71.charge_surface hu.le hs hl hr hq
theorem Clocked.child_bound (H : Clocked N π D Λ) (ht : t ≤ N.T)
    (p : Stage D (panel N π t) ⊥ 4 d) (he : (t:ℚ)/Λ = «Z»+u)
    (hu : 0 < u) (hs : 0 < s) (hb : 0 ≤ B₀)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, Site N π D Λ (d 0) 4 (L i) (baseTime «Z» B₀ (k i)) (q i) (k i)
      (childFloor («Z»+u) «Z» s (ℓ i)))
    (hk : ∀ i ∈ U, k i ≤ 1) (hl : ∀ i ∈ U, 0 ≤ ℓ i) (hr : ∀ i ∈ U, ℓ i ≤ Iris71.childCap s) :
    (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) * u * min u s * min u (Iris71.childCap s) / Iris71.childCap s ≤ stream (endFee u s B₀) 4 (ratio d) := by
  have hz (i : ι) : «Z»-B₀ ≤ baseTime «Z» B₀ (k i) ∧ baseTime «Z» B₀ (k i) ≤ «Z» := by
    unfold baseTime;split <;> constructor <;> linarith
  have hh' := H.sum ht p he hn hh
    (by
      intro i hi j hj _
      apply (hz i).2.trans
      have := hl i hi
      interval_cases j <;> simp [childFloor] <;> linarith)
    (by intro i _;exact le_rfl) (end_factors hu hs hb)
    (fun i hi => child_shift hu hs (hz i).1 (hz i).2 (hk i hi) (hr i hi))
  apply le_trans _ hh'
  rw [div_eq_mul_inv,sum_mul,sum_mul,sum_mul,sum_mul]
  exact sum_le_sum fun i hi => by
    rw [← div_eq_mul_inv]
    exact share_cost _ (hk _ hi) «Z» hu hs hb (hl i hi) (hr i hi) (hh i hi).nonneg
theorem Clocked.child_layer (H : Clocked N π (paddedBox e F lim) Λ) (ht : t ≤ N.T)
    (p : LayerData e lim (liftSystem F π (N.V t)) 4 R d)
    (he : (t:ℚ)/Λ = a) (hu : «Z» < a) (hs : 0 < s) (hb : 0 ≤ B₀)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, Site N π (paddedBox e F lim) Λ (d 0) 4 (L i) (baseTime «Z» B₀ (k i))
      (q i) (k i) (childFloor a «Z» s (ℓ i)))
    (hk : ∀ i ∈ U, k i ≤ 1) (hl : ∀ i ∈ U, 0 ≤ ℓ i) (hr : ∀ i ∈ U, ℓ i ≤ Iris71.childCap s) :
    Iris71.PressureAt R (a-«Z») s B₀ (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) := by
  have ha : (t:ℚ)/Λ = «Z»+(a-«Z») := by rw [he];ring
  have hh' := H.child_bound (ℓ:=ℓ) (k:=k) (q:=q) ht p.stage ha (sub_pos.mpr hu) hs hb hn
    (by simpa only [add_sub_cancel] using hh) hk hl hr
  rw [p.stream_terminal (sub_pos.mpr hu) hb] at hh'
  exact ⟨p.four,hh'⟩
end Atlas71.Multi
end
end

/- AtlasTandem71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset
open scoped Classical
variable {f g : ℕ → ℤ} {a b : ℤ} {n : ℕ}
theorem diff_affine (f : ℕ → ℤ) (a b : ℤ) (d m : ℕ) :
    (diff^[d+1] fun i : ℕ => ((i:ℤ)*a+b)*f i) m =
      ((m:ℤ)*a+b)*(diff^[d+1] f m) + (d+1:ℤ)*a*(diff^[d] f (m+1)) := by
  induction d generalizing m with
  | zero =>
    simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,diff,Nat.cast_add,Nat.cast_one]
    ring
  | succ d ih =>
    rw [Function.iterate_succ_apply',diff,ih,ih]
    simp only [Function.iterate_succ_apply',diff,Nat.cast_succ]
    ring
theorem coeff_affine (h : Coeff f n a) (x y : ℤ) :
    Coeff (fun i : ℕ => (i*x+y)*f i) (n+1) ((n+1:ℤ)*x*a) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,?_⟩
  intro m hm
  rw [diff_affine,Function.iterate_succ_apply',diff,hk m hm,hk (m+1) (by omega)]
  ring
theorem coeff_plus (h : Coeff f n a) (h' : Coeff g n b) :
    Coeff (fun i => f i + g i) n (a+b) := by
  have he (d i : ℕ) : (diff^[d] fun i => f i + g i) i = diff^[d] f i + diff^[d] g i := by
    induction d generalizing i with
    | zero => rfl
    | succ d ih => simp only [Function.iterate_succ_apply',diff,ih];ring
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := h'
  exact ⟨u+v,fun i hi => by rw [he,hu _ (by omega),hv _ (by omega)]⟩
structure Tandem (f g : ℕ → ℤ) (n : ℕ) (a b : ℤ) : Prop where
  top : Coeff f (n+1) (((n+1).factorial:ℤ)*a)
  lower : Coeff (fun i => f i - g i) n ((n.factorial:ℤ)*b)
theorem Tandem.start (x z : ℤ) :
    Tandem (fun i => i*x+1) (fun i => i*x+1-z) 0 x z := by
  constructor
  · refine ⟨0,fun m _ => ?_⟩
    simp [diff];ring
  · refine ⟨0,fun m _ => ?_⟩
    simp
theorem Tandem.step (h : Tandem f g n a b) (x z : ℤ) :
    Tandem (fun i => (i*x+1)*f i) (fun i => (i*x+1-z)*g i)
      (n+1) (x*a) (x*b+z*a) := by
  constructor
  · convert coeff_affine h.top x 1 using 1
    rw [Nat.factorial_succ (n+1)]
    push_cast;ring
  · have he : (fun i => (i*x+1)*f i-(i*x+1-z)*g i) =
        (fun i => (i*x+(1-z))*(f i-g i)+z*f i) := by funext i;ring
    rw [he]
    convert coeff_plus (coeff_affine h.lower x (1-z)) (scale_coeff h.top z) using 1
    rw [Nat.factorial_succ n];push_cast;ring
def jetCoef (x y : ℕ) : ℤ := 14448^2 * (2*x-y) + 2*14448*73576*y
theorem Tandem.jets (x y : ℕ) :
    Tandem (fun q => (q*14448+1:ℤ)^2 * (q*73576+1))
      (fun q => (q*14448+1-y:ℤ)^2 * (q*73576+1-2*x+y)) 2 (14448^2*73576) (jetCoef x y) := by
  have h := ((Tandem.start 73576 (2*x-y)).step 14448 y).step 14448 y
  convert h using 1 <;> first | funext i;ring | unfold jetCoef;ring | ring
theorem Tandem.none (A : Fin 0 → ℕ) (x y : ℕ) (z : Fin 0 → ℕ) :
    Coeff (tariffPoly A x y z) 2 (2*jetCoef x y) := by
  unfold tariffPoly
  simpa [Nat.factorial] using (Tandem.jets x y).lower
theorem Tandem.one (A : Fin 1 → ℕ) (x y : ℕ) (z : Fin 1 → ℕ) :
    Coeff (tariffPoly A x y z) 3
      (6*(((A 0:ℤ)+1)*jetCoef x y + 2*z 0*(14448^2*73576))) := by
  have hh := ((Tandem.jets x y).step ((A 0:ℤ)+1) (2*z 0)).lower
  convert hh using 1
  · funext q
    simp only [tariffPoly,Fin.prod_univ_one]
    ring
  · norm_num [Nat.factorial]
theorem Tandem.two (A : Fin 2 → ℕ) (x y : ℕ) (z : Fin 2 → ℕ) :
    Coeff (tariffPoly A x y z) 4
      (24*(((A 1:ℤ)+1)*(((A 0:ℤ)+1)*jetCoef x y + 2*z 0*(14448^2*73576)) +
        2*z 1*(((A 0:ℤ)+1)*(14448^2*73576)))) := by
  have hh := (((Tandem.jets x y).step ((A 0:ℤ)+1) (2*z 0)).step
    ((A 1:ℤ)+1) (2*z 1)).lower
  convert hh using 1
  · funext q
    simp only [tariffPoly,Fin.prod_univ_two]
    ring
  · norm_num [Nat.factorial]
end Atlas71.Multi
end
end

/- AtlasRate71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8000
noncomputable section
namespace Atlas71.Multi
open Finset Iris71
open scoped Classical
variable {ι : Type} {U : Finset ι} {W b cost a val : ι → ℚ}
variable {G V D C y H «Y» : ℚ}
def charge (G V D C W : ℚ) : ℚ := W * D / (G * V * (C*88024)^2)
def normalized (y D : ℚ) : ℚ := y * 88024 / D
theorem charge_positive (hG : 0 < G) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    {w : ℚ} (hw : 0 ≤ w) : 0 ≤ charge G V D C w := by unfold charge;positivity
theorem cost_normal (hG : 0 < G) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hv : ∀ i ∈ U, charge G V D C (W i) * b i ≤ val i)
    (ha : ∀ i ∈ U, 0 ≤ a i)
    (ht : D * (∑ i ∈ U, a i * val i) ≤ y^2) :
    (∑ i ∈ U, W i * (a i * b i / C^2)) ≤ G * V * normalized y D ^ 2 := by
  let m := G * V * 88024^2 / D
  have he : G * V * normalized y D ^ 2 = m * (y^2 / D) := by
    unfold m normalized
    field_simp
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((le_div_iff₀ hD).mpr (by rw [mul_comm];exact ht)) (by unfold m;positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hh := mul_le_mul_of_nonneg_left (hv i hi)
    (mul_nonneg (show 0 ≤ m by unfold m;positivity) (ha i hi))
  simp only [mul_assoc] at hh
  refine (le_of_eq ?_).trans hh
  unfold m charge
  field_simp
theorem factor_normal (hG : 0 < G) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hv : ∀ i ∈ U, charge G V D C (W i) * b i ≤ val i)
    (ha : ∀ i ∈ U, 0 ≤ a i)
    (ht : D * (∑ i ∈ U, a i * val i) ≤ y^2)
    (hd : «Y» ≤ normalized y D)
    (hq : ∀ i ∈ U, cost i * (cost i - C) ≤ a i * b i)
    (hl : ∀ i ∈ U, cost i / C ≤ normalized y D / «Y» ∨
      (G*C)*(cost i - C) ≤ a i * b i) :
    FactorBill U W (fun i => cost i / C) (fun i => a i * b i / C^2)
      G V (normalized y D) «Y» := by
  refine ⟨hd,?_,?_,cost_normal hG hV hD hC hv ha ht⟩
  · intro i hi
    rw [le_div_iff₀ (sq_pos_of_pos hC)]
    refine (le_of_eq ?_).trans (hq i hi)
    field_simp
  · intro i hi
    exact (hl i hi).imp_right fun h => (le_div_iff₀ (sq_pos_of_pos hC)).mpr
      ((le_of_eq (by field_simp)).trans h)
theorem partial_cost {a b C : ℕ} {v : ℚ} (h : (a:ℚ) * ((a - C:ℕ):ℚ) ≤ v*b) :
    (a:ℚ) * ((a:ℚ) - C) ≤ v*b := by
  refine (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)).trans h
  rw [sub_le_iff_le_add]
  exact_mod_cast (show a ≤ a - C + C by omega)
theorem price_normal {k : ℕ} {q : ℕ → ℚ}
    (hD : 0 < D) (h : (∑ i ∈ range k, q i) + H ≤ D) :
    (∑ i ∈ range k, 1/88024 * normalized (q i) D) ≤ 1-H/D := by
  simp only [normalized,div_eq_mul_inv,← Finset.mul_sum,← Finset.sum_mul]
  field_simp
  linarith
theorem square_normal {«X» «Z» : ℚ}
    (hG : 0 < G) (hV : 0 < V) (hD : 0 < D) (hC : 0 < C)
    (hw : ∀ i ∈ U, 0 ≤ W i)
    (hv : ∀ i ∈ U, a i ≤ cost i / (C*88024))
    (hn : ∀ i ∈ U, 0 ≤ a i)
    (h : (∑ i ∈ U, charge G V D C (W i) * cost i ^ 2) ≤ H)
    (hb : D * (H + «Z») ≤ «X» ^ 2) :
    (∑ i ∈ U, W i * a i ^ 2) ≤ G*V*((«X»/D)^2-«Z»/D) := by
  have hm : 0 ≤ G*V/D := by positivity
  have hh : H ≤ «X»^2/D-«Z» := by
    rw [le_sub_iff_add_le,le_div_iff₀ hD,mul_comm]
    exact hb
  have he : G*V*((«X»/D)^2-«Z»/D) = G*V/D*(«X»^2/D-«Z») := by field_simp
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.trans hh) hm)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn _ hi) (hv _ hi) 2) (hw _ hi)).trans_eq ?_
  unfold charge
  field_simp
theorem cost_le_normal {k : ℕ} {q : ℕ → ℕ} {a t z : ℕ} {v l : ℚ} (hC : 0 < C)
    (he : (∑ i ∈ range k, q i) = a) (hv : v ≤ t / (C*88024)) (hl : z / (C*88024) ≤ l) :
    max 0 (v-l-∑ i ∈ range k, 1/88024*((q i:ℚ)/C)) ≤ ((t-z-a:ℕ):ℚ)/(C*88024) := by
  have hpos : 0 < C*88024 := by positivity
  refine max_le (by positivity) ?_
  have hs : (∑ i ∈ range k, 1/88024*((q i:ℚ)/C)) = (a:ℚ)/(C*88024) := by
    rw [← he,Nat.cast_sum]
    simp only [div_eq_mul_inv,← Finset.mul_sum,← Finset.sum_mul]
    field_simp
  rw [hs]
  refine (sub_le_sub (sub_le_sub hv hl) le_rfl).trans ?_
  rw [← sub_div,← sub_div,div_le_div_iff_of_pos_right hpos,sub_le_iff_le_add,sub_le_iff_le_add]
  exact_mod_cast (show t ≤ t-z-a+a+z by omega)
end Atlas71.Multi
end
end

/- AtlasUnit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
universe uK
variable {σ ι K : Type} [Field K] [Fintype σ]
local notation "R" => MvPolynomial σ K
variable {M N : Submodule K (MvPolynomial σ K)} {f g : MvPolynomial σ K}
variable (E : (Fin 3 ⊕ ι) ≃ σ) {D w m : ℕ} {A : ι → ℕ}
variable [Fintype ι] [Infinite K] {L : Type} [Field L] [Algebra K L]
variable {φ : MvPolynomial σ K →ₐ[K] L} {n : ℕ}
theorem tariff_match {s : ℤ} (A : ι → ℕ) (hf : f ≠ 0) (hd : Fintype.card σ = n+1)
    (ht : Coeff (tariffPoly A (wt (jetF E) f) (wt (idxF E) f)
      (fun i => wt (seedF E i) f)) n s) :
    2 * price E (paddedBox E K A) n f = s := by
  rw [← price_double E _ hf hd]
  obtain ⟨k,hk⟩ := tariff_formula E A hf
  have h := price_coeff E A (pow_ne_zero 2 hf) hd
  have he := le_antisymm (h.compare ht ⟨k,fun i hi => (hk i hi).le⟩)
    (ht.compare h ⟨k,fun i hi => (hk i hi).ge⟩)
  unfold price mixed;rw [he]
def jetArea (x y : ℕ) : ℚ := (jetCoef x y:ℚ) / 88024^2
def spaceVolume : ℚ := 92151602049024/682029720077824
def spaceMass (d : ℕ) {κ : Type} [Fintype κ] (A : κ → ℕ) :=
  d.factorial * (14448^2*73576*∏ i, (A i+1))
theorem area_formula (x y : ℕ) :
    jetArea x y = 2*14448^2 / 88024^2 * x + 14448*(2*73576-14448)/88024^2 * y := by
  unfold jetArea jetCoef
  push_cast
  ring
theorem area_pos (x y : ℕ) : 0 ≤ jetArea x y := by
  rw [area_formula];exact add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
theorem unit3 {E : (Fin 3 ⊕ Fin 0) ≃ σ} (A : Fin 0 → ℕ) (hf : f ≠ 0) :
    normalized (price E (paddedBox E K A) 2 f) (spaceMass 3 A) =
      jetArea (wt (jetF E) f) (wt (idxF E) f) / spaceVolume := by
  have hd : Fintype.card σ = 2+1 := by rw [← Fintype.card_congr E];simp
  have h := tariff_match E A hf hd (Tandem.none _ _ _ _)
  rw [Int.cast_mul,Int.cast_ofNat] at h
  have he := mul_left_cancel₀ (by norm_num : (2:ℚ) ≠ 0) h
  rw [he]
  norm_num [normalized,spaceMass,jetArea,spaceVolume,Nat.factorial]
  ring
theorem unit4 {E : (Fin 3 ⊕ Fin 1) ≃ σ} (A : Fin 1 → ℕ) (hf : f ≠ 0) :
    normalized (price E (paddedBox E K A) 3 f) (spaceMass 4 A) =
      3/4 * (jetArea (wt (jetF E) f) (wt (idxF E) f) / spaceVolume) +
      (wt (seedF E 0) f : ℚ)*88024 / (4*((A 0:ℚ)+1)) := by
  have hd : Fintype.card σ = 3+1 := by rw [← Fintype.card_congr E];simp
  have h := tariff_match E A hf hd (Tandem.one _ _ _ _)
  push_cast at h
  rw [show price E (paddedBox E K A) 3 f = _ from (eq_div_iff (by norm_num : (2:ℚ) ≠ 0)).mpr
    ((mul_comm _ _).trans h)]
  simp only [normalized,spaceMass,Fin.prod_univ_one,jetArea,spaceVolume,Nat.factorial]
  push_cast
  field_simp
  ring
theorem unit5 {E : (Fin 3 ⊕ Fin 2) ≃ σ} (A : Fin 2 → ℕ) (hf : f ≠ 0) :
    normalized (price E (paddedBox E K A) 4 f) (spaceMass 5 A) =
      3/5 * (jetArea (wt (jetF E) f) (wt (idxF E) f) / spaceVolume) +
      (wt (seedF E 0) f : ℚ)*88024 / (5*((A 0:ℚ)+1)) +
      (wt (seedF E 1) f : ℚ)*88024 / (5*((A 1:ℚ)+1)) := by
  have hd : Fintype.card σ = 4+1 := by rw [← Fintype.card_congr E];simp
  have h := tariff_match E A hf hd (Tandem.two _ _ _ _)
  push_cast at h
  rw [show price E (paddedBox E K A) 4 f = _ from (eq_div_iff (by norm_num : (2:ℚ) ≠ 0)).mpr
    ((mul_comm _ _).trans h)]
  simp only [normalized,spaceMass,Fin.prod_univ_two,jetArea,spaceVolume,Nat.factorial]
  push_cast
  field_simp
  ring
end Atlas71.Multi
end
end

/- AtlasFocus71 -/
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
variable {u S s «Z» B₀ R : ℚ} {κ : Type} [Fintype κ] {e : (Fin 3 ⊕ κ) ≃ τ}
variable {lim : κ → ℕ} {ℓ : ι → ℚ}
variable [Infinite F]
variable {μ : ℚ} {rows : Iris71.Layers μ}
structure Focus (N : Net K σ) (π : A →ₐ[K] B) (e : (Fin 3 ⊕ κ) ≃ τ) (lim : κ → ℕ)
    (Λ : ℚ) (n : ℕ) {μ : ℚ} (rows : Iris71.Layers μ) : Prop where
  clock : Clocked N π (paddedBox e F lim) Λ
  layer : ∀ i < rows.n, 0 < rows.R i → ∃ t d, t ≤ N.T ∧ (t:ℚ)/Λ = rows.level i ∧
    LayerData e lim (liftSystem F π (N.V t)) n (rows.R i) d
theorem Focus.pressure (p : Focus N π e lim Λ 4 rows) (hs : 0 < s) (hb : 0 ≤ B₀)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, ∀ a, Site N π (paddedBox e F lim) Λ (spaceMass 4 lim) 4 (L i)
      (baseTime «Z» B₀ (k i)) (q i) (k i) (childFloor a «Z» s (ℓ i)))
    (hk : ∀ i ∈ U, k i ≤ 1) (hl : ∀ i ∈ U, 0 ≤ ℓ i) (hr : ∀ i ∈ U, ℓ i ≤ Iris71.childCap s) :
    Iris71.Pressure rows «Z» s B₀ (∑ i ∈ U, share B₀ (k i) (ℓ i) (q i)) := by
  intro i hi hr' hv
  obtain ⟨t,d,ht,he,hd⟩ := p.layer i hi hr'
  apply p.clock.child_layer ht hd he hv hs hb hn _ hk hl hr
  intro j hj
  rw [hd.volume]
  exact hh j hj _
theorem Focus.coarse (p : Focus N π e lim Λ 4 rows) (hs : 0 < s) (hz : 0 ≤ «Z») (hS : 0 < S)
    (hn : ∀ i ∈ U, ∀ k ∈ U, L i ≤ L k → i = k)
    (hh : ∀ i ∈ U, ∀ a, Site N π (paddedBox e F lim) Λ (spaceMass 4 lim) 4 (L i)
      (z i) (q i/S) 2 (parentFloor a «Z» s))
    (hl : ∀ i ∈ U, «Z» ≤ z i) :
    Iris71.CoarseSource rows «Z» s S U q z := by
  refine ⟨?_,hz,hs,?_⟩
  · intro i hi
    simpa [div_mul_cancel₀ _ hS.ne'] using mul_nonneg (hh i hi 0).nonneg hS.le
  intro V hV _ i hi hr hv
  obtain ⟨t,d,ht,he,hd⟩ := p.layer i hi hr
  refine ⟨hd.four,p.clock.parent_layer (L:=L) ht hd he hv hs hS
    (fun i hi j hj => hn i (hV hi) j (hV hj)) ?_ (fun i hi => hl _ (hV hi))⟩
  intro j hj
  rw [hd.volume]
  exact hh j (hV hj) _
end Atlas71.Multi
end
end

/- AtlasPhysicalFocus71 -/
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
variable {μ : ℚ} {rows : Iris71.Layers μ}
variable {N : Net Ω (Fin 5)} {G C : ℕ}
def factor (C : ℕ) : ℚ := C * 88024
structure Pattern (U : Submodule L Source2) (h : ℕ) {μ : ℚ} (rows : Iris71.Layers μ) : Prop where
  num : rows.n = horizon h
  weight : rows.scale = (3*h*88024:ℕ)
  rank : rows.R = levelRank U h
theorem Supply.pattern_first (s : Supply g w t h U) : Pattern U h s.first := ⟨rfl,rfl,rfl⟩
theorem Supply.pattern_second (s : Supply g w t h U) (h' : 1515 ≤ h) :
    Pattern U h (s.second h') := ⟨rfl,rfl,rfl⟩
theorem Scale.factor_pos (r : Scale h a b) : 0 < factor (3*h*b) := by
  have hh : 0 < h := by have := r.low;omega
  have := r.pos
  unfold factor; positivity
theorem Scale.level (r : Scale h a b) (p : Pattern U h rows) (i : ℕ) :
    ((b*(i+1):ℕ):ℚ)/factor (3*h*b) = rows.level i := by
  rw [Iris71.Layers.level,p.weight,factor]
  have hh : 0 < h := by have := r.low;omega
  have := r.pos
  push_cast
  field_simp
  <;> ring
theorem Scale.box (r : Scale h a b) (g w t j) :
    (r.net g w t).V j ≤ boxSpace slots Ω 88021 28892 limits := sections_le _ _ _ _ _
variable {τ κ F : Type} [Fintype τ] [Fintype κ] [Field F] [Algebra Ω F]
variable {E : (Fin 3 ⊕ κ) ≃ τ} {lim : κ → ℕ} {n : ℕ}
variable {π : R →ₐ[Ω] MvPolynomial τ F}
theorem Scale.focus (r : Scale h a b) (p : Pattern U h rows)
    (hc : ∀ j, liftSystem F π ((r.net g w t).V j) ≤ boxSpace E F 88021 28892 lim)
    (hd : ∀ i < horizon h, 0 < levelRank U h i →
      ∃ d, LayerData E lim (liftSystem F π (full r g w t i)) n (levelRank U h i) d) :
    Focus (r.net g w t) π E lim (factor (3*h*b)) n rows := by
  refine ⟨⟨r.factor_pos,fun j _ => box_enlarge E (hc j) (by decide) (by decide) (fun _ => le_rfl)⟩,?_⟩
  intro i hi hr
  rw [p.num] at hi
  rw [p.rank] at hr ⊢
  obtain ⟨d,hd'⟩ := hd _ hi hr
  exact ⟨b*(i+1),d,Nat.mul_le_mul_left b hi,r.level p i,hd'⟩
theorem Supply.eyesS (s : Supply g w t h U) (r : Scale h a b) (p : Pattern U h rows) :
    Focus (r.net g w t) (generic slotsS Ω) fourSlots (rest orderS limits) (factor (3*h*b)) 4 rows :=
  r.focus p (fun j => alignS.box_le (r.box g w t j)) (fun _ hi => s.fourS r hi)
theorem Supply.eyesT (s : Supply g w t h U) (r : Scale h a b) (p : Pattern U h rows) :
    Focus (r.net g w t) (generic slotsT Ω) fourSlots (rest orderT limits) (factor (3*h*b)) 4 rows :=
  r.focus p (fun j => alignT.box_le (r.box g w t j)) (fun _ hi => s.fourT r hi)
theorem Supply.eyesBoth (s : Supply g w t h U) (r : Scale h a b) (p : Pattern U h rows) :
    Focus (r.net g w t) (generic slots Ω) threeSlots (rest orderBoth limits) (factor (3*h*b)) 3 rows :=
  r.focus p (fun j => alignBoth.box_le (r.box g w t j)) (fun _ hi => s.three r hi)
theorem sameSystem (V : System) : liftSystem Ω (AlgHom.id Ω R) V = V := by
  change Submodule.span Ω (V.map LinearMap.id : Set R) = _
  rw [Submodule.map_id,Submodule.span_eq]
theorem Supply.eyesAll (s : Supply g w t h U) (r : Scale h a b) (p : Pattern U h rows) :
    Focus (r.net g w t) (AlgHom.id Ω R) slots limits (factor (3*h*b)) 5 rows :=
  r.focus p (fun j => by rw [sameSystem];exact r.box g w t j) (fun _ hi => by rw [sameSystem];exact s.five r hi)
end Atlas71.Physical
end
end

/- AtlasSlices71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open MvPolynomial Finset Koala73.Geometry
open scoped Classical Pointwise
variable {σ ι : Type} [Fintype σ]
variable (e : (Fin 3 ⊕ ι) ≃ σ)
variable (K : Type) [Field K]
theorem box_seed_add (D w : ℕ) (a b : ι → ℕ) :
    boxSpace e K D w (a+b) = boxSpace e K D w a * boxSpace e K 0 0 b := by
  have he : box e D w (a+b) = box e D w a + box e 0 0 b := by
    ext x
    rw [Set.mem_add]
    constructor
    · rintro ⟨hd,hv,hb⟩
      let y := packExp e 0 0 0 (fun i => min (x (seedSlot e i)) (b i))
      have hy : y ≤ x := by
        intro j
        obtain ⟨i,rfl⟩ := e.surjective j
        cases i with
        | inl i =>
          change y (xSlot e i) ≤ _
          fin_cases i <;> simp [y]
        | inr i =>
          change y (seedSlot e i) ≤ x (seedSlot e i)
          simp [y]
      refine ⟨x-y,?_,y,?_,tsub_add_cancel_of_le hy⟩
      · simp only [box,Set.mem_ofPred_eq,Finsupp.tsub_apply,y,pack_jet,pack_seed]
        refine ⟨hd,hv,fun i => ?_⟩
        have h : x (seedSlot e i) ≤ a i + b i := hb i
        omega
      · simp [box,y]
    · rintro ⟨u,⟨hu,hv,hw⟩,v,⟨hx,hy,hz⟩,rfl⟩
      simp only [box,Set.mem_ofPred_eq,Finsupp.add_apply]
      exact ⟨by omega,by omega,fun i => Nat.add_le_add (hw i) (hz i)⟩
  rw [boxSpace,he,restrictSupport_add];rfl
theorem seeds_pow (a : ι → ℕ) (n : ℕ) :
    (boxSpace e K 0 0 a)^n = boxSpace e K 0 0 (fun i => n*a i) := by
  unfold boxSpace
  rw [← restrictSupport_nsmul]
  have he := box_powers e (m:=0) (D:=0) (by decide) a n
  simp only [Nat.mul_zero] at he
  rw [he]
omit [Fintype σ] in
theorem change_id (V : Submodule K (MvPolynomial σ K)) :
    liftSystem K (AlgHom.id K (MvPolynomial σ K)) V = V := by
  change Submodule.span K (V.map LinearMap.id : Set (MvPolynomial σ K)) = _
  rw [Submodule.map_id,Submodule.span_eq]
end Atlas71.Multi
end
end

/- AtlasFaces71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
abbrev wideBox := paddedBox slots Ω limits
abbrev baseBox := paddedBox threeSlots (Generic 2) (rest orderBoth limits)
abbrev leftBox := paddedBox fourSlots (Generic 1) (rest orderS limits)
abbrev rightBox := paddedBox fourSlots (Generic 1) (rest orderT limits)
theorem seedBox (a b : ℕ) :
    boxSpace slots Ω 88024 28896 ![a,b] = «Y» * S^a * T^b := by
  rw [«Y»,S,T,seeds_pow,seeds_pow,← box_seed_add]
  change _ = boxSpace slots Ω 88024 28896 (![0,0]+(fun i => a*(![1,0] i))) *
    boxSpace slots Ω 0 0 (fun i => b*(![0,1] i))
  rw [← box_seed_add]
  congr 1
  funext i; fin_cases i
  · change a = 0+a*1+b*0
    ring
  · change b = 0+a*0+b*1
    ring
theorem full_face : wideBox = «Y» * S^3612000 * T^277200 := by
  rw [← seedBox]
  change boxSpace slots Ω 88024 28896 _ = _
  congr 1
  funext i; fin_cases i <;> rfl
theorem left_face : leftBox = liftSystem (Generic 1) (generic slotsS Ω) («Y» * T^277200) := by
  have he : «Y» * T^277200 = boxSpace slots Ω 88024 28896 ![0,277200] := by
    rw [seedBox,pow_zero,mul_one]
  rw [he,alignS.box_eq]
  change boxSpace fourSlots (Generic 1) 88024 28896 _ = _
  congr 1;funext i;fin_cases i;rfl
theorem right_face : rightBox = liftSystem (Generic 1) (generic slotsT Ω) («Y» * S^3612000) := by
  have he : «Y» * S^3612000 = boxSpace slots Ω 88024 28896 ![3612000,0] := by
    rw [seedBox,pow_zero,mul_one]
  rw [he,alignT.box_eq]
  change boxSpace fourSlots (Generic 1) 88024 28896 _ = _
  congr 1;funext i;fin_cases i;rfl
theorem base_face : baseBox = liftSystem (Generic 2) (generic slots Ω) «Y» := by
  rw [«Y»,alignBoth.box_eq]
  change boxSpace threeSlots (Generic 2) 88024 28896 _ = _
  congr 1;funext i;exact Fin.elim0 i
end Iris71.Geo
end
end

/- AtlasFaceExpand71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
theorem repeat_pair (h : Good U) (g : Good V) : ProperList [U,V] :=
  ((show ProperList [] by simp [ProperList]).cons g).cons h
theorem mixed_plus (hl : ProperList L) (hd : dim J ≤ L.length+1)
    (hu : Good U) (hv : Good V) (n : ℕ) :
    mixed J ((U*V^n)::L) = mixed J (U::L) + (n:ℚ)*mixed J (V::L) := by
  rw [mixed_mul hl hd hu (hv.pow _),mixed_pow hl hd hv]
theorem cross_seed {B : System} (hb : Good B) (hu : Good U) (hv : Good V)
    (hd : dim J = 3) (n : ℕ) :
    mixed J [B,U*V^n,U] = mixed J [U,U,B] + (n:ℚ)*mixed J [U,B,V] := by
  have hf := hu.mul (hv.pow n)
  rw [mixed_perm (I:=J) ((repeat_pair hf hu).cons hb) hd.le (List.Perm.swap (U*V^n) B [U]),
    mixed_plus (repeat_pair hb hu) hd.le hu hv]
  rw [mixed_perm (I:=J) ((repeat_pair hb hu).cons hu) hd.le ((List.Perm.swap U B []).cons U),
    mixed_perm (I:=J) ((repeat_pair hb hu).cons hv) hd.le
      (show [V,B,U].Perm [U,B,V] from ((List.Perm.swap U B []).cons V).trans
        ((List.Perm.swap U V [B]).trans ((List.Perm.swap B V []).cons U)))]
theorem full_seed {B : System} (hb : Good B) (hu : Good U) (hv : Good V)
    (hd : dim J = 3) (n : ℕ) :
    mixed J [B,U*V^n,U*V^n] = mixed J [U,U,B] + 2*n*mixed J [U,B,V] +
      (n:ℚ)^2*mixed J [V,B,V] := by
  let W := U*V^n
  have hf := hu.mul (hv.pow n)
  rw [mixed_perm (I:=J) ((repeat_pair hf hf).cons hb) hd.le (List.Perm.swap W B [W]),
    mixed_plus (repeat_pair hb hf) hd.le hu hv]
  have he : mixed J [U,B,W] = mixed J [B,W,U] :=
    mixed_perm ((repeat_pair hb hf).cons hu) hd.le
      ((List.Perm.swap B U [W]).trans ((List.Perm.swap W U []).cons B))
  have he' : mixed J [V,B,W] = mixed J [W,B,V] :=
    mixed_perm ((repeat_pair hb hf).cons hv) hd.le
      (((List.Perm.swap W B []).cons V).trans ((List.Perm.swap W V [B]).trans ((List.Perm.swap B V []).cons W)))
  rw [he,he']
  dsimp only [W]
  rw [cross_seed hb hu hv hd,mixed_plus (repeat_pair hb hv) hd.le hu hv]
  ring
theorem single_seed {B : System} (hb : Good B) (hu : Good U) (hv : Good V)
    (hd : dim J = 2) (n : ℕ) :
    mixed J [B,U*V^n] = mixed J [U,B] + (n:ℚ)*mixed J [B,V] := by
  rw [mixed_perm (I:=J) (repeat_pair hb (hu.mul (hv.pow n))) hd.le (List.Perm.swap (U*V^n) B []),
    mixed_plus (L:= [B]) (by simpa [ProperList] using hb) hd.le hu hv,
    mixed_perm (I:=J) (repeat_pair hv hb) hd.le (List.Perm.swap B V [])]
end Iris71.Geo
end
end

/- AtlasPane71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
theorem seed_other (hi : seedIdeal J = ⊥) : Nonconstant J 4 := by
  intro a h
  let q : MvPolynomial (Fin 2) Ω := MvPolynomial.X 1 - MvPolynomial.C a
  have hq : q ∈ J.comap Cut.st := by
    rw [Ideal.mem_comap]
    unfold q
    rw [map_sub,MvPolynomial.aeval_X,MvPolynomial.aeval_C]
    exact h
  rw [show J.comap Cut.st = ⊥ from independent_slots hi,Ideal.mem_bot] at hq
  have he := congrArg (MvPolynomial.aeval (R:=Ω) (![0,a+1] : Fin 2 → Ω)) hq
  simp [q] at he
theorem degree_base (hp : Parent P axis) :
    deg (P.map (generic slots Ω)) baseBox = 88024*degreeG P := by
  have hd := generic_dimension slots hp.prime (independent_slots hp.seeds)
  rw [hp.size,Fintype.card_fin] at hd
  have he : dim (P.map (generic slots Ω)) = 1 := by omega
  rw [deg,he,base_face,degreeG,mixed_seed hp.prime hp.size hp.seeds jet_good,
    List.replicate_succ,List.replicate_zero]
  ring
structure Pane where
  e : (Fin 4 ⊕ Fin 1) ≃ Fin 5
  o : (Fin 1 ⊕ Fin 1) ≃ Fin 2
  h : Aligned slots fourSlots e o
  u : System
  v : System
  m : ℕ
  pos : 0 < m
  lim : rest o limits 0 + 1 = m
  gu : Good u
  gv : Good v
  frame : paddedBox fourSlots (Generic 1) (rest o limits) =
    liftSystem (Generic 1) (generic e Ω) («Y» * v^m)
  ind : ∀ {J}, J.IsPrime → seedIdeal J = ⊥ → independent e J
  line : ∀ {J}, Line J → independent e J
  proj : ∀ {J L}, J.IsPrime → independent e J → ProperList L → dim J ≤ 1+L.length →
    mixed J (u::L) = mixed (J.map (generic e Ω)) (L.map (liftSystem (Generic 1) (generic e Ω)))
  drop : ∀ {J}, J.IsPrime → dim J = 3 → seedIdeal J = ⊥ → mixed J [v,u,v] = 0
  both : ∀ {J}, dim J = 3 → mixed J [«Y»,u,v] = mixed J [«Y»,S,T]
  pair : ∀ {J}, dim J = 2 → mixed J [u,v] = mixed J [S,T]
theorem pane_proj {e : (Fin 4 ⊕ Fin 1) ≃ Fin 5} (h : directions Ω (seedPoly e Ω) = [U])
    (hp : J.IsPrime) (hi : independent e J) (hl : ProperList L) (hd : dim J ≤ 1+L.length) :
    mixed J (U::L) = mixed (J.map (generic e Ω)) (L.map (liftSystem (Generic 1) (generic e Ω))) := by
  have he := generic_mixed e hp hi hl (by simpa using hd)
  rw [h] at he
  exact he
def firstPane : Pane where
  e := slotsS
  o := orderS
  h := alignS
  u := S
  v := T
  m := 277200
  pos := by decide
  lim := rfl
  gu := S_good
  gv := T_good
  frame := left_face
  ind := fun hp hi => independent_slotsS hp (seed_first hi)
  line := fun hp => independent_slotsS hp.prime hp.seed
  proj := pane_proj directions_slotsS
  drop := seeds_right
  both := fun _ => rfl
  pair := fun _ => rfl
def secondPane : Pane where
  e := slotsT
  o := orderT
  h := alignT
  u := T
  v := S
  m := 3612000
  pos := by decide
  lim := rfl
  gu := T_good
  gv := S_good
  frame := right_face
  ind := fun hp hi => independent_slotsT hp (seed_other hi)
  line := fun hp => independent_slotsT hp.prime hp.other
  proj := pane_proj directions_slotsT
  drop := by
    intro J hp hd hi
    rw [mixed_perm (I:=J) ((repeat_pair T_good S_good).cons S_good) hd.le
      ((List.Perm.swap S T []).cons S),seeds_left hp hd hi]
  both := fun hd => mixed_perm ((repeat_pair T_good S_good).cons jet_good) hd.le
    ((List.Perm.swap S T []).cons «Y»)
  pair := fun hd => mixed_perm (repeat_pair T_good S_good) hd.le (List.Perm.swap S T [])
end Iris71.Geo
end
end

/- IrisGeoDirectReverse -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
variable {C Z₀ : Ideal R} {A : System} {F Q N D : R} {d : ℕ}
local notation "U" => axisU
local notation "B₁" => frame 1 1
local notation "B₂" => frame 2 2
theorem reverse_zero (hp : Parent Z₀ false) (ha : Good A) : mixed Z₀ [T,A,T] = 0 := by
  let : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
  have hs := seed_other hp.seeds
  have hm := generic_dimension slotsT hp.prime (independent_slotsT hp.prime hs)
  rw [hp.size,Fintype.card_fin] at hm
  have hj : dim (Z₀.map (generic slotsT Ω)) ≤ 2 := by omega
  have h₁ := ha.change_system (Generic 1) (generic slotsT Ω)
  have he := mixed_pow (l:=[liftSystem (Generic 1) (generic slotsT Ω) A])
    (by simpa [ProperList] using h₁) hj (standard_good (Fin 4) (Generic 1)) 0
  rw [pow_zero,Nat.cast_zero,zero_mul] at he
  rw [rotate3 hp.size.le T_good ha T_good,rotate3 hp.size.le ha T_good T_good,
    mixed_slotsT hp.prime hs ((proper1 ha).cons T_good)
      (by simp [hp.size]),List.map_cons,List.map_cons,List.map_nil,T_image,he]
def reverseX (Z₀ : Ideal R) := mixed Z₀ [B₂,U,T]
def reverseY (Z₀ : Ideal R) := mixed Z₀ [B₂,B₂,T]/2-reverseX Z₀
theorem reverse_nn (hd : dim Z₀ = 3) : 0 ≤ reverseX Z₀ ∧ 0 ≤ reverseY Z₀ := by
  have hm := mixed_mono ((proper1 T_good).cons (frame_good 2 2)) hd.le
    axisU_good (frame_good 1 1) (jet_pencil (by decide : (0:Fin 5) ≤ 1))
  rw [three_swap hd axisU_good (frame_good 2 2) T_good] at hm
  exact ⟨mixed_nonneg (((proper1 T_good).cons axisU_good).cons (frame_good ..)) hd.le,
    by unfold reverseY reverseX
       linarith only [hm,jet_index ((proper1 T_good).cons (frame_good 2 2)) hd.le]⟩
theorem reverse_price (hd : dim Z₀ = 3) :
    Link.c θ*reverseY Z₀+Plane.a θ*reverseX Z₀ ≤ degreeJ Z₀ := by
  have hh := jet_mixed ((proper1 T_good).cons jet_good) hd.le
  rw [three_swap hd axisU_good jet_good T_good,three_swap hd (frame_good 2 2) jet_good T_good,
    jet_mixed ((proper1 T_good).cons axisU_good) hd.le,
    jet_mixed ((proper1 T_good).cons (frame_good 2 2)) hd.le,
    three_swap hd axisU_good (frame_good 2 2) T_good] at hh
  rw [degreeJ,hh]
  unfold Link.c Plane.a θ reverseY reverseX
  linarith only [mixed_nonneg (((proper1 T_good).cons axisU_good).cons axisU_good) hd.le]
theorem Probe.reverse (p : Probe Z₀ F Q N D) (q : PlaneLaw Z₀ F d)
    (h : Parent Z₀ false) (hv : dim (planeIdeal Z₀) = 3) :
    mixed Z₀ [varied Ω Q,B₁,T] ≤ reverseY Z₀+planeX F*reverseX Z₀ := by
  have hd := h.size
  have hw := (plane_widths h.prime hd hv).2
  have hh := p.polar.estimate ((proper1 T_good).cons (frame_good 1 1)) hd.le
  rw [reverse_zero h (frame_good ..),hw,three_swap hd S_good (frame_good 1 1) T_good,q.total] at hh
  have h₁ := jet_index ((proper1 T_good).cons (frame_good 2 2)) hd.le
  rw [three_swap hd (frame_good 1 1) (frame_good 2 2) T_good] at h₁
  have h₂ := jet_index ((proper1 T_good).cons axisU_good) hd.le
  rw [three_swap hd (frame_good 1 1) axisU_good T_good,hw] at h₂
  rw [q.second] at h₂ hh
  have hx : (1:ℚ) ≤ planeX F := by exact_mod_cast p.polar.vertical.trans_le p.polar.xy
  unfold reverseY reverseX
  linarith only [hh,h₁,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hx)]
end Iris71.Geo.Flow
end
end

/- IrisGeoDirectProper -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height Iris71.Dual
variable {C Z₀ : Ideal R} {F Q N D : R} {d : ℕ}
local notation "B₁" => frame 1 1
theorem reverse_limit (hd : dim Z₀ = 3) (hj : degreeJ Z₀ ≤ 300000)
    (hx : (planeX F:ℚ)*degreeJ Z₀ ≤ 570000000) :
    reverseY Z₀ + planeX F*reverseX Z₀ < p7000 := by
  obtain ⟨h₁,h₂⟩ := reverse_nn hd
  have h₃ := reverse_price hd
  have h₄ := (le_add_of_nonneg_right (mul_nonneg Dual.slope.ap.le h₁)).trans h₃
  have h₅ := (le_add_of_nonneg_left (mul_nonneg (Link.c_pos Dual.slope).le h₂)).trans h₃
  have h₆ := (mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg (planeX F))).trans hx
  norm_num [Link.c,Plane.a,θ,p7000] at h₄ h₆ ⊢
  linarith only [h₄,h₆,hj]
theorem Probe.remains (p : Probe Z₀ F Q N D) (q : PlaneLaw Z₀ F d) (hn : Q ∉ Z₀)
    (h : Parent Z₀ false) (hv : dim (planeIdeal Z₀) = 3)
    (hj : degreeJ Z₀ ≤ 300000) (hx : (planeX F:ℚ)*degreeJ Z₀ ≤ 570000000)
    (hc : C.IsPrime) (hd : dim C = 2) (hs : Nonconstant C 3) (hl : Z₀ ≤ C)
    (hi : PairFull C) (he : pEquation ∈ C) : Q ∉ C := by
  obtain ⟨H,b⟩ := branch hc hd hi
  have ht := b.lower hc hd hs
    (show MvPolynomial.X 3^p7000 - MvPolynomial.X 4 ∈ C from he) (by decide)
  intro hm
  have hu := component_cut h.prime h.size hn hc hd hl hm ((proper1 T_good).cons (frame_good 1 1))
    rfl (varied_good _) (varied_var _)
  exact (reverse_limit h.size hj hx).not_ge ((ht.trans hu).trans (p.reverse q h hv))
theorem regular_choice (q : PlaneLaw Z₀ F d)
    (h : Parent Z₀ false) (hv : dim (planeIdeal Z₀) = 3)
    (hj : degreeJ Z₀ ≤ 300000) (hx : (planeX F:ℚ)*degreeJ Z₀ ≤ 570000000)
    (hc : C.IsPrime) (hd : dim C = 2) (hs : Nonconstant C 3) (hl : Z₀ ≤ C)
    (hi : PairFull C) (he : pEquation ∈ C)
    (hp : 0 < planeY F → ∃ Q N D, Probe Z₀ F Q N D ∧ Q ∉ Z₀) :
    Adequate Z₀ C F := by
  intro hy
  obtain ⟨Q,N,D,p,hn⟩ := hp hy
  exact ⟨Q,N,D,p,p.remains q hn h hv hj hx hc hd hs hl hi he⟩
end Iris71.Geo.Flow
end
end

/- AtlasMarginalHigh71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset Module MvPolynomial
open scoped Classical Pointwise
variable {K E L ι σ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι]
variable {A B : Submodule K L} {d e : G ι}
variable {V : ι → Submodule K L} {θ : MvPolynomial ι K →ₐ[K] E} {x y : L}
variable {κ : Type} [Fintype κ] {U : κ → Submodule K (MvPolynomial ι K)}
variable {l : List κ} {a b : ℤ}
theorem high_transfer [Infinite K] (hm : Ratios θ) (hu : Valid U)
    [Module.Finite K A] [Module.Finite K B] (h : «over» E B = «over» E A)
    (hh : High (fun d => steps l (size (pull θ L U) B) d = a)) :
    High (fun d => steps l (size (pull θ L U) A) d = a) := by
  have : ∀ i, Module.Finite K (pull θ L U i) := by
    intro i;have := (hu.1 i).2;unfold pull;infer_instance
  obtain ⟨e,c,hc,ht⟩ := pull_clear hm hu h.ge
  obtain ⟨e',c',hc',ht'⟩ := pull_clear hm hu h.le
  obtain ⟨r,hr⟩ := (hh.both (size_le hc ht l)).both (size_le hc' ht' l)
  refine ⟨r+e',fun d hd => ?_⟩
  have hd' : r ≤ d := fun i => (Nat.le_add_right _ _).trans (hd i)
  have h₀ : r ≤ d-e' := fun i => Nat.le_sub_of_add_le (hd i)
  have h₁ := (hr d hd').1.2
  have h₂ := (hr (d-e') h₀).2
  rw [(hr (d+e) (fun i => (hd' i).trans (Nat.le_add_right _ _))).1.1] at h₁
  rw [(hr (d-e') h₀).1.1,show d-e'+e' = d from funext fun i =>
    Nat.sub_add_cancel ((Nat.le_add_left _ _).trans (hd i))] at h₂
  exact le_antisymm h₁ h₂
theorem marginal_high [Infinite K] (hm : Ratios θ) (hu : Valid U) [Module.Finite K A]
    (hb : High (fun d => steps l (fun d => col (RingHom.ker θ) (piece U d)) d = b)) :
    High (fun d => steps l (size (pull θ L U) A) d = (finrank E («over» E A):ℤ) * b) := by
  let v := Module.finBasis E («over» E A)
  let y := fun i => (v i).val
  let B := Submodule.span K (Set.range y)
  have hB : Module.Finite K B := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  have hs : «over» E B = «over» E A := by
    unfold B
    rw [«over»,Submodule.span_span_of_tower]
    exact basis_span («over» E A) v
  have hy : LinearIndependent E y := v.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr
    («over» E A).injective_subtype)
  have hh : High (fun d => steps l (size (pull θ L U) B) d =
      (finrank E («over» E A):ℤ) * b) := by
    refine hb.mp (fun d hd => ?_)
    unfold B
    rw [sample_tensor hu hy,Fintype.card_fin,steps_scale,hd]
  exact high_transfer hm hu hs hh
end Atlas71.Multi
end
end

/- AtlasJump71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ κ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Fintype κ] [Finite σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable {A : Submodule K (MvPolynomial ι K)} {U : κ → Submodule K (MvPolynomial ι K)}
variable {l : List (Submodule K (MvPolynomial ι K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {δ : MvPolynomial σ K →ₐ[K] L}
variable {π : MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable {I : Ideal (MvPolynomial ι K)} {J : Ideal (MvPolynomial σ K)}
variable {D B : Submodule K (MvPolynomial σ K)}
theorem jump_rank [Infinite K] (hm : Ratios θ) (h : δ.comp π = castTo θ L)
    (hl : ProperList l) (hq : dim (RingHom.ker θ) ≤ l.length)
    (B : Submodule K S) [Module.Finite K B] :
    High (fun d => moves (l.map (carry π)) (col (RingHom.ker δ))
      (sheet (carry π ∘ canon l) B d) =
      (finrank E («over» E (B.map δ.toLinearMap)):ℤ)*symbol (RingHom.ker θ) l) := by
  let U := canon l
  have hu := canon_valid hl
  obtain ⟨t,ht⟩ := list_at (W:=U) (t:=l) (fun _ h => canon_mem h)
  have hb : High (fun d => steps t (fun d => col (RingHom.ker θ) (piece U d)) d =
      symbol (RingHom.ker θ) l) := by
    rw [moves_piece,ht]
    exact symbol_fixed hu (fun _ h => canon_mem h) hq
  have he := marginal_high (A:=B.map δ.toLinearMap) hm hu hb
  rw [← carried_size h hu,moves_steps,← List.map_map,ht] at he
  exact he
def growthRank (E : Type) [Field E] [Algebra E L] (δ : S →ₐ[K] L)
    (B D : Submodule K S) :=
  finrank E («over» E ((B * D).map δ.toLinearMap)) - finrank E («over» E (B.map δ.toLinearMap))
theorem jump_eq
    (hB : Good B) (hD : Good D) (δ : S →ₐ[K] L) :
    (growthRank E δ B D : ℤ) =
    (finrank E («over» E ((B*D).map δ.toLinearMap)):ℤ) - finrank E («over» E (B.map δ.toLinearMap)) := by
  have := (hB.mul hD).2
  have he : B ≤ B*D := by
    intro x hx;simpa using Submodule.mul_mem_mul hx hD.1
  exact Int.ofNat_sub (Submodule.finrank_mono (Submodule.span_mono (Submodule.map_mono he)))
theorem rank_stage (hD : Good D) (hu : Valid U) (π : R →ₐ[K] S) :
    Valid (extend (extend (carry π ∘ U) D) (standard σ K)) := by
  have hh : ∀ i, Good (extend (extend (carry π ∘ U) D) (standard σ K) i) := by
    rintro (_|(_|i))
    · exact standard_good _ _
    · exact hD
    exact carry_good _ (hu.1 i)
  exact ⟨hh,(standard_ample σ K).inc (product_le (fun i => (hh i).1) none)⟩
def stageBox (D : Submodule K S) (m : ℕ) := D^m * standard σ K ^ m
theorem jump_high [Infinite K] (hD : Good D) (hl : ProperList l)
    (hd : dim J ≤ l.length+1) (π : R →ₐ[K] S) :
    ∃ a : ℕ, ∀ m ≥ a, High (fun d =>
      moves (D::l.map (carry π)) (col J) (sheet (carry π ∘ canon l) (stageBox D m) d) =
        symbol J (D::l.map (carry π))) := by
  let U := canon l
  let W := extend (extend (carry π ∘ U) D) (standard σ K)
  have hv : ∀ A ∈ D :: l.map (carry π), ∃ i, W i = A := by
    intro A hA
    rcases List.mem_cons.mp hA with rfl|ha
    · exact ⟨some none,rfl⟩
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp ha
    obtain ⟨i,hi⟩ := canon_mem hB
    exact ⟨some (some i),congrArg (carry π) hi⟩
  obtain ⟨a,ha⟩ := High.uniform (symbol_fixed (rank_stage hD (canon_valid hl) π) hv
    (I:=J) (by simpa using hd))
  refine ⟨a,fun m hm => ⟨fun _ => a,fun d hd' => ?_⟩⟩
  let e : G (Option (Option (Option (Fin l.length)))) := fun o => o.elim m fun z => z.elim m d
  have he := ha e (by rintro (_|(_|i));exact hm;exact hm;exact hd' i)
  rw [piece_extend,piece_extend,mul_assoc] at he
  exact he
end Atlas71.Multi
end
end

/- AtlasIncrement71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {K E L ι σ κ : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
  [Algebra E L] [IsScalarTower K E L] [Fintype ι] [Fintype κ] [Fintype σ]
local notation "R" => MvPolynomial ι K
local notation "S" => MvPolynomial σ K
variable {A : Submodule K (MvPolynomial ι K)} {U : κ → Submodule K (MvPolynomial ι K)}
variable {l : List (Submodule K (MvPolynomial ι K))}
variable {θ : MvPolynomial ι K →ₐ[K] E} {δ : MvPolynomial σ K →ₐ[K] L}
variable {π : MvPolynomial ι K →ₐ[K] MvPolynomial σ K}
variable {I : Ideal (MvPolynomial ι K)} {J : Ideal (MvPolynomial σ K)}
variable {D B : Submodule K (MvPolynomial σ K)}
variable [Infinite K]
theorem jump_calc (hm : Ratios θ) (h : δ.comp π = castTo θ L)
    (hD : Good D) (hl : ProperList l) (hq : dim (RingHom.ker θ) ≤ l.length)
    (hd : dim (RingHom.ker δ) ≤ l.length+1) :
    ∃ k : ℕ, ∀ m ≥ k, mixed (RingHom.ker δ) (D::l.map (carry π)) =
      (growthRank E δ (stageBox D m) D:ℚ) * mixed (RingHom.ker θ) l := by
  obtain ⟨a,ha⟩ := jump_high hD hl hd π
  refine ⟨a,fun m hm' => ?_⟩
  let B := stageBox D m
  have hB : Good B := (hD.pow _).mul ((standard_good σ K).pow _)
  have := hB.2
  have := (hB.mul hD).2
  obtain ⟨d,h₁,h₂,h₃⟩ := ((ha m hm').both
    ((jump_rank hm h hl hq B).both (jump_rank hm h hl hq (B*D)))).use
  rw [moves_cons,sheet,mul_assoc] at h₁
  have he : symbol (RingHom.ker δ) (D::l.map (carry π)) =
      (growthRank E δ B D:ℤ) * symbol (RingHom.ker θ) l := by
    rw [←h₁,jump_eq hB hD,sub_mul,←h₂,←h₃];rfl
  rw [mixed,mixed,he,Int.cast_mul,Int.cast_natCast]
theorem jump_projection (hm : Ratios θ) (h : δ.comp π = castTo θ L)
    (hd : dim (RingHom.ker δ) ≤ dim (RingHom.ker θ)+1) (hD : Good D) :
    ∃ d : ℕ, ∀ l : List (Submodule K R), ProperList l →
      dim (RingHom.ker θ) ≤ l.length →
      mixed (RingHom.ker δ) (D::l.map (carry π)) = d*mixed (RingHom.ker θ) l := by
  let I := RingHom.ker θ
  let p := List.replicate (dim I) (standard ι K)
  have hp : ProperList p := ProperList.replicate (standard_good _ _) _
  have hq : dim (RingHom.ker θ) ≤ p.length := (List.length_replicate ..).ge
  have hpos : 0 < mixed I p := deg_positive (RingHom.ker_isPrime θ).ne_top
    (standard_good _ _) (standard_ample _ _)
  obtain ⟨r,hr⟩ := jump_calc hm h hD hp hq (hd.trans (Nat.add_le_add_right hq _))
  refine ⟨growthRank E δ (stageBox D r) D,fun l hl hd' => ?_⟩
  obtain ⟨s,hs⟩ := jump_calc hm h hD hl hd' (hd.trans (Nat.add_le_add_right hd' _))
  have he := (hr (r+s) (by omega)).symm.trans (hr r le_rfl)
  rw [hs (r+s) (by omega),mul_right_cancel₀ hpos.ne' he]
theorem growth_projection (hj : J.IsPrime) (π : R →ₐ[K] S)
    (hd : dim J ≤ dim (J.comap π) + 1) (hD : Good D) :
    ∃ d : ℕ, ∀ l : List (Submodule K R), ProperList l → dim (J.comap π) ≤ l.length →
      mixed J (D::l.map (carry π)) = d*mixed (J.comap π) l := by
  let I := J.comap π
  let : I.IsPrime := hj.comap π
  let L := FractionRing (S ⧸ J)
  let E := FractionRing (R ⧸ I)
  let ψ := (geomPoint J).comp π
  have he : RingHom.ker ψ = I := congrArg (fun Q : Ideal S => Q.comap π) (ker_geomPoint J)
  let g := Ideal.Quotient.liftₐ I ψ (fun x hx => show x ∈ RingHom.ker ψ by rw [he];exact hx)
  have hg : Function.Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [← he];exact hx)
  let u : E →ₐ[K] L := IsFractionRing.liftAlgHom hg
  let : Algebra E L := u.toRingHom.toAlgebra
  let : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun x => (u.commutes x).symm
  have h : (geomPoint J).comp π = castTo (geomPoint I) L := by
    apply AlgHom.ext
    intro x
    change ψ x = u (algebraMap (R ⧸ I) E (Ideal.Quotient.mk I x))
    rw [show u = IsFractionRing.liftAlgHom hg from rfl,IsFractionRing.liftAlgHom_apply,
      IsFractionRing.lift_algebraMap]
    rfl
  have hh := jump_projection (geom_ratios I) h (by rw [ker_geomPoint,ker_geomPoint];exact hd) hD
  rw [ker_geomPoint,ker_geomPoint] at hh
  exact hh
end Atlas71.Multi
end
end

/- AtlasPaneDegree71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
namespace Pane
variable (p : Pane)
abbrev π := generic p.e Ω
abbrev image (P : Ideal R) := P.map p.π
abbrev D := paddedBox fourSlots (Generic 1) (rest p.o limits)
abbrev jet := liftSystem (Generic 1) p.π «Y»
def β : ℚ := p.m / 88024
def I (P : Ideal R) := mixed P [«Y»,«Y»,p.u] / 88024^2
def H (P : Ideal R) := degreeG P / 2 + p.I P / (4*p.β)
def surf (P : Ideal R) := mixed P [«Y»,p.u] / 88024
def count (P : Ideal R) := mixed P [p.u]
def W : ℕ := spaceMass 4 (rest p.o limits)
theorem β_pos : 0 < p.β := div_pos (Nat.cast_pos.mpr p.pos) (by norm_num)
theorem W_expr : (p.W:ℚ) = 4*p.β*Dual.V*88024^4 := by
  rw [W,spaceMass,Fin.prod_univ_one,p.lim,β,Dual.V]
  norm_num [Nat.factorial]
  ring
theorem dimension (hp : P.IsPrime) (hi : independent p.e P) :
    dim (p.image P) + 1 = dim P := by
  rw [generic_dimension p.e hp hi,Fintype.card_fin,Nat.add_comm]
theorem center (hp : P.IsPrime) (hi : independent p.e P) :
    (p.image P).comap p.π = P := (generic_prime p.e hp hi).2
theorem prime (hp : P.IsPrime) (hi : independent p.e P) :
    (p.image P).IsPrime := (generic_prime p.e hp hi).1
theorem degree_parent (hp : Parent P axis) :
    deg (p.image P) p.D = 88024^2 * (p.I P + 2*p.β*degreeG P) := by
  have hi := p.ind hp.prime hp.seeds
  have hd := p.dimension hp.prime hi
  rw [hp.size] at hd
  have he : dim (p.image P) = 2 := by omega
  have hf := jet_good.mul (p.gv.pow p.m)
  have hh := p.proj hp.prime hi (repeat_pair hf hf) hp.size.le
  rw [deg,he]
  simp only [D,p.frame,List.replicate_succ,List.replicate_zero]
  simp only [List.map_cons,List.map_nil] at hh
  rw [show p.image P = P.map (generic p.e Ω) from rfl,←hh,full_seed p.gu jet_good p.gv hp.size,
    p.drop hp.prime hp.size hp.seeds,p.both hp.size,degreeG,I,β]
  ring
theorem degree_H (hp : Parent P axis) :
    deg (p.image P) p.D = 88024^2 * (4*p.β*p.H P) := by
  rw [p.degree_parent hp,H]
  have := p.β_pos
  field_simp
  ring
theorem cross_parent (hp : Parent P axis) :
    mixed (p.image P) [p.D,p.jet] = 88024^2 * (p.I P + p.β*degreeG P) := by
  have hi := p.ind hp.prime hp.seeds
  have hf := jet_good.mul (p.gv.pow p.m)
  have hh := p.proj hp.prime hi (repeat_pair hf jet_good) hp.size.le
  simp only [List.map_cons,List.map_nil] at hh
  rw [D,p.frame]
  exact hh.symm.trans (by rw [cross_seed p.gu jet_good p.gv hp.size,p.both hp.size,degreeG,I,β];ring)
theorem degree_surf (hp : Surface P) :
    deg (p.image P) p.D = 88024 * (p.surf P + p.β*surfaceN P) := by
  have hi := p.ind hp.prime hp.seeds
  have hd := p.dimension hp.prime hi
  rw [hp.size] at hd
  have he : dim (p.image P) = 1 := by omega
  have hf := jet_good.mul (p.gv.pow p.m)
  have hh := p.proj hp.prime hi (L:=[«Y» * p.v^p.m]) (by simpa [ProperList] using hf) hp.size.le
  rw [deg,he,D,p.frame,List.replicate_succ,List.replicate_zero]
  exact hh.symm.trans (by rw [single_seed p.gu jet_good p.gv hp.size,p.pair hp.size,surf,surfaceN,β];ring)
theorem surf_jet (hp : Surface P) : deg (p.image P) p.jet = 88024*p.surf P := by
  have hi := p.ind hp.prime hp.seeds
  have hd := p.dimension hp.prime hi
  rw [hp.size] at hd
  have he : dim (p.image P) = 1 := by omega
  have hh := p.proj hp.prime hi (L:=[«Y»]) (by simpa [ProperList] using jet_good) hp.size.le
  rw [deg,he,List.replicate_succ,List.replicate_zero]
  exact hh.symm.trans (by rw [mixed_perm (I:=P) (repeat_pair p.gu jet_good) hp.size.le
    (List.Perm.swap «Y» p.u []),surf];ring)
theorem degree_line (hp : Line P) : deg (p.image P) p.D = p.count P := by
  have hd := p.dimension hp.prime (p.line hp)
  rw [hp.size] at hd
  rw [deg,show dim (p.image P) = 0 by omega,List.replicate_zero]
  exact (p.proj hp.prime (p.line hp) (L:=[]) (by simp [ProperList]) hp.size.le).symm
end Pane
end Iris71.Geo
end
end
end

section
set_option autoImplicit false
section
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Atlas71.Multi
open Finset

private theorem scale_exact {ρ : ℚ} (hρ : 0 ≤ ρ) :
    (ρ.den : ℚ) * ρ = (ρ.num.toNat : ℚ) := by
  rw [Rat.den_mul_eq_num,←Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr hρ)]

private theorem scale_le_nat {ρ : ℚ} (hρ : 0 ≤ ρ) {a b : ℕ}
    (h : (a : ℚ) ≤ ρ * (b : ℚ)) : ρ.den * a ≤ ρ.num.toNat * b := by
  have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg ρ.den)
  rw [←mul_assoc,scale_exact hρ] at hh
  exact_mod_cast hh

private theorem scale_price_le {ρ u v : ℚ} (hρ : 0 ≤ ρ)
    (h : (ρ.den : ℚ) * u ≤ (ρ.num.toNat : ℚ) * v) : u ≤ ρ*v := by
  apply (mul_le_mul_iff_right₀ (show (0:ℚ) < ρ.den from Nat.cast_pos.mpr ρ.den_pos)).mp
  rwa [←mul_assoc,scale_exact hρ]

theorem price_normal_scaled {D H ρ : ℚ} {k : ℕ} {q : ℕ → ℚ}
    (hD : 0 < D) (h : (∑ i ∈ range k, q i) + H ≤ ρ*D) :
    (∑ i ∈ range k, 1/88024 * normalized (q i) D) ≤ ρ-H/D := by
  have hs : (∑ i ∈ range k, 1/88024 * normalized (q i) D) = (∑ i ∈ range k, q i) / D := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold normalized
    ring
  rw [hs,le_sub_iff_add_le,←add_div,div_le_iff₀ hD]
  exact h

end Atlas71.Multi
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial
open scoped Classical Pointwise
universe uK
variable {σ ι K : Type uK} [Field K] [Fintype σ]
variable (E : (Fin 3 ⊕ ι) ≃ σ) {A A' : ι → ℕ} {ρ : ℚ} {D w : ℕ}
variable {V : Submodule K (MvPolynomial σ K)}

/-- Enlarge the one-step exponents before comparing with the rational box. -/
theorem enlarge_scaled_bounds (hv : V ≤ boxSpace E K D w A')
    (hj : (D:ℚ)+3 ≤ ρ*88024) (hi : (w:ℚ)+3 ≤ ρ*28896)
    (hs : ∀ i, (A' i:ℚ)+1 ≤ ρ*((A i : ℚ)+1)) :
    (∀ g ∈ enlarge V, (wt (jetF E) g : ℚ) ≤ ρ*88024) ∧
    (∀ g ∈ enlarge V, (wt (idxF E) g : ℚ) ≤ ρ*28896) ∧
    (∀ g ∈ enlarge V, ∀ i, (wt (seedF E i) g : ℚ) ≤ ρ*((A i : ℚ)+1)) := by
  have he : enlarge V ≤ boxSpace E K (D+3) (w+3) (fun i => A' i + 1) :=
    box_enlarge E hv le_rfl le_rfl (fun _ => le_rfl)
  refine ⟨fun g hg => le_trans ?_ hj, fun g hg => le_trans ?_ hi, fun g hg i => le_trans ?_ (hs i)⟩
  · exact_mod_cast ((box_mem E).mp (he hg)).1
  · exact_mod_cast ((box_mem E).mp (he hg)).2.1
  · exact_mod_cast ((box_mem E).mp (he hg)).2.2 i

end Atlas71.Multi
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
universe uK
variable {σ ι K : Type uK} [Field K] [Fintype σ] [Fintype ι]
local notation "R" => MvPolynomial σ K
variable (E : (Fin 3 ⊕ ι) ≃ σ) {A : ι → ℕ} {ρ : ℚ} {f : MvPolynomial σ K}

theorem envelope_power_scaled (hρ : 0 ≤ ρ)
    (hj : (wt (jetF E) f : ℚ) ≤ ρ*88024)
    (hi : (wt (idxF E) f : ℚ) ≤ ρ*28896)
    (hs : ∀ i, (wt (seedF E i) f : ℚ) ≤ ρ*((A i : ℚ)+1)) :
    (envelope E f)^ρ.den ≤ (paddedBox E K A)^ρ.num.toNat := by
  have hj' := scale_le_nat hρ (b:=88024) (a:=wt (jetF E) f) (by simpa using hj)
  have hi' := scale_le_nat hρ (b:=28896) (a:=wt (idxF E) f) (by simpa using hi)
  have hs' (i : ι) : ρ.den * wt (seedF E i) f ≤ ρ.num.toNat * (A i + 1) :=
    scale_le_nat hρ (by simpa only [Nat.cast_add,Nat.cast_one] using hs i)
  change _ ≤ (boxSpace E K 88024 (2*14448) (fun i => A i+1))^ρ.num.toNat
  rw [box_power_eq E (by decide)]
  intro g hg
  exact box_incl E hj' hi' hs' (box_pow E hg)

variable [Infinite K] {n : ℕ}
theorem price_scaled (hdim : dim (⊥ : Ideal R) ≤ n+2) (hρ : 0 ≤ ρ)
    (hj : (wt (jetF E) f : ℚ) ≤ ρ*88024)
    (hi : (wt (idxF E) f : ℚ) ≤ ρ*28896)
    (hs : ∀ i, (wt (seedF E i) f : ℚ) ≤ ρ*((A i : ℚ)+1)) :
    price E (paddedBox E K A) (n+1) f ≤
      ρ * mixed (⊥ : Ideal R) (paddedBox E K A :: List.replicate (n+1) (paddedBox E K A)) := by
  have hb := padded_good E K A
  have he := envelope_good E f
  have hl := ProperList.replicate hb (n+1)
  have hd : dim (⊥ : Ideal R) ≤ (List.replicate (n+1) (paddedBox E K A)).length+1 := by
    simpa using hdim
  have hh := mixed_mono hl hd (he.pow ρ.den) (hb.pow ρ.num.toNat)
    (envelope_power_scaled E hρ hj hi hs)
  rw [mixed_pow hl hd he,mixed_pow hl hd hb] at hh
  exact scale_price_le hρ hh

end Atlas71.Multi
end
end
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 13000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
universe uK
variable {σ ι K : Type uK} [Field K] [Fintype σ] [Fintype ι] [Infinite K]
local notation "R" => MvPolynomial σ K
variable {M : Submodule K (MvPolynomial σ K)}
variable (E : (Fin 3 ⊕ ι) ≃ σ) {A : ι → ℕ} {n : ℕ} {d : ℕ → ℕ} {ρ : ℚ}

/-- Shrinking the input system changes only the budget for common factors.
The index inequality continues to use the ambient padded box. -/
theorem separated_scaled
    (p : Stage (paddedBox E K A) M ⊥ (n+2) d)
    (hM : M ≠ ⊥) (hinc : M ≤ paddedBox E K A)
    (hI : IndexTwo (paddedBox E K A) n)
    (hρ : 0 ≤ ρ)
    (hρj : ∀ g ∈ M, (wt (jetF E) g : ℚ) ≤ ρ*88024)
    (hρi : ∀ g ∈ M, (wt (idxF E) g : ℚ) ≤ ρ*28896)
    (hρs : ∀ g ∈ M, ∀ i, (wt (seedF E i) g : ℚ) ≤ ρ*((A i : ℚ)+1)) :
    ∃ c : R, c ≠ 0 ∧ (∀ g ∈ M, c ∣ g) ∧
      price E (paddedBox E K A) (n+1) c + (d 1:ℚ) ≤ ρ*d 0 ∧
      ∃ S, Removed (discount M c) n S ∧
        (d 0:ℚ)*(fee (paddedBox E K A) S + (d 2:ℚ)) ≤ (d 1:ℚ)^2 := by
  obtain ⟨c,hc,hdiv,hpr⟩ := split_content hM
  let B := paddedBox E K A
  let N := discount M c
  have hN : N ≠ ⊥ := discount_ne hM hdiv
  have hsub : N ≤ B := fun _ hx => divide_box E hc (hinc hx)
  have := p.good.2
  have : Module.Finite K N := Submodule.finiteDimensional_of_le hsub
  have q : Stage B N ⊥ (n+2) d :=
    Stage.initial p.good p.ample hN p.dim_le (p.motion.discounted hc hdiv) p.positive
  obtain ⟨⟨f,hf⟩,ht,hz,hu⟩ := ((general_attain E hN).and
    (general_filtered q.ample q.good q.free)).choose
  have hfree := hpr.free ht.1
  have hstep := hu.rank hz hf
  rw [bot_sup_eq] at hstep
  have hcap := box_sharp E (m:=14448) (D:=88024) (by decide) (fun i => A i+1) ht.1
  refine ⟨c,hc,hdiv,?_,q.second hI (envelope_good E _) ht.2 hcap hf hstep hfree⟩
  have hb := hz.cut_dim q.dim_le
  rw [bot_sup_eq] at hb
  obtain ⟨htd,hval⟩ := (q.advance hfree hb hstep).dim_deg
  have he : price E B (n+1) f = (d 1:ℚ) := by
    rw [deg,htd,mixed] at hval
    rw [price,mixed,hcap.symbol q.ample q.good (envelope_good E _) q.dim_le]
    exact hval
  change price E B (n+1) c + (d 1:ℚ) ≤ _
  rw [← he]
  refine (price_add E B q.good q.dim_le hc ht.1).trans ?_
  obtain ⟨h0,hm⟩ := q.dim_deg
  rw [deg,h0,List.replicate_succ] at hm
  have hcf : c*f ∈ M := hf
  exact (price_scaled E (n:=n) (A:=A) q.dim_le hρ
    (hρj _ hcf) (hρi _ hcf) (hρs _ hcf)).trans_eq (congrArg (ρ * ·) hm)
end Atlas71.Multi
end
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasPart71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry Filter
open scoped Classical
variable {σ k : Type} [Field k] [Fintype σ]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable {I J : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k} {m n : ℕ}
variable {i : σ} {w : σ → ℕ} {a b : ℕ} {g : MvPolynomial σ k} {d : σ →₀ ℕ}
def partAt (i : σ) (a b : ℕ) (f : R) : R :=
  AddMonoidAlgebra.ofCoeff (Finsupp.filter (fun d => d i % b = 0)
    (Finsupp.comapDomain (fun d => d + Finsupp.single i a) f.coeff
      (fun _ _ _ _ h => add_right_cancel h)))
theorem partAt_coeff (i : σ) (a b : ℕ) (f : R) (d : σ →₀ ℕ) :
    (partAt i a b f).coeff d =
      if d i % b = 0 then f.coeff (d+Finsupp.single i a) else 0 := by
  simp only [partAt,AddMonoidAlgebra.coeff_ofCoeff,Finsupp.filter_apply]
  rfl
theorem partAt_add (i : σ) (a b : ℕ) (f g : R) :
    partAt i a b (f+g) = partAt i a b f + partAt i a b g := by
  ext d
  simp only [partAt_coeff,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  split <;> simp
def partLinear (i : σ) (a b : ℕ) : R →ₗ[k] R where
  toFun := partAt i a b
  map_add' := partAt_add i a b
  map_smul' := by
    intro c f
    ext d
    simp only [RingHom.id_apply,partAt_coeff,MvPolynomial.coeff_smul]
    split <;> simp
theorem partAt_zero (i : σ) (a b : ℕ) : partAt i a b (0:R) = 0 :=
  map_zero (partLinear i a b)
theorem partAt_take (hd : d i % b = 0) (a : ℕ) (x : k) :
    partAt i a b (monomial (d + Finsupp.single i a) x) = monomial d x := by
  ext u
  rw [partAt_coeff,coeff_monomial,coeff_monomial]
  simp only [add_left_inj]
  by_cases hu : d = u
  · subst u;simp [hd]
  · simp [hu,Ne.symm hu]
theorem partAt_skip (ha : a < b) (hd : d i % b ≠ a) (x : k) :
    partAt i a b (monomial d x) = 0 := by
  ext u
  rw [partAt_coeff,coeff_monomial,AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply]
  split
  next hu =>
    split
    · next he =>
      subst d
      rw [Finsupp.add_apply,Finsupp.single_eq_same,Nat.add_mod,hu,zero_add,
        Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt ha] at hd
      contradiction
    · rfl
  next => rfl
theorem partAt_mul (ha : a < w i) (f g : R) :
    partAt i a (w i) (spread w k f * g) = spread w k f * partAt i a (w i) g := by
  induction f using MvPolynomial.induction_on' with
  | add f h hf hh => rw [map_add,add_mul,partAt_add,hf,hh,add_mul]
  | monomial u x =>
    rw [spread_monomial]
    induction g using MvPolynomial.induction_on' with
    | add f h hf hh => rw [mul_add,partAt_add,hf,hh,partAt_add,mul_add]
    | monomial d y =>
      have he (v : σ →₀ ℕ) : (grow w u+v) i % w i = v i % w i := by
        rw [Finsupp.add_apply,grow_apply,mul_comm (u i),Nat.mul_add_mod]
      by_cases h : d i % w i = a
      · have hm : Finsupp.single i a ≤ d :=
          Finsupp.single_le_iff.mpr (h.ge.trans (Nat.mod_le _ _))
        let v := d - Finsupp.single i a
        have hv : v i % w i = 0 := by
          have hh : d i - a = w i * (d i / w i) := by
            have := Nat.mod_add_div (d i) (w i);omega
          rw [show v i = d i - a by simp [v],hh,Nat.mul_mod_right]
        conv => lhs;rw [← tsub_add_cancel_of_le hm]
        conv => rhs;rw [← tsub_add_cancel_of_le hm]
        rw [monomial_mul_monomial,← add_assoc,partAt_take ((he v).trans hv),
          partAt_take hv,monomial_mul_monomial]
      rw [monomial_mul_monomial,partAt_skip ha (by rwa [he]),partAt_skip ha h,mul_zero]
theorem partAt_mem (ha : a < w i) (hf : f ∈ I.map (spread w k)) :
    partAt i a (w i) f ∈ I.map (spread w k) := by
  let Q := I.map (spread w k)
  suffices ∀ g, partAt i a (w i) (g*f) ∈ Q by simpa [Q] using this 1
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x,hx,rfl⟩ := hf
    intro g
    rw [mul_comm,partAt_mul ha]
    exact Q.mul_mem_right _ (Ideal.mem_map_of_mem _ hx)
  | zero => intro g;rw [mul_zero,partAt_zero];exact Q.zero_mem
  | add x y _ _ hx hy =>
    intro g
    rw [mul_add,partAt_add];exact Q.add_mem (hx g) (hy g)
  | smul r x _ h =>
    intro g
    rw [smul_eq_mul,← mul_assoc];exact h _
theorem partAt_pow (hf : f ∈ M^(n+a)) : partAt i a b f ∈ M^n := by
  apply (mem_pow_idealOfVars_iff' _ _).mpr
  intro d hd
  rw [partAt_coeff]
  split
  · exact (mem_pow_idealOfVars_iff' _ _).mp hf _ (by rw [map_add,Finsupp.degree_single];omega)
  rfl
theorem partAt_hom (i : σ) (a b n : ℕ) (f : R) :
    partAt i a b (homogeneousComponent (n+a) f) =
      homogeneousComponent n (partAt i a b f) := by
  ext d
  rw [partAt_coeff,coeff_homogeneousComponent,coeff_homogeneousComponent,partAt_coeff,
    map_add,Finsupp.degree_single]
  simp only [add_left_inj]
  split_ifs <;> simp_all
theorem partAt_tangent (ha : a < w i) (hf : f ∈ tangent (I.map (spread w k))) :
    partAt i a (w i) f ∈ tangent (I.map (spread w k)) := by
  intro n
  have h : homogeneousComponent (n+a) f ∈ I.map (spread w k) ⊔ M^(n+a+1) := hf _
  rw [← partAt_hom]
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp h
  rw [← he,partAt_add]
  exact Submodule.add_mem_sup (partAt_mem ha hx) (partAt_pow (by rwa [show n+1+a=n+a+1 by omega]))
end Atlas71.Multi
end
end

/- AtlasCoords71 -/
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry Filter
open scoped Classical
variable {σ k : Type} [Field k] [Finite σ]
local notation "Poly" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable {I J : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k} {m n : ℕ}
open Algebra
open scoped nonZeroDivisors
theorem large_prime (h : I ≠ ⊤) :
    ∃ P : Ideal Poly, P.IsPrime ∧ I ≤ P ∧ dim P = dim I := by
  haveI : Nontrivial (Poly ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr h
  obtain ⟨d,g,hg,hfin⟩ := exists_finite_inj_algHom_of_fg k (Poly ⧸ I)
  have hd : dim I = d := by
    simpa [dim,Nat.card_fin] using
      natDegree_affineHilbertPolynomial_eq_card_of_finite_of_injective g hfin hg
  let U := (MvPolynomial (Fin d) k)⁰.map g
  have hud : Disjoint (↑(⊥ : Ideal (Poly ⧸ I)) : Set (Poly ⧸ I)) ↑U := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨y,hy,rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mp hy ((map_eq_zero_iff g hg).mp hx)
  obtain ⟨Q,hq,_,hQ⟩ := Ideal.exists_le_prime_disjoint ⊥ U hud
  let P := Q.comap (Ideal.Quotient.mkₐ k I)
  have hP : P.IsPrime := hq.comap _
  have he : I ≤ P := fun x hx =>
    show Ideal.Quotient.mk I x ∈ Q from (Ideal.Quotient.eq_zero_iff_mem.mpr hx).symm ▸ Q.zero_mem
  let ψ := (Ideal.Quotient.mkₐ k Q).comp g
  have hψ : Function.Injective ψ := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra hz
    exact Set.disjoint_left.mp hQ (show g x ∈ Q from Ideal.Quotient.eq_zero_iff_mem.mp hx)
      ⟨x,mem_nonZeroDivisors_iff_ne_zero.mpr hz,rfl⟩
  let φ := (Ideal.Quotient.mkₐ k Q).comp (Ideal.Quotient.mkₐ k I)
  have hs : Function.Surjective φ := Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  let ξ := Ideal.Quotient.liftₐ P φ (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  have hξ : Function.Surjective ξ := by
    intro x
    obtain ⟨y,rfl⟩ := hs x
    exact ⟨Ideal.Quotient.mk P y,rfl⟩
  have ht₁ := trdeg_le_of_injective (R:=k) (A:=MvPolynomial (Fin d) k) (A':=(Poly ⧸ I) ⧸ Q) ψ hψ
  have ht₂ := trdeg_le_of_surjective (R:=k) (A:=Poly ⧸ P) (A':=(Poly ⧸ I) ⧸ Q) ξ hξ
  have ht := ht₁.trans ht₂
  rw [quotient_dimension hP] at ht
  exact ⟨P,hP,he,le_antisymm (dim_anti he) (by rw [hd];simpa [Cardinal.mk_fin] using ht)⟩
theorem independent_vars (hp : I.IsPrime) (hn : dim I = n) :
    ∃ v : Fin n → σ, Function.Injective v ∧
      Function.Injective ((Ideal.Quotient.mkₐ k I).comp (rename v)) := by
  let q := Ideal.Quotient.mkₐ k I
  let x : σ → Poly ⧸ I := fun i => q («X» i)
  let U := Algebra.adjoin k (Set.range x)
  have hu : ∀ z : Poly ⧸ I, z ∈ U := by
    intro z
    obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective z
    change q f ∈ U
    induction f using MvPolynomial.induction_on with
    | C a => exact U.algebraMap_mem a
    | add f g hf hg => rw [map_add];exact U.add_mem hf hg
    | mul_X f i hf =>
      rw [map_mul];exact U.mul_mem hf (Algebra.subset_adjoin ⟨i,rfl⟩)
  haveI : Algebra.IsAlgebraic U (Poly ⧸ I) := by
    constructor
    intro z
    exact (show IsIntegral U (algebraMap U (Poly ⧸ I) ⟨z,hu z⟩) from isIntegral_algebraMap).isAlgebraic
  obtain ⟨s,hs,hb⟩ := exists_isTranscendenceBasis_subset (R:=k) (Set.range x)
  have hc := hb.cardinalMk_eq_trdeg
  rw [quotient_dimension hp,hn] at hc
  let e : Fin n ≃ s := Classical.choice (Cardinal.eq.mp (by rw [Cardinal.mk_fin,hc]))
  choose v hv using fun i => show ∃ j, x j = (e i).val from hs (e i).property
  have h : AlgebraicIndependent k (x ∘ v) := by
    rw [show x ∘ v = (fun u : s => u.val) ∘ e by funext i;exact hv i]
    exact hb.1.comp e e.injective
  refine ⟨v,h.injective.of_comp,?_⟩
  have he : q.comp (rename v) = aeval (x ∘ v) := by ext i;simp [x]
  rw [show Ideal.Quotient.mkₐ k I = q from rfl,he]
  exact algebraicIndependent_iff_injective_aeval.mp h
end Atlas71.Multi
end
end

/- AtlasTags71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry Filter
open scoped Classical
variable {σ k : Type} [Field k] [Fintype σ]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable {I J : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k} {m n : ℕ}
variable {i : σ} {w : σ → ℕ} {a b : ℕ} {g : MvPolynomial σ k} {d : σ →₀ ℕ}
variable {v : Fin n → σ} {j : σ}
theorem partAt_extract (hf : i ∉ f.vars) (u a : Fin b) :
    partAt i a b (f * MvPolynomial.X i ^ (u:ℕ)) = if u = a then f else 0 := by
  change partLinear i a b _ = _
  rw [as_sum f,Finset.sum_mul,map_sum]
  by_cases he : u = a
  · subst u
    rw [if_pos rfl]
    refine sum_congr rfl fun d hd => ?_
    rw [← monomial_add_single]
    exact partAt_take (by rw [mem_support_notMem_vars_zero hd hf,Nat.zero_mod]) _ _
  rw [if_neg he]
  refine sum_eq_zero fun d hd => ?_
  rw [← monomial_add_single]
  apply partAt_skip a.isLt
  simp only [Finsupp.add_apply,mem_support_notMem_vars_zero hd hf,zero_add,Finsupp.single_eq_same,
    Nat.mod_eq_of_lt u.isLt]
  exact fun h => he (Fin.ext h)
theorem no_var (h : ∀ t, v t ≠ i) (f : MvPolynomial (Fin n) k) :
    i ∉ (rename v f).vars := by
  intro he
  obtain ⟨t,_,ht⟩ := mem_vars_rename _ _ he
  exact h _ ht
theorem partAt_independent (he : i ≠ j) (hi : ∀ t, v t ≠ i) (hj : ∀ t, v t ≠ j)
    (hq : Function.Injective ((Ideal.Quotient.mkₐ k (tangent (I.map (spread w k)))).comp (rename v)))
    (z : Fin (w i) × Fin (w j) → MvPolynomial (Fin n) k)
    (hz : (∑ u, rename v (z u) * MvPolynomial.X j ^ (u.2:ℕ) * MvPolynomial.X i ^ (u.1:ℕ)) ∈
      tangent (I.map (spread w k))) : ∀ u, z u = 0 := by
  intro a
  have ht := partAt_tangent a.1.isLt hz
  have ht' := partAt_tangent a.2.isLt ht
  change partLinear j a.2 (w j) (partLinear i a.1 (w i) _) ∈ _ at ht'
  rw [map_sum,map_sum] at ht'
  have hf (u : Fin (w i) × Fin (w j)) :
      i ∉ (rename v (z u) * MvPolynomial.X j ^ (u.2:ℕ)).vars := by
    rw [mem_vars_iff_degreeOf_ne_zero,degreeOf_mul_X_pow_of_ne _ he,
      ← mem_vars_iff_degreeOf_ne_zero]
    exact no_var hi _
  have hh (u : Fin (w i) × Fin (w j)) :
      partLinear j a.2 (w j) (partLinear i a.1 (w i)
        (rename v (z u) * MvPolynomial.X j ^ (u.2:ℕ) * MvPolynomial.X i ^ (u.1:ℕ))) =
      if u = a then rename v (z u) else 0 := by
    change partAt j _ _ (partAt i _ _ _) = _
    rw [partAt_extract (hf u)]
    by_cases h : u.1 = a.1
    · rw [if_pos h,partAt_extract (no_var hj _)]
      simp only [Prod.ext_iff,h,true_and]
    rw [if_neg h,partAt_zero,if_neg (fun h' => h (congrArg Prod.fst h'))]
  simp only [hh,sum_ite_eq',mem_univ,ite_true] at ht'
  exact (map_eq_zero_iff _ hq).mp (Ideal.Quotient.eq_zero_iff_mem.mpr ht')
def tagSpace (v : Fin n → σ) (i j : σ) (w : σ → ℕ) (k : Type) [Field k] (m : ℕ) :
    (Fin (w i) × Fin (w j) → restrictTotalDegree (Fin n) k m) →ₗ[k] MvPolynomial σ k where
  toFun z := ∑ u, rename v (z u).val * MvPolynomial.X j ^ (u.2:ℕ) * MvPolynomial.X i ^ (u.1:ℕ)
  map_add' := by
    intro z r
    simp only [Pi.add_apply,Submodule.coe_add,map_add,add_mul,sum_add_distrib]
  map_smul' := by
    intro c z
    simp only [Pi.smul_apply,SetLike.val_smul,map_smul,smul_mul_assoc,Finset.smul_sum,RingHom.id_apply]
theorem tag_rank (he : i ≠ j) (hi : ∀ t, v t ≠ i) (hj : ∀ t, v t ≠ j)
    (hq : Function.Injective ((Ideal.Quotient.mkₐ k (tangent (I.map (spread w k)))).comp (rename v)))
    (m : ℕ) :
    w i * w j * affineHilbertFunction (⊥ : Ideal (MvPolynomial (Fin n) k)) m ≤
      affineHilbertFunction (tangent (I.map (spread w k))) (m+(w i+w j)) := by
  let J := tangent (I.map (spread w k))
  let F := (Ideal.Quotient.mkₐ k J).toLinearMap.comp (tagSpace v i j w k m)
  have ht : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro z hz
    have hh := partAt_independent he hi hj hq (fun u => (z u).val)
      (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    exact funext fun u => Subtype.ext (hh u)
  have hl : LinearMap.range F ≤ quotientDegreeLE J (m+(w i+w j)) := by
    rintro _ ⟨z,rfl⟩
    apply mk_mem_quotientDegreeLE
    apply totalDegree_finsetSum_le
    intro u _
    refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add (totalDegree_mul _ _) le_rfl).trans ?_
    rw [totalDegree_X_pow,totalDegree_X_pow]
    have h0 := (z u).property
    rw [mem_restrictTotalDegree] at h0
    have hh := (totalDegree_rename_le v (z u).val).trans h0
    omega
  have hh := Submodule.finrank_mono hl
  rw [LinearMap.finrank_range_of_inj ht,Module.finrank_pi_fintype,sum_const,card_univ,smul_eq_mul,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin] at hh
  refine (Nat.mul_le_mul_left _ ?_).trans hh
  exact Submodule.finrank_map_le _ _
end Atlas71.Multi
end
end

/- AtlasTagCost71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry Filter
open scoped Classical
variable {σ k : Type} [Field k] [Fintype σ]
local notation "R" => MvPolynomial σ k
local notation "M" => idealOfVars σ k
variable {I J : Ideal (MvPolynomial σ k)} {f : MvPolynomial σ k} {m n : ℕ}
variable {i : σ} {w : σ → ℕ} {a b : ℕ} {g : MvPolynomial σ k} {d : σ →₀ ℕ}
variable {v : Fin n → σ} {j : σ}
theorem lower_cost (I : Ideal R) (hI : dim I ≤ n) (a b : ℕ)
    (h : ∀ m, b * affineHilbertFunction (⊥ : Ideal (MvPolynomial (Fin n) k)) m ≤
      affineHilbertFunction I (m+a)) : (b:ℚ) ≤ cost I n := by
  let J := (⊥ : Ideal (MvPolynomial (Fin n) k))
  let P := Polynomial.C (b:ℚ) * affineHilbertPolynomial J
  let Q := Polynomial.taylor (a:ℚ) (affineHilbertPolynomial I)
  have hj : dim J = n := (dim_zero_ideal _ _).trans (Fintype.card_fin _)
  have hp : P.natDegree ≤ n := (Polynomial.natDegree_C_mul_le _ _).trans hj.le
  have hq : Q.natDegree ≤ n := by unfold Q;rw [Polynomial.natDegree_taylor];exact hI
  have ht : ∀ᶠ m : ℕ in atTop, P.eval (m:ℚ) ≤ Q.eval (m:ℚ) := by
    obtain ⟨s,hs⟩ := eventually_atTop.mp (eventually_eval_affineHilbertPolynomial I)
    filter_upwards [eventually_eval_affineHilbertPolynomial J,eventually_ge_atTop s] with m hm hn
    unfold P Q
    rw [Polynomial.eval_mul,Polynomial.eval_C,hm,Polynomial.taylor_eval,← Nat.cast_add,hs _ (by omega)]
    exact_mod_cast h m
  have hc := Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hp hq ht
  unfold P Q at hc
  rw [Polynomial.coeff_taylor_of_natDegree_le _ hI, Polynomial.coeff_C_mul] at hc
  have he : cost J n = 1 := by
    have hh := cost_at_dim J
    rw [hj] at hh
    exact hh.trans affineDegree_bot
  have hh := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℚ) n.factorial)
  rw [mul_left_comm] at hh
  unfold cost at he ⊢
  rwa [he,mul_one] at hh
theorem tag_cost (he : i ≠ j) (hi : ∀ t, v t ≠ i) (hj : ∀ t, v t ≠ j)
    (hd : dim (tangent (I.map (spread w k))) = n)
    (hq : Function.Injective ((Ideal.Quotient.mkₐ k (tangent (I.map (spread w k)))).comp (rename v))) :
    ((w i*w j:ℕ):ℚ) ≤ localCost (I.map (spread w k)) n :=
  lower_cost _ hd.le _ _ (tag_rank he hi hj hq)
end Atlas71.Multi
end
end

/- AtlasMissing71 -/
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
variable  {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable {i j : σ}
variable {v : Fin n → σ}
omit [Fintype σ] in
theorem branch_vars (δ : A →ₐ[K] L) (w : σ → ℕ) (v : Fin n → σ)
    (f : MvPolynomial (Fin n) K) :
    branch δ w (rename v f) =
      rename v (branch (δ.comp (rename v)) (w ∘ v) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [rename_C,branch_C,branch_C,rename_C]
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | mul_X f i hf =>
    rw [map_mul,map_mul,hf,rename_X,branch_X,map_mul,map_mul,branch_X,map_add,map_pow,
      rename_C,rename_X,AlgHom.comp_apply,rename_X];rfl
theorem branch_lead (δ : A →ₐ[K] L) (hw : ∀ i, 0 < w i) (hf : f ≠ 0) (hi : f ∈ I) :
    ∃ a : ℕ, homogeneousComponent a (branch δ w f) ∈ tangent (I.map (branch δ w)) ∧
      homogeneousComponent a (branch δ w f) ≠ 0 := by
  let d := orderAt δ w f
  have he := (branch_cost (δ:=δ) (t:=d) hw hf).mpr le_rfl
  rw [thick_at_zero] at he
  have hx := symbol_lift he
  refine ⟨d,front_symbol ?_,?_⟩
  · have hy := (I.map (branch δ w) ⊔ idealOfVars σ L ^ (d+1)).sub_mem
      (Ideal.mem_sup_left (Ideal.mem_map_of_mem (branch δ w) hi)) (Ideal.mem_sup_right hx)
    simpa using hy
  · intro h
    rw [h,sub_zero,← thick_at_zero,branch_cost hw hf] at hx
    exact (Nat.not_succ_le_self d) hx
theorem branch_indep (hw : ∀ i, 0 < w i) (hv : Function.Injective v)
    (h : Function.Injective ((Ideal.Quotient.mkₐ L (tangent (I.map (branch δ w)))).comp (rename v))) :
    Function.Injective ((Ideal.Quotient.mkₐ K I).comp (rename v)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro g hg
  have hh : rename v g ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hg
  by_contra hn
  obtain ⟨a,ha,hn'⟩ := branch_lead δ hw ((map_ne_zero_iff _ (rename_injective v hv)).mpr hn) hh
  rw [branch_vars,← rename_homogeneousComponent] at ha hn'
  have hz := (injective_iff_map_eq_zero _).mp h _ (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  exact hn' (by rw [hz,map_zero])
def NormalFloor (I : Ideal A) (w : σ → ℕ) (n b : ℕ) :=
  ∀ v : Fin n → σ, Function.Injective v →
    Function.Injective ((Ideal.Quotient.mkₐ K I).comp (rename v)) →
      ∃ i j, i ≠ j ∧ (∀ a, v a ≠ i) ∧ (∀ a, v a ≠ j) ∧ b ≤ w i * w j
theorem NormalFloor.bound [IsAlgClosed K] (hw : ∀ i, 0 < w i) (hp : I.IsPrime)
    (hi : I ≤ RingHom.ker δ) (hd : dim I = n) (hn : 0 < n)
    (hs : dim (tangent (I.map (branch δ w))) ≤ n) (h : NormalFloor I w n b) :
    (b:ℚ) ≤ localCost (I.map (branch δ w)) n := by
  have he := le_antisymm hs (hd.ge.trans (weighted_dim hw hp hi))
  have ht : tangent (I.map (branch δ w)) ≠ ⊤ := by
    intro hx
    rw [hx,dim,affineHilbertPolynomial_top,Polynomial.natDegree_zero] at he
    omega
  obtain ⟨P,hp',hP,hk⟩ := large_prime ht
  obtain ⟨v,hv,hq⟩ := independent_vars hp' (hk.trans he)
  have hv' : Function.Injective ((Ideal.Quotient.mkₐ L (tangent (I.map (branch δ w)))).comp
      (rename v)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro g hg
    exact (injective_iff_map_eq_zero _).mp hq g (Ideal.Quotient.eq_zero_iff_mem.mpr
      (hP (Ideal.Quotient.eq_zero_iff_mem.mp hg)))
  obtain ⟨i,j,hij,hi',hj',he'⟩ := h v hv (branch_indep hw hv hv')
  rw [weighted_image] at he hv' ⊢
  exact (Nat.cast_le.mpr he').trans (tag_cost hij hi' hj' he hv')
theorem fresh_slot (v : Fin n → σ) (hn : n < Fintype.card σ) :
    ∃ i, ∀ a, v a ≠ i := by
  by_contra! h
  exact hn.not_ge (by simpa using Fintype.card_le_of_surjective v h)
theorem fresh_second (v : Fin n → σ) (hn : n + 2 ≤ Fintype.card σ) (i : σ) :
    ∃ j, i ≠ j ∧ ∀ a, v a ≠ j := by
  obtain ⟨j,hj⟩ := fresh_slot (Fin.cons i v) (by omega)
  exact ⟨j,by simpa using hj 0,fun a => by simpa using hj a.succ⟩
theorem NormalFloor.base (I : Ideal A) (hw : ∀ j, c ≤ w j)
    (hn : n + 2 ≤ Fintype.card σ) : NormalFloor I w n (c*c) := by
  intro v _ _
  obtain ⟨i,hi⟩ := fresh_slot v (by omega)
  obtain ⟨j,hij,hj⟩ := fresh_second v hn i
  exact ⟨i,j,hij,hi,hj,Nat.mul_le_mul (hw i) (hw j)⟩
theorem NormalFloor.relation (hw : ∀ j, c ≤ w j)
    (hn : n + 2 ≤ Fintype.card σ) {l : Type} {s : l → σ}
    (hs : Function.Injective s) (hh : ∀ i, b ≤ w (s i))
    (hr : I.comap (rename s : MvPolynomial l K →ₐ[K] A) ≠ ⊥) :
    NormalFloor I w n (b*c) := by
  intro v _ hv
  have ht : ∃ t, ∀ a, v a ≠ s t := by
    by_contra! h
    choose y hy using h
    have he : v ∘ y = s := funext hy
    obtain ⟨f,hf,h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr
    have h₁ : rename v (rename y f) ∈ I := by rw [rename_rename,he];exact hf
    have h₂ := (injective_iff_map_eq_zero _).mp hv _ (Ideal.Quotient.eq_zero_iff_mem.mpr h₁)
    have hy' : Function.Injective y := Function.Injective.of_comp
      (show Function.Injective (v ∘ y) from he.symm ▸ hs)
    exact h₀ ((injective_iff_map_eq_zero _).mp (rename_injective y hy') f h₂)
  obtain ⟨t,ht⟩ := ht
  obtain ⟨j,hij,hj⟩ := fresh_second v hn (s t)
  exact ⟨s t,j,hij,ht,hj,Nat.mul_le_mul (hh t) (hw j)⟩
end Atlas71.Multi
end
end

/- AtlasLedger71 -/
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
def Accounts (Q : Probe N π J n b) (r : ℕ) :=
  ∀ P : Ideal B, P.IsPrime → P ≤ J → dim (P.comap π) = dim P + r → 0 < dim P + r →
    ∀ a, NormalFloor (P.comap π) N.w (dim P + r) a → (a:ℚ) ≤ Q.T.mass (dim P) P
theorem get_exact_probe [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (hπ : Restriction π) (hj : J.IsPrime) (ha : N.Valid p)
    (hs : letI := hj.comap π; Solves (geomPoint (J.comap π)) N.w u)
    (hb : ∀ i ∈ u, N.w i ≤ c) (hd : dim (J.comap π) ≤ u.card)
    (hn : dim J+r = dim (J.comap π)) (hn' : Fintype.card σ = n+r)
    (hm : normalProduct N.w u * c ^ (u.card - dim (J.comap π)) ≤ b) :
    ∃ Q : Probe N π J n b, Accounts Q r := by
  letI := hj.comap π
  let δ := geomPoint (J.comap π)
  have he : RingHom.ker δ = J.comap π := ker_geomPoint _
  have hc := hπ.chart N.bound hj he
  obtain ⟨v,hv,hvd,hvb⟩ := Solves.complete p hs N.bound hb (by rw [ker_geomPoint];exact hd)
  have hu := hv.limit N.bound
  rw [ker_geomPoint] at hvd hvb
  rw [ker_geomPoint,hvd,← hn] at hu
  obtain ⟨h₁,h₂⟩ := local_cmp _ hu
  have hx : dim (tangent (chartIdeal π.toRingHom (branch δ N.w) J)) ≤ dim J+r := h₁
  letI := through_char K (FractionRing (A ⧸ J.comap π)) p
  refine ⟨⟨hc.test hj r hx,rfl,test_initial hc hj hx hπ.1 hn',?_,?_,?_,?_,?_⟩,?_⟩
  · rw [test_formula]; exact h₂.trans (Nat.cast_le.mpr (hvb.trans hm))
  · intro f hf
    rw [van_eq N (hj.comap π)]
    exact chart_direct π.toRingHom ((branch_cost N.bound hf).mpr le_rfl)
  · intro x t h ht
    exact chart_above hc hj h ht
  · intro t ht x hx'
    have hh := N.branch_hull hc ha ht (Ideal.subset_span hx')
    rw [he] at hh
    exact hh
  · intro t ht x y f he' hf g hg
    rw [van_eq N (hj.comap π)]
    have hh := N.branch_discount hπ hc ha ht hf he' (Ideal.subset_span hg)
    rw [he] at hh
    exact hh
  · intro P hp h' hd' hh a ha
    have hs' : dim (tangent (chartIdeal π.toRingHom (branch δ N.w) P)) ≤ dim P+r :=
      (hc.test hj r hx).dimension P
    exact NormalFloor.bound (δ:=δ) N.bound (hp.comap π) (by rw [he];exact Ideal.comap_mono h')
      hd' hh hs' ha
end Atlas71.Multi
end
end

/- AtlasWeigh71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Atlas71.Physical
open Atlas71.Multi Koala73.Geometry MvPolynomial Finset
open Iris71.Geo
open scoped Classical
variable {h a b G C n r d l : ℕ} {N : Net Ω (Fin 5)} {P : Ideal R}
variable {τ F : Type} [Field F] [Algebra Ω F] [Finite τ]
variable {π : R →ₐ[Ω] MvPolynomial τ F} {J : Ideal (MvPolynomial τ F)}
variable {axis : Bool}
structure Weigh (N : Net Ω (Fin 5)) (G C : ℕ) : Prop where
  valid : N.Valid p7000
  high : ∀ i, N.w i ≤ G
  low : ∀ i, C ≤ N.w i
  jet : ∀ j, N.w (xSlot slots j) = G
  first : N.w 3 = C
  second : N.w 4 = C
theorem Scale.weigh (s : Scale h a b) (g w t) :
    Weigh (s.net g w t) (3*h*a) (3*h*b) := by
  refine ⟨s.valid,?_,s.le,?_,rfl,rfl⟩
  · intro i
    change weights h a b i ≤ _
    fin_cases i <;> simp [weights,loadWeights] <;> exact Nat.mul_le_mul_left _ s.heavy.le
  · intro i; fin_cases i <;> rfl
def normal2 (axis : Bool) (G C : ℕ) := if axis then C*C else G*C
theorem Weigh.pos (q : Weigh N G C) : 0 < C := q.first ▸ N.bound 3
theorem Weigh.floor (q : Weigh N G C) (hp : Parent P axis) :
    NormalFloor P N.w 3 (normal2 axis G C) := by
  cases axis with
  | true => exact NormalFloor.base _ q.low (by decide)
  | false =>
    apply NormalFloor.relation (s:=xSlot slots) q.low (by decide)
      (fun _ _ h => Sum.inl.inj (slots.injective h)) (fun i => (q.jet i).ge)
    intro he
    have hj : dim (jetIdeal P) = 2 := hp.jets
    rw [jetIdeal,he,dim_zero_ideal,Fintype.card_fin] at hj
    omega
section
variable {σ K L : Type} [Field K] [Field L] [Algebra K L] [Fintype σ] [deq : DecidableEq σ]
variable {i j : σ} {w : σ → ℕ} {u : Finset σ}
variable {f g : MvPolynomial σ K} {δ : MvPolynomial σ K →ₐ[K] L}
theorem exp_erase (w : σ → ℕ) (hi : i ∈ u) :
    normalProduct w (u.erase i) = normalProduct w u * w i := by
  have he : deq = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  rw [he];exact normalProduct_erase w hi
theorem exp_one (hw : ∀ i, 0 < w i)
    (hf : f ∈ RingHom.ker δ) (h₁ : pderiv i f ∉ RingHom.ker δ) :
    Solves δ w (univ.erase i) := by
  have he : deq = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  rw [he];exact solves_one hw hf h₁
theorem exp_two (hw : ∀ i, 0 < w i) (hf : f ∈ RingHom.ker δ) (hg : g ∈ RingHom.ker δ)
    (hne : i ≠ j) (hdet : pderiv i f * pderiv j g - pderiv j f * pderiv i g ∉ RingHom.ker δ) :
    Solves δ w ((univ.erase i).erase j) := by
  have he : deq = (fun _ _ => Classical.propDecidable _) := Subsingleton.elim _ _
  rw [he];exact solves_two hw hf hg hne hdet
end
def jetPlaces : Finset (Fin 5) := (univ.erase 3).erase 4
theorem Weigh.solves (q : Weigh N G C) (hp : P.IsPrime) (h : TwoLight P) :
    letI := hp; Solves (geomPoint P) N.w jetPlaces := by
  let := hp
  obtain ⟨f,hf,g,hg,hfg⟩ := h
  exact exp_two (δ:=geomPoint P) (i:=3) (j:=4) (f:=f) (g:=g) N.bound (by rw [ker_geomPoint];exact hf)
    (by rw [ker_geomPoint];exact hg) (by norm_num) (by rw [ker_geomPoint];exact hfg)
theorem Weigh.outside (q : Weigh N G C) : ∀ k ∉ jetPlaces, N.w k ≤ C := by
  intro k hk
  fin_cases k <;> first | exact q.first.le | exact q.second.le | exact False.elim (hk (by simp [jetPlaces]))
theorem Weigh.two (q : Weigh N G C) (hπ : Restriction π) (hj : J.IsPrime)
    (h : TwoLight (J.comap π)) (hd : dim (J.comap π) ≤ 3)
    (hn : dim J+r = dim (J.comap π)) (hn' : 5 = n+r) :
    ∃ Q : Probe N π J n (C*C*G^(3-dim (J.comap π))), Accounts Q r := by
  have hc : jetPlaces.card = 3 := by simp [jetPlaces]
  apply get_exact_probe hπ hj q.valid (q.solves (hj.comap π) h) (fun i _ => q.high i)
    (hd.trans hc.ge) hn ((Fintype.card_fin _).trans hn')
  rw [hc,jetPlaces]
  erw [exp_erase N.w (show (4:Fin 5) ∈ univ.erase 3 by simp),
    exp_erase N.w (mem_univ (3:Fin 5))]
  rw [q.first,q.second,show normalProduct N.w univ = 1 by simp [normalProduct],one_mul]
theorem Weigh.one (q : Weigh N G C) (hπ : Restriction π) (hj : J.IsPrime)
    (h : OneLight (J.comap π)) (hd : dim (J.comap π) = 3)
    (hn : dim J+r = dim (J.comap π)) (hn' : 5 = n+r) :
    ∃ Q : Probe N π J n (G*C), Accounts Q r := by
  obtain ⟨f,hf,hg⟩ := h
  obtain ⟨i,hi,hw⟩ : ∃ i, pderiv i f ∉ J.comap π ∧ N.w i = C := by
    rcases hg with ht|ht
    · exact ⟨3,ht,q.first⟩
    · exact ⟨4,ht,q.second⟩
  have he : (univ.erase i).card = 4 := by simp
  refine get_exact_probe (u:=univ.erase i) hπ hj q.valid ?_ (fun j _ => q.high j)
    (by omega) hn ((Fintype.card_fin _).trans hn') ?_
  · let := hj.comap π
    apply exp_one (f:=f) N.bound
    · rwa [ker_geomPoint]
    · rwa [ker_geomPoint]
  · erw [exp_erase N.w (mem_univ i)]
    rw [he,hd,hw,show normalProduct N.w univ = 1 by simp [normalProduct],one_mul,
      show 4-3=1 by decide,pow_one,mul_comm]
theorem Weigh.parent (q : Weigh N G C) (hπ : Restriction π)
    (hj : J.IsPrime) (hp : Parent (J.comap π) axis)
    (hn : dim J+r = dim (J.comap π)) (hn' : 5 = n+r) :
    ∃ Q : Probe N π J n (normal2 axis G C), Accounts Q r := by
  cases axis with
  | false => exact q.one hπ hj hp.light hp.size hn hn'
  | true =>
    have hu := q.two hπ hj hp.light hp.size.le hn hn'
    rw [hp.size,Nat.sub_self,pow_zero,mul_one] at hu
    exact hu
end Atlas71.Physical
end
end

/- AtlasIsle71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial σ L
variable {w : σ → ℕ} {s t n b p q : ℕ} {x : σ → K}
variable {f g : MvPolynomial σ K} {d a : σ →₀ ℕ}
variable {I : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
variable {u v : Finset σ} {i : σ}
def stays (u : Finset σ) (q : ℕ) (d : σ →₀ ℕ) := ∀ i ∈ u, q ∣ d i
def isle (u : Finset σ) (q : ℕ) : A →ₗ[K] A where
  toFun f := AddMonoidAlgebra.ofCoeff (Finsupp.filter (stays u q) f.coeff)
  map_add' f g := by
    ext d
    simp only [Finsupp.filter_apply,
      AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
    split <;> simp
  map_smul' c f := by
    ext d
    simp only [RingHom.id_apply,Finsupp.filter_apply,
      AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply]
    split <;> simp
theorem isle_coeff (u : Finset σ) (q : ℕ) (f : A) (d : σ →₀ ℕ) :
    (isle u q f).coeff d = if stays u q d then f.coeff d else 0 := by
  simp [isle,Finsupp.filter_apply]
theorem isle_monomial (u : Finset σ) (q : ℕ) (d : σ →₀ ℕ) (c : K) :
    isle u q (monomial d c) = if stays u q d then monomial d c else 0 := by
  ext a
  rw [isle_coeff]
  by_cases h : d = a
  · subst a;split <;> simp
  · split_ifs <;> simp [coeff_monomial,h]
theorem isle_fix (h : ∀ d ∈ f.support, stays u q d) : isle u q f = f := by
  ext d;rw [isle_coeff]
  split
  · rfl
  next hd => exact (not_ne_iff.mp (mt mem_support_iff.mpr (mt (h d) hd))).symm
theorem isle_mem (h : d ∈ (isle u q f).support) : d ∈ f.support ∧ stays u q d := by
  rw [mem_support_iff,isle_coeff] at h
  split at h
  next hy => exact ⟨mem_support_iff.mpr h,hy⟩
  contradiction
theorem isle_sub (h : v ⊆ u) (hd : b ∣ q) (f : A) :
    isle u q (isle v b f) = isle u q f := by
  ext d;rw [isle_coeff,isle_coeff,isle_coeff]
  by_cases he : stays u q d
  · have hh : stays v b d := fun j hj => hd.trans (he _ (h hj))
    simp [he,hh]
  simp [he]
theorem isle_swap (u v : Finset σ) (q b : ℕ) (f : A) :
    isle u q (isle v b f) = isle v b (isle u q f) := by
  ext d;simp only [isle_coeff];split_ifs <;> rfl
theorem isle_join (u v : Finset σ) (q : ℕ) (f : A) :
    isle (u ∪ v) q f = isle u q (isle v q f) := by
  ext d;simp only [isle_coeff]
  have he : stays (u ∪ v) q d ↔ stays u q d ∧ stays v q d := by simp [stays];grind
  rw [he];split_ifs <;> tauto
omit [Algebra K L] in
theorem isle_map (φ : K →+* L) (u : Finset σ) (q : ℕ) (f : A) :
    isle u q (MvPolynomial.map φ f) = MvPolynomial.map φ (isle u q f) := by
  ext d;rw [isle_coeff,coeff_map,coeff_map,isle_coeff]
  split <;> simp
theorem isle_mul (h : stays u q a) (c : K) (f : A) :
    isle u q (monomial a c * f) = monomial a c * isle u q f := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [mul_add,map_add,hf,hg,map_add,mul_add]
  | monomial d y =>
    have he : stays u q (a+d) ↔ stays u q d := by
      simp only [stays,Finsupp.add_apply]
      exact forall_congr' fun j => forall_congr' fun hj => ⟨fun ho => by simpa using Nat.dvd_sub ho (h _ hj),fun ho => Nat.dvd_add (h _ hj) ho⟩
    rw [monomial_mul_monomial,isle_monomial,isle_monomial,he]
    split <;> simp [monomial_mul_monomial]
theorem isle_C (u : Finset σ) (q : ℕ) (c : K) (f : A) :
    isle u q (C c * f) = C c * isle u q f := isle_mul (a:=0) (by simp [stays]) c f
theorem isle_pow (hp : 0 < p) [Fact p.Prime] [CharP K p]
    (u : Finset σ) (q : ℕ) (f : A) :
    isle u (p*q) (f^p) = (isle u q f)^p := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => rw [add_pow_char,map_add,hf,hg,map_add,add_pow_char]
  | monomial d c =>
    have he : stays u (p*q) (p • d) ↔ stays u q d := by
      simp [stays,Finsupp.smul_apply,smul_eq_mul,mul_dvd_mul_iff_left hp.ne']
    rw [monomial_pow,isle_monomial,isle_monomial,he]
    split <;> simp [monomial_pow,zero_pow hp.ne']
end Atlas71.Multi
end
end

/- AtlasReturn71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial σ L
variable {w : σ → ℕ} {s t n b p q : ℕ} {x : σ → K}
variable {f g : MvPolynomial σ K} {d a : σ →₀ ℕ}
variable {I : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
variable {u v : Finset σ} {i : σ}
theorem isle_step (h : stays u q (Finsupp.single i b)) (f : A) :
    isle u q («X» i ^ b * f) = «X» i ^ b * isle u q f := by
  rw [ X_pow_eq_monomial,isle_mul h]
theorem isle_upper [Fact p.Prime] [CharP K p]
    (x : σ → K) (u : Finset σ) (n : ℕ) (i : σ) (f : A) :
    let b := if i ∈ u then p^n else 1
    isle u (p^n) ((around (-x) («X» i))^b * f) = (around (-x) («X» i))^b * isle u (p^n) f := by
  simp only [around,aeval_X,Pi.neg_apply]
  split
  next h =>
    have hs : stays u (p^n) (Finsupp.single i (p^n)) := by
      intro j _
      by_cases hh : i = j
      · subst j;simp
      simp [hh]
    rw [add_pow_char_pow,← map_pow,add_mul,map_add,isle_C,isle_step hs,add_mul]
  next h =>
    have hs : stays u (p^n) (Finsupp.single i 1) := by
      intro j hj
      have hh : i ≠ j := by rintro rfl; contradiction
      simp [hh]
    have he := isle_step hs f
    rw [pow_one] at he
    rw [pow_one,add_mul,map_add,isle_C,he,add_mul]
theorem isle_upper_mono [Fact p.Prime] [CharP K p] (x : σ → K) (c : K)
    (hi : (if i ∈ u then p^n else 1) ≤ d i) :
    aeval x (isle u (p^n) (around (-x) (monomial d c))) = 0 := by
  let b := if i ∈ u then p^n else 1
  have hp : 0 < b := by
    dsimp [b];split;exact pow_pos (Fact.out : Nat.Prime p).pos _;exact Nat.zero_lt_one
  have hd : Finsupp.single i b ≤ d := Finsupp.single_le_iff.mpr hi
  have he : monomial d c = «X» i^b*monomial (d - Finsupp.single i b) c := by
    rw [ X_pow_eq_monomial,monomial_mul_monomial,add_tsub_cancel_of_le hd,one_mul]
  rw [he,map_mul,map_pow,isle_upper x u n i,map_mul,map_pow]
  have hv : aeval x (around (-x) («X» i)) = 0 := by simp [around]
  rw [hv,zero_pow hp.ne',zero_mul]
variable [Fintype σ]
theorem breaks_bound (h : (q-1) * ∑ i ∈ v, w i < Finsupp.weight w d) :
    ∃ i, (if i ∈ v then q else 1) ≤ d i := by
  by_contra! hn
  rw [Finsupp.weight_apply,Finsupp.sum_fintype d _ (by simp)] at h
  apply h.not_ge
  rw [Finset.mul_sum]
  calc
    _ = ∑ j ∈ v, d j * w j := by
      symm
      apply sum_subset (subset_univ _)
      intro i _ hi
      have hu := hn i
      simp [hi] at hu
      simp [hu]
    _ ≤ _ := sum_le_sum fun i hi => Nat.mul_le_mul_right _ (by have := hn i;rw [ite_eq_left hi] at this;omega)
theorem WOrd.isle_zero [Fact p.Prime] [CharP K p] (h : WOrd w x f t)
    (hl : (p^n-1) * ∑ i ∈ v, w i < t) :
    aeval x (isle v (p^n) f) = 0 := by
  have he : around (-x) (around x f) = f := by simpa using around_around (-x) f
  rw [← he]
  rw [as_sum (around x f),map_sum,map_sum,map_sum]
  apply sum_eq_zero
  intro d hd
  obtain ⟨i,hi⟩ := breaks_bound (hl.trans_le (h d hd))
  exact isle_upper_mono x _ hi
theorem isle_high [Fact p.Prime] [CharP K p]
    (h : WOrd w (atImage δ) (original L f) t)
    (hl : (p^n-1) * ∑ i ∈ v, w i < t) :
    isle v (p^n) f ∈ RingHom.ker δ := by
  let : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hh := WOrd.isle_zero h hl
  unfold original at hh
  rw [isle_map] at hh
  exact (image_eval δ _).symm.trans hh
end Atlas71.Multi
end
end

/- AtlasScrub71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial σ L
variable {w : σ → ℕ} {s t n b p q : ℕ} {x : σ → K}
variable {f g : MvPolynomial σ K} {d a : σ →₀ ℕ}
variable {I : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
variable {u v : Finset σ} {i : σ}
def scrub (i : σ) (f : A) : ℕ → A
| 0 => f
| n+1 => MvPolynomial.X i * pderiv i (scrub i f n)
theorem scrub_coeff (i : σ) (f : A) (n : ℕ) (d : σ →₀ ℕ) :
    (scrub i f n).coeff d = f.coeff d * (d i : K)^n := by
  induction n with
  | zero => simp [scrub]
  | succ n ih => rw [scrub,x_partial,ih,pow_succ,mul_assoc]
theorem scrub_keep (h : ∀ d ∈ f.support, stays v p d) (i : σ) (n : ℕ) :
    ∀ d ∈ (scrub i f n).support, stays v p d := by
  intro d hd
  rw [mem_support_iff,scrub_coeff] at hd
  exact h _ (mem_support_iff.mpr (left_ne_zero_of_mul hd))
theorem scrub_isle [Fact p.Prime] [CharP K p] (i : σ) (f : A) :
    isle {i} p f = f - scrub i f (p-1) := by
  ext d
  rw [isle_coeff,coeff_sub,scrub_coeff]
  simp only [stays,mem_singleton,forall_eq]
  have hp := (Fact.out : Nat.Prime p)
  split
  next h =>
    rw [(CharP.cast_eq_zero_iff K p _).mpr h,zero_pow (show p-1 ≠ 0 by have := hp.one_lt;omega),mul_zero,sub_zero]
  next h =>
    have hc := mt (CharP.cast_eq_zero_iff K p _).mp h
    have he : (d i : K)^(p-1) = 1 := by
      apply mul_right_cancel₀ hc
      rw [← pow_succ,Nat.sub_add_cancel hp.pos,one_mul,← frobenius_def,map_natCast]
    rw [he,mul_one,sub_self]
theorem stays_diff [CharP K p] (h : ∀ d ∈ f.support, stays v p d) (hi : i ∈ v) :
    pderiv i f = 0 := by
  have he : MvPolynomial.X i * pderiv i f = 0 := by
    ext d
    rw [x_partial]
    by_cases hd : d ∈ f.support
    · simp [(CharP.cast_eq_zero_iff K p _).mpr (h d hd i hi)]
    simp [not_ne_iff.mp (mt mem_support_iff.mpr hd)]
  exact (mul_eq_zero.mp he).resolve_left (X_ne_zero _)
variable [Fintype σ] [IsAlgClosed K]
variable [Fact p.Prime] [CharP K p]
omit [Fact p.Prime] in
theorem Solves.scrub_mem (hw : ∀ j, 0 < w j) (h : Solves δ w u)
    (hd : u.card = dim (RingHom.ker δ)) (hf : f ∈ RingHom.ker δ)
    (hs : ∀ d ∈ f.support, stays uᶜ p d) (i : σ) (n : ℕ) :
    scrub i f n ∈ RingHom.ker δ := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    exact Ideal.mul_mem_left _ _ (h.rigid hw hd ih
      (fun j hj => by rw [stays_diff (scrub_keep hs i n) (mem_compl.mpr hj)];exact Ideal.zero_mem _) i)
theorem Solves.isle_mem (hw : ∀ j, 0 < w j) (h : Solves δ w u)
    (hd : u.card = dim (RingHom.ker δ)) (hf : f ∈ RingHom.ker δ)
    (hs : ∀ d ∈ f.support, stays uᶜ p d) (v : Finset σ) :
    isle v p f ∈ RingHom.ker δ := by
  induction v using Finset.induction_on with
  | empty =>
    rw [isle_fix (by simp [stays])]
    exact hf
  | @insert i v hi ih =>
    rw [← singleton_union,isle_join,scrub_isle]
    exact Ideal.sub_mem _ ih (h.scrub_mem hw hd ih
      (fun d hd => hs d (Atlas71.Multi.isle_mem hd).1) i (p-1) (p:=p))
theorem Solves.isle_all (hw : ∀ j, 0 < w j) (h : Solves δ w u)
    (hd : u.card = dim (RingHom.ker δ)) (hf : isle uᶜ (p^n) f ∈ RingHom.ker δ) :
    isle univ (p^n) f ∈ RingHom.ker δ := by
  induction n generalizing f with
  | zero =>
    rw [pow_zero,isle_fix (by simp [stays])] at hf ⊢
    exact hf
  | succ n ih =>
    rw [pow_succ'] at hf ⊢
    let g := isle univ p (isle uᶜ (p*p^n) f)
    have hs : ∀ d ∈ (isle uᶜ (p*p^n) f).support, stays uᶜ p d :=
      fun d hd j hj => dvd_trans (dvd_mul_right _ _) ((Atlas71.Multi.isle_mem hd).2 j hj)
    have hg : g ∈ RingHom.ker δ := h.isle_mem hw hd hf hs univ
    obtain ⟨z,hz⟩ := extract_power (p:=p) (f:=g) (fun i =>
      stays_diff (fun _ hd => (Atlas71.Multi.isle_mem hd).2) (mem_univ i))
    have h₁ : isle uᶜ (p*p^n) (z^p) = g := by
      rw [hz]
      apply isle_fix
      exact fun d hd => (Atlas71.Multi.isle_mem (Atlas71.Multi.isle_mem hd).1).2
    have he : isle univ (p*p^n) (z^p) = isle univ (p*p^n) f := by
      rw [hz]
      dsimp [g]
      rw [isle_sub (le_refl _) (dvd_mul_right _ _),isle_sub (subset_univ _) (dvd_refl _)]
    rw [isle_pow (Fact.out : Nat.Prime p).pos] at h₁
    have hu := ih (f:=z) ((RingHom.ker_isPrime δ).mem_of_pow_mem p (h₁.symm ▸ hg))
    rw [← he,isle_pow (Fact.out : Nat.Prime p).pos]
    exact Ideal.pow_mem_of_mem _ hu _ (Fact.out : Nat.Prime p).pos
end Atlas71.Multi
end
end

/- AtlasPin71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial σ L
variable {w : σ → ℕ} {s t n b p q : ℕ} {x : σ → K}
variable {f g : MvPolynomial σ K} {d a : σ →₀ ℕ}
variable {I : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
variable {u v : Finset σ} {i : σ}
variable [Finite σ] {J : Ideal (MvPolynomial σ K)}
theorem pin_pow (hp : J.IsPrime) (hd : dim J = 0)
    (h : ∀ P : Ideal A, P.IsPrime → I ≤ P → P ≤ J → J ≤ P) :
    ∃ m : ℕ, 0 < m ∧ ∀ t : ℕ, J^m ≤ I ⊔ J^t := by
  induction I using WellFounded.induction (wellFounded_gt (α:=Ideal A)) with
  | h I ih =>
    by_cases hl : I ≤ J
    · by_cases hi : I.IsPrime
      · exact ⟨1,by decide,fun _ => by rw [pow_one];exact le_sup_of_le_left (h I hi le_rfl hl)⟩
      obtain ⟨g,hg,hf⟩ := split_ideal (ne_top_of_le_ne_top hp.ne_top hl) hi
      obtain ⟨a,ha,hu⟩ := ih _ hg (fun P hp hv => h P hp (hg.le.trans hv))
      obtain ⟨b,hb,hv⟩ := ih _ hf (fun P hp hw => h P hp (hf.le.trans hw))
      refine ⟨a+b,by omega,fun t => ?_⟩
      rw [pow_add]
      apply le_trans (mul_le_mul' (hu t) (hv t))
      rw [Ideal.sup_mul,Ideal.mul_sup,Ideal.sup_mul]
      refine sup_le (sup_le (sup_le (Ideal.mul_le_left.trans le_sup_left)
        (le_sup_of_le_left ?_)) (Ideal.mul_le_right.trans le_sup_right)) (Ideal.mul_le_left.trans le_sup_right)
      apply Ideal.span_singleton_mul_le_iff.mpr
      exact fun z hz => (mul_comm g z).symm ▸ Submodule.mem_colon_singleton.mp hz
    · have he : I ⊔ J = ⊤ := by
        by_contra ht
        have he := dim_strict hp (lt_of_le_not_ge le_sup_right (fun hh => hl (le_trans le_sup_left hh))) ht
        omega
      exact ⟨1,by decide,fun _ => by rw [Ideal.sup_pow_eq_top he];exact le_top⟩
theorem pin_finite (hd : dim J = 0) (n : ℕ) :
    Module.Finite K (A ⧸ (J^n)) := by
  let : Module.Finite K (A ⧸ J) := moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hd
  let : Algebra.IsIntegral K (A ⧸ J) := Algebra.IsIntegral.of_finite K _
  apply Algebra.finite_iff_isIntegral_and_finiteType.mpr
  refine ⟨⟨fun x => ?_⟩,inferInstance⟩
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨P,hm,he⟩ := Algebra.IsIntegral.isIntegral (R:=K) (Ideal.Quotient.mkₐ K J y)
  change Polynomial.aeval (Ideal.Quotient.mkₐ K J y) P = 0 at he
  rw [Polynomial.aeval_algHom_apply,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem] at he
  refine ⟨P^n,hm.pow _,?_⟩
  change Polynomial.aeval (Ideal.Quotient.mkₐ K (J^n) y) (P^n) = 0
  rw [Polynomial.aeval_algHom_apply,map_pow,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow he _
omit [Finite σ] in
theorem pin_bound [Module.Finite K (A ⧸ I)] (α β : (σ →₀ ℕ) → ℕ) :
    ∃ m : ℕ, ∀ f : A, ∃ g : A, f-g ∈ I ∧ wt α g ≤ m ∧ wt β g ≤ m := by
  let φ := (Ideal.Quotient.mkₐ K I).toLinearMap
  obtain ⟨l,hl⟩ := LinearMap.exists_rightInverse_of_surjective φ
    (LinearMap.range_eq_top.mpr (show Function.Surjective φ from Ideal.Quotient.mk_surjective))
  obtain ⟨a,_,ha⟩ := wt_max (LinearMap.range l) α
  obtain ⟨b,_,hb⟩ := wt_max (LinearMap.range l) β
  refine ⟨max (wt α a) (wt β b),fun f => ⟨l (φ f),?_,(ha _ ⟨_,rfl⟩).trans (le_max_left _ _),
    (hb _ ⟨_,rfl⟩).trans (le_max_right _ _)⟩⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change φ (f - _) = 0
  rw [map_sub,← LinearMap.comp_apply,hl,LinearMap.id_apply,sub_self]
end Atlas71.Multi
end
end

/- AtlasExtend71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial σ L
variable {w : σ → ℕ} {s t n b p q : ℕ} {x : σ → K}
variable {f g : MvPolynomial σ K} {d a : σ →₀ ℕ}
variable {I : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
variable {u v : Finset σ} {i : σ}
variable {J H : Ideal (MvPolynomial σ K)} {α β : (σ →₀ ℕ) → ℕ} {D W k m : ℕ}
theorem wt_sum (hf : wt α f ≤ n) (hg : wt α g ≤ n) : wt α (f+g) ≤ n := by
  unfold wt at *
  rw [Finset.sup_le_iff] at hf hg ⊢
  intro d hd
  rcases mem_union.mp (support_add hd) with h|h
  · exact hf d h
  exact hg d h
theorem wt_product (h : ∀ a b, α (a+b) = α a + α b) (hf : wt α f ≤ n) (hg : wt α g ≤ m) :
    wt α (f*g) ≤ n+m := by
  unfold wt at *
  rw [Finset.sup_le_iff] at hf hg ⊢
  intro d hd
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [h];exact Nat.add_le_add (hf _ ha) (hg _ hb)
def covered (α β : (σ →₀ ℕ) → ℕ) (D W : ℕ) (I : Ideal A) (f : A) :=
  ∃ g : A, f-g ∈ I ∧ wt α g ≤ D ∧ wt β g ≤ W
theorem covered.free (h : f ∈ I) : covered α β D W I f := ⟨0,by simpa,by simp [wt],by simp [wt]⟩
theorem covered.add (h : covered α β D W I f) (h' : covered α β D W I g) :
    covered α β D W I (f+g) := by
  obtain ⟨x,hx,h₁,h₂⟩ := h
  obtain ⟨y,hy,h₃,h₄⟩ := h'
  exact ⟨x+y,by rw [add_sub_add_comm];exact I.add_mem hx hy,wt_sum h₁ h₃,wt_sum h₂ h₄⟩
variable {S : Set (MvPolynomial σ K)}
theorem covered.step (ha : ∀ a b, α (a+b) = α a + α b) (hb : ∀ a b, β (a+b) = β a + β b)
    (hs : ∀ f ∈ S, wt α f ≤ D ∧ wt β f ≤ W)
    (h : ∀ g : A, covered α β n m (I ⊔ H) g) (hf : f ∈ Ideal.span S) :
    ∀ a : A, covered α β (D+n) (W+m) (Ideal.span S * I ⊔ H) (a*f) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    intro a
    obtain ⟨g,hg,h₁,h₂⟩ := h a
    obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp hg
    refine ⟨f*g,?_,wt_product ha (hs f hf).1 h₁,wt_product hb (hs f hf).2 h₂⟩
    rw [mul_comm a,← mul_sub,← he,mul_add]
    exact Submodule.add_mem_sup (Ideal.mul_mem_mul (Ideal.subset_span hf) hx) (H.mul_mem_left _ hy)
  | zero => intro a;rw [mul_zero];exact covered.free (Ideal.zero_mem _)
  | add f g _ _ hf hg =>
    intro a
    rw [mul_add];exact (hf a).add (hg a)
  | smul a f _ hf =>
    intro b
    rw [smul_eq_mul,← mul_assoc];exact hf _
theorem lift_pin [Finite σ] (ha : ∀ a b, α (a+b) = α a + α b)
    (hb : ∀ a b, β (a+b) = β a + β b)
    (hs : ∀ f ∈ S, wt α f ≤ D ∧ wt β f ≤ W)
    (hp : J.IsPrime) (hd : dim J = 0) (h : ∀ P : Ideal A, P.IsPrime → Ideal.span S ≤ P → P ≤ J → J ≤ P) :
    ∃ m : ℕ, ∀ k n : ℕ, ∀ f : A,
      covered α β (k*D+m) (k*W+m) ((Ideal.span S)^k ⊔ J^n) f := by
  obtain ⟨t,_,ht⟩ := pin_pow hp hd h
  let := pin_finite hd t
  obtain ⟨m,hm⟩ := pin_bound (I:=J^t) α β
  refine ⟨m,?_⟩
  intro k n
  induction k with
  | zero =>
    intro f
    apply covered.free
    simp
  | succ k ih =>
    intro f
    obtain ⟨g,hg,h₁,h₂⟩ := hm f
    obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp (ht n hg)
    have hx' := covered.step (I:=(Ideal.span S)^k) (H:=J^n) ha hb hs ih hx 1
    rw [one_mul,← pow_succ',show D+(k*D+m) = (k+1)*D+m by ring,show W+(k*W+m)=(k+1)*W+m by ring] at hx'
    have hg' : covered α β ((k+1)*D+m) ((k+1)*W+m) ((Ideal.span S)^(k+1) ⊔ J^n) g :=
      ⟨g,by simp,by omega,by omega⟩
    rw [show f = x+y+g by rw [he,sub_add_cancel]]
    exact (hx'.add (covered.free (Ideal.mem_sup_right hy))).add hg'
end Atlas71.Multi
end
end

/- AtlasBundle71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "B" => MvPolynomial σ L
variable {w : σ → ℕ} {s t n b p q : ℕ} {x : σ → K}
variable {f g : MvPolynomial σ K} {d a : σ →₀ ℕ}
variable {I : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
variable {u v : Finset σ} {i : σ}
variable {J H : Ideal (MvPolynomial σ K)} {α β : (σ →₀ ℕ) → ℕ} {D W k m : ℕ}
variable [Fintype σ]
theorem root_isle [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (n : ℕ) (f : A) : ∃ z : A, z^(p^n) = isle univ (p^n) f := by
  let q := p^n
  have hq : 0 < q := pow_pos (Fact.out : Nat.Prime p).pos _
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨x,hx⟩ := hf
    obtain ⟨y,hy⟩ := hg
    exact ⟨x+y,by rw [add_pow_char_pow,hx,hy,map_add]⟩
  | monomial d c =>
    rw [isle_monomial]
    split
    next h =>
      obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq c hq
      let a : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => d j / q
      have ha : q • a = d := by
        ext i
        rw [Finsupp.smul_apply,smul_eq_mul];exact Nat.mul_div_cancel' (h i (mem_univ i))
      exact ⟨monomial a x,by rw [monomial_pow,show p^n = q from rfl,ha,hx]⟩
    exact ⟨0,zero_pow hq.ne'⟩
theorem isle_root [Fact p.Prime] [CharP K p] (n : ℕ) (f : A) :
    isle univ (p^n) (f^(p^n)) = f^(p^n) := by
  induction n with
  | zero => rw [pow_zero,isle_fix (by simp [stays])]
  | succ n ih =>
    have he := isle_pow (Fact.out : Nat.Prime p).pos univ (p^n) (f^(p^n))
    rw [ih,← pow_mul,← pow_succ,← pow_succ'] at he
    exact he
theorem wt_isle_le (hf : wt α f < q*(D+1)) (ha : ∀ a b, α (a+b) = α a + α b)
    (h : g^q = isle univ q f) : wt α g ≤ D := by
  by_cases hg : g = 0
  · simp [hg,wt]
  have hv : wt α (isle univ q f) ≤ wt α f := by
    exact Finset.sup_le (fun d hd => Finset.le_sup (f:=α) (isle_mem hd).1)
  rw [← h,wt_pow ha hg] at hv
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (hv.trans_lt hf))
theorem Solves.extract [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (hw : ∀ j, 0 < w j) (h : Solves δ w u)
    (hd : u.card = dim (RingHom.ker δ))
    (ha : ∀ a b, α (a+b) = α a + α b) (hb : ∀ a b, β (a+b) = β a + β b)
    (hf : WOrd w (atImage δ) (original L (f^(p^n)-g)) t)
    (hl : (p^n-1) * ∑ i ∈ uᶜ, w i < t)
    (hα : wt α g < p^n*(D+1)) (hβ : wt β g < p^n*(W+1)) :
    covered α β D W (RingHom.ker δ) f := by
  obtain ⟨z,hz⟩ := root_isle (p:=p) n g
  refine ⟨z,?_,wt_isle_le hα ha hz,wt_isle_le hβ hb hz⟩
  have hh := h.isle_all hw hd (isle_high hf hl)
  rw [map_sub,isle_root,← hz,← sub_pow_char_pow] at hh
  exact (RingHom.ker_isPrime δ).mem_of_pow_mem _ hh
end Atlas71.Multi
end
end

/- AtlasBridgeOrder71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
noncomputable section
namespace Atlas71.Multi
open Finset MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ K L : Type} [Field K] [Field L] [Algebra K L]
local notation "A" => MvPolynomial σ K
local notation "Gm" => MvPolynomial σ L
variable {w : σ → ℕ} {s t n b p q : ℕ} {x : σ → K}
variable {f g : MvPolynomial σ K} {d a : σ →₀ ℕ}
variable {I : Ideal (MvPolynomial σ K)} {δ : MvPolynomial σ K →ₐ[K] L}
variable {u v : Finset σ} {i : σ}
variable {J H : Ideal (MvPolynomial σ K)} {α β : (σ →₀ ℕ) → ℕ} {D W k m : ℕ}
variable {τ F : Type} [Field F] [Algebra K F]
local notation "B" => MvPolynomial τ F
variable {π : MvPolynomial σ K →ₐ[K] MvPolynomial τ F}
variable {P Q : Ideal (MvPolynomial τ F)}
variable {ρ : MvPolynomial σ K →+* MvPolynomial σ L}
variable {y z : MvPolynomial τ F}
theorem order_product (hc : ChartAt π.toRingHom ρ P) (s t : ℕ) :
    orderIdeal π.toRingHom ρ hc s * orderIdeal π.toRingHom ρ hc t ≤
    orderIdeal π.toRingHom ρ hc (s+t) := by
  apply Ideal.mul_le.mpr
  rintro x ⟨a,b,⟨ha,hb⟩,hx⟩ y ⟨c,d,⟨hc',hd⟩,hy⟩
  refine ⟨a*c,b*d,⟨?_,rep_mul hb hd⟩,?_⟩
  · rw [map_mul,ha,hc',map_mul];ring
  rw [thick_at_zero] at hx hy ⊢
  rw [map_mul,pow_add]
  exact Ideal.mul_mem_mul hx hy
theorem order_power (hc : ChartAt π.toRingHom ρ P)
    (h : Q ≤ orderIdeal π.toRingHom ρ hc t) (k : ℕ) :
    Q^k ≤ orderIdeal π.toRingHom ρ hc (k*t) := by
  induction k with
  | zero =>
    intro x _
    obtain ⟨a,b,hb⟩ := hc.cover x
    exact ⟨a,b,hb,by rw [zero_mul,thick_at_zero,pow_zero,Ideal.one_eq_top];trivial⟩
  | succ k ih =>
    rw [Nat.succ_mul,pow_succ]
    exact le_trans (mul_le_mul' ih h) (order_product hc _ _)
theorem order_depth (hc : ChartAt π.toRingHom ρ P) (k : ℕ) :
    P^k ≤ orderIdeal π.toRingHom ρ hc k := by
  suffices P ≤ orderIdeal π.toRingHom ρ hc 1 by simpa using order_power hc this k
  intro x hx
  obtain ⟨a,b,hb⟩ := hc.cover x
  exact ⟨a,b,hb,(hc.atPoint _).mp (by rw [hb.1];exact P.mul_mem_right _ hx)⟩
variable [Fintype σ]
theorem order_back (hπ : Restriction π) (hw : ∀ i, 0 < w i)
    (hc : ChartAt π.toRingHom (branch δ w) P)
    (h : π f ∈ orderIdeal π.toRingHom (branch δ w) hc t) :
    WOrd w (atImage δ) (original L f) t := by
  by_cases hf : f = 0
  · rw [hf,map_zero];exact WOrd.zero _ _ _
  obtain ⟨a,b,⟨ha,hb⟩,hh⟩ := h
  have he : a = f*b := hπ.1 (by rw [map_mul];exact ha)
  have hu := (branch_first hw).not.mp hb
  have hv : b ≠ 0 := by rintro rfl;exact hu (map_zero _)
  rw [he,branch_cost hw (mul_ne_zero hf hv),orderAt_mul _ _ hf hv,orderAt_off w hu,add_zero] at hh
  exact (orderAt_iff hf).mp hh
variable {N : Net K σ}
theorem Net.order_image (N : Net K σ) [CharP L p] (hc : ChartAt π.toRingHom (branch δ N.w) P)
    (hv : N.Valid p) (ht : t ≤ N.T) :
    Ideal.span (π '' (N.V t : Set A)) ≤ orderIdeal π.toRingHom (branch δ N.w) hc
      (t-N.top (RingHom.ker δ)) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact chart_direct π.toRingHom ((branch_thick N.bound).mpr (N.order δ hv ht hx))
omit [Fintype σ] in
theorem Restriction.eq_le (hπ : Restriction π) (h : P.comap π ≤ Q.comap π) : P ≤ Q := by
  intro x hx
  obtain ⟨a,b,he,hu⟩ := hπ.2 x
  apply (Ideal.unit_mul_mem_iff_mem _ hu).mp
  rw [mul_comm,← he]
  exact h (show π a ∈ P from he.symm ▸ P.mul_mem_right _ hx)
theorem Net.pinned (N : Net K σ) (hπ : Restriction π)
    (hi : ∀ M : Ideal A, M.IsPrime → M < P.comap π → t ≤ N.top M)
    (Q : Ideal B) (hq : Q.IsPrime) (hx : Ideal.span (π '' (N.V t : Set A)) ≤ Q)
    (hy : Q ≤ P) : P ≤ Q := by
  apply hπ.eq_le
  by_contra hn
  have hh := hi _ (hq.comap π) (lt_of_le_not_ge (Ideal.comap_mono hy) hn)
  obtain ⟨x,hx',hh'⟩ := N.witness hq hh
  exact hh' (hx (Ideal.subset_span ⟨_,hx',rfl⟩))
end Atlas71.Multi
end
end
end

section
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasPaneWeight71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
def multiplier (axis : Bool) (E : ℚ) : ℚ := if axis then E else 1
structure ScaleEq (G C : ℕ) (E : ℚ) : Prop where
  pos : 0 < C
  large : 0 < E
  ratio : (G:ℚ) = E*C
theorem ScaleEq.fac (hs : ScaleEq G C E) : 0 < Atlas71.Physical.factor C :=
  mul_pos (Nat.cast_pos.mpr hs.pos) (by norm_num)
theorem ScaleEq.mass (hs : ScaleEq G C E) (axis : Bool) :
    multiplier axis E * (normal2 axis G C:ℚ) = E*C^2 := by
  cases axis <;> simp [multiplier,normal2,hs.ratio,pow_two,mul_assoc]
theorem ScaleEq.norm (hs : ScaleEq G C E) (axis : Bool) (m x : ℚ) :
    multiplier axis E*x/(E*Dual.V) * m / (Atlas71.Physical.factor C)^2 * normal2 axis G C =
      x * m / (Dual.V*88024^2) := by
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have := hs.large
  calc
    _ = multiplier axis E * (normal2 axis G C:ℚ) * x * m / (E*Dual.V*(Atlas71.Physical.factor C)^2) := by ring
    _ = _ := by rw [hs.mass,Atlas71.Physical.factor];field_simp
theorem base_mass : (spaceMass 3 (rest orderBoth limits):ℚ) = Dual.V * 88024^3 := by
  norm_num [spaceMass,Dual.V,Nat.factorial]
theorem degree_jet (hs : ScaleEq G C E) (hp : Parent P axis) :
    multiplier axis E*degreeG P / (E*Dual.V) * (spaceMass 3 (rest orderBoth limits):ℚ) /
      (Atlas71.Physical.factor C)^2 * normal2 axis G C = deg (P.map (generic slots Ω)) baseBox := by
  rw [hs.norm,base_mass,degree_base hp,Dual.V]
  ring
theorem degreeG_nn (hp : Parent P axis) : 0 ≤ degreeG P :=
  div_nonneg (mixed_nonneg (seeds_proper.cons jet_good) hp.size.le) (by norm_num)
theorem mult_pos (he : 0 < E) (axis : Bool) : 0 < multiplier axis E := by
  cases axis <;> simp [multiplier,he]
namespace Pane
variable (p : Pane)
def surfQ (E : ℚ) (P : Ideal R) := (p.surf P + p.β*surfaceN P) / (4*p.β*Dual.V*E)
def lineQ (E : ℚ) (P : Ideal R) := p.count P / (4*p.β*Dual.V*E^2)
def actual (E : ℚ) (axis : Bool) (P : Ideal R) := multiplier axis E * p.H P
theorem actual_nn (he : 0 < E) (hp : Parent P axis) : 0 ≤ p.actual E axis P := by
  have hI : 0 ≤ p.I P := div_nonneg
    (mixed_nonneg ((repeat_pair jet_good p.gu).cons jet_good) hp.size.le) (by norm_num)
  exact mul_nonneg (mult_pos he axis).le (add_nonneg (div_nonneg (degreeG_nn hp) (by norm_num))
    (div_nonneg hI (mul_pos (by norm_num) p.β_pos).le))
theorem surf_nn (hp : Surface P) : 0 ≤ p.surf P :=
  div_nonneg (mixed_nonneg (repeat_pair jet_good p.gu) hp.size.le) (by norm_num)
theorem surfQ_nn (he : 0 < E) (hp : Surface P) : 0 ≤ p.surfQ E P := by
  have hn : 0 ≤ surfaceN P := mixed_nonneg seeds_proper hp.size.le
  have := p.β_pos
  have := Dual.V_pos
  exact div_nonneg (add_nonneg (p.surf_nn hp) (mul_nonneg p.β_pos.le hn)) (by positivity)
theorem lineQ_nn (he : 0 < E) (hp : Line P) : 0 ≤ p.lineQ E P := by
  have := p.β_pos
  have := Dual.V_pos
  exact div_nonneg (mixed_nonneg (l:=[p.u]) (by simpa [ProperList] using p.gu) hp.size.le) (by positivity)
theorem weight_parent (hs : ScaleEq G C E) (hp : Parent P axis) :
    p.actual E axis P / (E*Dual.V) * p.W / (Atlas71.Physical.factor C)^2 * normal2 axis G C =
      deg (p.image P) p.D := by
  rw [actual,hs.norm,p.W_expr,p.degree_H hp,Dual.V]
  ring
theorem weight_surf (hs : ScaleEq G C E) (hp : Surface P) :
    p.surfQ E P * p.W / (Atlas71.Physical.factor C)^3 * (C*C*G:ℕ) = deg (p.image P) p.D := by
  rw [surfQ,p.W_expr,p.degree_surf hp,Atlas71.Physical.factor]
  push_cast
  rw [hs.ratio]
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have := hs.large
  have := p.β_pos
  have := Dual.V_pos
  field_simp
theorem weight_line (hs : ScaleEq G C E) (hp : Line P) :
    p.lineQ E P * p.W / (Atlas71.Physical.factor C)^4 * (C*C*G^2:ℕ) = deg (p.image P) p.D := by
  rw [lineQ,p.W_expr,p.degree_line hp,Atlas71.Physical.factor]
  push_cast
  rw [hs.ratio]
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hs.pos
  have := hs.large
  have := p.β_pos
  have := Dual.V_pos
  field_simp
end Pane
end Iris71.Geo
end
end

/- AtlasTicks71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
def age (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) := (N.top P:ℚ)/unitC C
def Over (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) (d : ℕ) (t : ℚ) : Prop :=
  ∀ J : Ideal R, J.IsPrime → J < P → dim J = d → t ≤ age N C J
def Early (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) (z s x : ℚ) :=
  age N C P ≤ x ∧ Over N C P 4 (z+s)
def Later (N : Net Ω (Fin 5)) (C : ℕ) (P : Ideal R) (k : ℕ) (z s b r : ℚ) :=
  age N C P ≤ baseTime z b k ∧ Over N C P 4 (z+s) ∧ Over N C P 3 (z+r) ∧ Over N C P 2 z
def Child (P : Ideal R) (k : ℕ) := (k = 0 ∧ Line P) ∨ (k = 1 ∧ Surface P)
theorem Child.prime (h : Child P k) : P.IsPrime := h.elim (fun hl => hl.2.prime) (fun hs => hs.2.prime)
theorem Child.size (h : Child P k) : dim P = k + 1 := by
  rcases h with ⟨rfl,hl⟩|⟨rfl,hs⟩
  · exact hl.size
  · exact hs.size
theorem Child.small (h : Child P k) : k ≤ 1 := by
  rcases h with ⟨rfl,hl⟩|⟨rfl,hs⟩ <;> decide
theorem Child.light (h : Child P k) : TwoLight P := h.elim (fun hl => hl.2.light) (fun hs => hs.2.light)
namespace Pane
variable (p : Pane) {M : Ideal (MvPolynomial (Fin 4) (Generic 1))}
theorem direct : Restriction p.π := restricted p.e Ω
theorem child_ind (h : Child P k) : independent p.e P :=
  h.elim (fun hl => p.line hl.2) (fun hs => p.ind hs.2.prime hs.2.seeds)
theorem shift (hm : M.IsPrime) : dim (M.comap p.π) = dim M + 1 := by
  have h := project_dimension (fraction_model Ω (Fin 1)) (generic_right p.e Ω)
    (fun i => ⟨p.e (.inl i),generic_left p.e Ω i⟩) hm (parameter_trdeg Ω (Fin 1))
  rw [Fintype.card_fin,Nat.add_comm] at h
  exact h
theorem compare (hp : P.IsPrime) (hi : independent p.e P) (hj : J.IsPrime)
    (hj' : independent p.e J) (h : p.image P ≤ p.image J) : P ≤ J := by
  have he := Ideal.comap_mono (f:=p.π) h
  rwa [p.center hp hi,p.center hj hj'] at he
theorem lift_strict (hp : P.IsPrime) (hi : independent p.e P) (h : M < p.image P) :
    M.comap p.π < P := by
  conv_rhs => rw [← p.center hp hi]
  exact lt_of_le_not_ge (Ideal.comap_mono h.le) (fun he => h.not_ge (p.direct.eq_le he))
theorem height_eq (hp : P.IsPrime) (hi : independent p.e P) :
    height N p.π (unitC C) (p.image P) = age N C P := by
  rw [height,p.center hp hi]; rfl
theorem depth_parent (hp : Parent P axis) (ht : Early N C P z s x)
    (a : ℚ) (hm : M.IsPrime) (h : M < p.image P) (hd : dim M < 4) :
    parentFloor a z s (dim M) ≤ height N p.π (unitC C) M := by
  have hl := p.lift_strict hp.prime (p.ind hp.prime hp.seeds) h
  have hh := dim_strict (hm.comap p.π) hl hp.prime.ne_top
  rw [hp.size,p.shift hm] at hh
  have he : dim M = 3 := by omega
  rw [he]
  exact ht.2 _ (hm.comap _) hl (by rw [p.shift hm,he])
theorem depth_child (hp : Child P k) (ht : Later N C P k z s b r)
    (a : ℚ) (hm : M.IsPrime) (h : M < p.image P) (hd : dim M < 4) :
    childFloor a z s r (dim M) ≤ height N p.π (unitC C) M := by
  have hl := p.lift_strict hp.prime (p.child_ind hp) h
  have hh := dim_strict (hm.comap p.π) hl hp.prime.ne_top
  rw [hp.size,p.shift hm] at hh
  have h₀ : 1 ≤ dim M := by omega
  interval_cases he : dim M
  · exact ht.2.2.2 _ (hm.comap _) hl (by rw [p.shift hm,he])
  · exact ht.2.2.1 _ (hm.comap _) hl (by rw [p.shift hm,he])
  · exact ht.2.1 _ (hm.comap _) hl (by rw [p.shift hm,he])
end Pane
end Iris71.Geo
end
end

/- AtlasPaneSites71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
namespace Pane
variable (p : Pane)
def cost (E : ℚ) (P : Ideal R) (k : ℕ) := if k = 0 then p.lineQ E P else p.surfQ E P
def scaleChild (G C k : ℕ) := C*C*G^(2-k)
theorem parent_probe (q : Weigh N G C) (hp : Parent P axis) :
    ∃ Q : Probe N p.π (p.image P) 4 (normal2 axis G C), Accounts Q 1 := by
  have hi := p.ind hp.prime hp.seeds
  apply q.parent p.direct (p.prime hp.prime hi) _ _ rfl
  · rw [p.center hp.prime hi]; exact hp
  · rw [p.center hp.prime hi]; exact p.dimension hp.prime hi
theorem child_probe (q : Weigh N G C) (hp : Child P k) :
    ∃ Q : Probe N p.π (p.image P) 4 (scaleChild G C k), Accounts Q 1 := by
  have hi := p.child_ind hp
  have hc := p.center hp.prime hi
  have h := q.two p.direct (p.prime hp.prime hi) (by rw [hc];exact hp.light)
    (by rw [hc,hp.size];have := hp.small;omega)
    (r:=1) (by rw [hc];exact p.dimension hp.prime hi) (n:=4) rfl
  rw [hc,hp.size,show 3-(k+1) = 2-k by omega] at h
  exact h
theorem child_nonneg (hs : 0 < E) (hp : Child P k) : 0 ≤ p.cost E P k := by
  rcases hp with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact p.lineQ_nn hs h
  · exact p.surfQ_nn hs h
theorem weight_child (hs : ScaleEq G C E) (hp : Child P k) :
    p.cost E P k * p.W / (unitC C)^(4-k) * scaleChild G C k = deg (p.image P) p.D := by
  rcases hp with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact p.weight_line hs h
  · rw [scaleChild,show 2-1=1 by decide,pow_one]
    exact p.weight_surf hs h
theorem site_parent (q : Weigh N G C) (hs : ScaleEq G C E) (hp : Parent P axis)
    (ht : Early N C P z s x) (a : ℚ) :
    Site N p.π p.D (unitC C) p.W 4 (p.image P) x (p.actual E axis P/(E*Dual.V)) 2
      (parentFloor a z s) := by
  have hi := p.ind hp.prime hp.seeds
  obtain ⟨Q,hQ⟩ := p.parent_probe q hp
  exact ⟨Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size),
    div_nonneg (p.actual_nn hs.large hp) (mul_pos hs.large Dual.V_pos).le,
    ⟨_,⟨Q⟩,(p.weight_parent hs hp).le⟩,
    (p.height_eq hp.prime hi).le.trans ht.1,fun _ => p.depth_parent hp ht a⟩
theorem site_child (q : Weigh N G C) (hs : ScaleEq G C E) (hp : Child P k)
    (ht : Later N C P k z s b r) (a : ℚ) :
    Site N p.π p.D (unitC C) p.W 4 (p.image P) (baseTime z b k) (p.cost E P k) k
      (childFloor a z s r) := by
  have hi := p.child_ind hp
  obtain ⟨Q,hQ⟩ := p.child_probe q hp
  exact ⟨Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size),p.child_nonneg hs.large hp,
    ⟨_,⟨Q⟩,(p.weight_child hs hp).le⟩,
    (p.height_eq hp.prime hi).le.trans ht.1,fun _ => p.depth_child hp ht a⟩
theorem parent_mass (q : Weigh N G C) (hp : Parent P axis) (hj : Child J k) (h : P ≤ J)
    {Q : Probe N p.π (p.image J) 4 l} (hq : Accounts Q 1) :
    (normal2 axis G C:ℚ) ≤ Q.T.mass 2 (p.image P) := by
  have hi := p.ind hp.prime hp.seeds
  have hc := p.center hp.prime hi
  have hd := Nat.succ.inj ((p.dimension hp.prime hi).trans hp.size)
  change dim (p.image P) = 2 at hd
  have hr := hq (p.image P) (p.prime hp.prime hi) (Ideal.map_mono h)
    (by rw [hc,hd,hp.size]) (by omega)
  rw [hc,hd] at hr
  exact hr _ (q.floor hp)
end Pane
end Iris71.Geo
end
end

/- AtlasFactors71 -/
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
variable {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable [Fintype τ] [Infinite F] {κ : Type} [Fintype κ]
variable (E : (Fin 3 ⊕ κ) ≃ τ) {D : Submodule F (MvPolynomial τ F)}
theorem van_unit (N : Net K σ) (I : Ideal A) (hu : IsUnit f) : van N I f = 0 := by
  by_cases hp : I.IsPrime
  · exact Nat.eq_zero_of_not_pos fun hh =>
      hp.ne_top (Ideal.eq_top_of_isUnit_mem _ ((van_pos N hp hu.ne_zero).mp hh) hu)
  simp [van,hp]
theorem make_factors (N : Net K σ) (hp : Restriction π) (hD : Good D)
    (hd : dim (⊥ : Ideal B) ≤ n+1) (hf : f ≠ 0) :
    ∃ (k : ℕ) (q : ℕ → A), (∀ i < k, Prime (q i) ∧ q i ∣ f) ∧
      (∑ i ∈ range k, price E D n (π (q i))) ≤ price E D n (π f) ∧
      ∀ I, (∑ i ∈ range k, van N I (q i)) = van N I f := by
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hf rfl).elim
  | h₂ a ha =>
    exact ⟨0,fun _ => 1,by simp,by rw [sum_range_zero];exact price_nonneg E hD hd _,
      fun I => by rw [sum_range_zero,van_unit _ _ ha]⟩
  | h₃ a p ha hpr ih =>
    obtain ⟨k,q,hq,hm,hv⟩ := ih ha
    let g := Function.update q k p
    have he : g k = p := Function.update_self _ _ _
    have hl {i : ℕ} (hi : i < k) : g i = q i := Function.update_of_ne hi.ne _ _
    refine ⟨k+1,g,?_,?_,?_⟩
    · intro i hi
      rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | hu
      · rw [he];exact ⟨hpr,dvd_mul_right _ _⟩
      rw [hl hu]
      exact ⟨(hq i hu).1,(hq i hu).2.trans (dvd_mul_left _ _)⟩
    · rw [sum_range_succ,he,map_mul,add_comm]
      refine (add_le_add le_rfl (le_trans (le_of_eq ?_) hm)).trans
        (price_add E D hD hd ((map_ne_zero_iff π hp.1).mpr hpr.ne_zero)
          ((map_ne_zero_iff π hp.1).mpr ha))
      exact sum_congr rfl fun i hi => by rw [hl (mem_range.mp hi)]
    intro I
    rw [sum_range_succ,he,van_mul _ _ hpr.ne_zero ha,add_comm,← hv I]
    congr 1
    exact sum_congr rfl fun i hi => by rw [hl (mem_range.mp hi)]
theorem price_dvd (hD : Good D) (hd : dim (⊥ : Ideal B) ≤ n+1) (hx : x ≠ 0) (hy : y ∣ x) :
    price E D n y ≤ price E D n x :=
  mixed_mono (ProperList.replicate hD n) (by simpa using hd) (envelope_good E _)
    (envelope_good E _) (envelope_dvd E hy hx)
theorem Restriction.clear (hp : Restriction π) (hx : x ≠ 0) :
    ∃ (f : A) (y : B), f ≠ 0 ∧ π f = x*y ∧ π f ∣ x := by
  obtain ⟨f,g,he,hg⟩ := hp.2 x
  refine ⟨f,π g,?_,he,?_⟩
  · exact (map_ne_zero_iff π hp.1).mp (by rw [he];exact mul_ne_zero hx hg.ne_zero)
  rw [he]
  exact (mul_dvd_mul_left x (hg.dvd : π g ∣ 1)).trans (by rw [mul_one])
end Atlas71.Multi
end
end

/- AtlasLayer71 -/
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
variable {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable [Fintype τ] [Infinite F] {κ : Type} [Fintype κ]
variable {E : (Fin 3 ⊕ κ) ≃ τ} {D : Submodule F (MvPolynomial τ F)}
variable {ι : Type} {U : Finset ι} {J' : ι → Ideal (MvPolynomial τ F)}
variable {m : ι → ℕ} {W «Z» count : ι → ℚ} {C : ℕ} {P : Iris71.Motion}
variable {d : ℕ → ℕ} {R v : ℚ} {lim : κ → ℕ}
def orders (N : Net K σ) (π : A →ₐ[K] B) (J' : ι → Ideal B) (C : ℕ) (f : A) (i : ι) :=
  (van N ((J' i).comap π) f:ℚ) / C
def rate (E : (Fin 3 ⊕ κ) ≃ τ) (D : Submodule F B) (n : ℕ) (D₀ : ℕ) (x : B) :=
  normalized (price E D (n+1) x) D₀
theorem LayerData.profile
    (p : LayerData E lim (liftSystem F π (N.V t)) (n+2) R d)
    (hd : P.dim = n+2) (h : 0 < R) : Iris71.Profile P.dim R (ratio d 1) (ratio d 2) := by
  rw [hd]
  have he := P.good
  unfold Iris71.GoodDim at he
  rcases he with he|he
  · have hn : n = 1 := by omega
    subst n
    exact p.three.profile h
  · have hn : n = 2 := by omega
    subst n
    exact p.four.profile h
structure Targets (N : Net K σ) (π : A →ₐ[K] B) (J' : ι → Ideal B)
    (U : Finset ι) (P : Iris71.Motion) (n C : ℕ) (D : Submodule F B) (D₀ : ℕ)
    (W : ι → ℚ) (m : ι → ℕ) where
  direct : Restriction π
  positive : 0 < C
  size : P.dim = n+2
  probe : ∀ i, Probe N π (J' i) (n+2) (m i)
  dim_eq : ∀ i ∈ U, dim (J' i) = n
  distinct : Set.InjOn J' U
  nonneg : ∀ i ∈ U, 0 ≤ W i
  weight : ∀ i ∈ U, charge P.E P.V D₀ C (W i) * m i ≤ deg (J' i) D
theorem layer_motion (p : LayerData E lim (liftSystem F π (N.V t)) (n+2) R d)
    (hh : Targets N π J' U P n C (paddedBox E F lim) (d 0) W m)
    (hr : 0 < R) (ht : t ≤ N.T) (hv : v ≤ t / ((C:ℚ)*88024))
    (hz : ∀ i ∈ U, (N.top ((J' i).comap π):ℚ)/((C:ℚ)*88024) ≤ «Z» i)
    (hf : ∀ f : A, Prime f → (∀ x ∈ enlarge (liftSystem F π (N.V t)), π f ∣ x) →
      P.Factor U W count (orders N π J' C f) (rate E (paddedBox E F lim) n (d 0) (π f))) :
    P.Layer ℕ U W «Z» count R v := by
  let D := paddedBox E F lim
  have hD : Good D := p.stage.good
  have hd := p.stage.dim_le
  have h₀ : (0:ℚ) < d 0 := Nat.cast_pos.mpr (p.stage.positive 0 (by omega))
  have hc : (0:ℚ) < C := Nat.cast_pos.mpr hh.positive
  have hg : 0 < P.E := lt_trans zero_lt_one P.heavy
  have hV := P.volume
  have hi : IndexTwo D n := p.second
  obtain ⟨x,hx,hdiv,hprice,S,hS,hfee⟩ := separated E (m:=14448) (D:=88024) (by decide)
    p.stage p.pos p.sub hi
  obtain ⟨g,y,hg',he,hy⟩ := hh.direct.clear hx
  obtain ⟨k,q,hq,hm,ho⟩ := make_factors E N hh.direct hD hd hg'
  refine ⟨ratio d 1,ratio d 2,p.profile hh.size hr,range k,fun _ => 1/88024,
    fun i => rate E D n (d 0) (π (q i)),fun i => orders N π J' C (q i),?_,?_,?_⟩
  · intro i h
    obtain ⟨hq₁,hq₂⟩ := hq i (mem_range.mp h)
    exact ⟨by norm_num,hf _ hq₁ (fun a ha => (map_dvd π hq₂).trans (hy.trans (hdiv a ha)))⟩
  · have h := hm.trans (price_dvd E hD hd hx hy)
    exact price_normal (q:=fun i => price E D (n+1) (π (q i))) h₀
      ((add_le_add h le_rfl).trans hprice)
  · have h := paid_squares hD hh.dim_eq hh.distinct hh.probe
      (fun i h => charge_positive hg hV h₀ hc (hh.nonneg i h)) hh.weight hS ht hg' he
    exact square_normal hg hV h₀ hc hh.nonneg
      (fun i h => cost_le_normal hc (ho ((J' i).comap π)) hv (hz i h))
      (fun _ _ => le_max_left _ _) h hfee
end Atlas71.Multi
end
end

/- AtlasMoving71 -/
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
variable {n b r : ℕ}
variable {c p : ℕ} {u : Finset σ}
variable [Fintype τ] [Infinite F] {κ : Type} [Fintype κ]
variable {E : (Fin 3 ⊕ κ) ≃ τ} {D : Submodule F (MvPolynomial τ F)}
variable {ι : Type} {U : Finset ι} {J' : ι → Ideal (MvPolynomial τ F)}
variable {m : ι → ℕ} {W «Z» count : ι → ℚ} {C : ℕ} {P : Iris71.Motion}
variable {d : ℕ → ℕ} {R v : ℚ} {lim : κ → ℕ}
def Touch (N : Net K σ) (π : A →ₐ[K] B) (J : Ideal B) (C : ℕ) :=
  ∃ g ∈ J.comap π, ∃ j, N.w j = C ∧ pderiv j g ∉ J.comap π
theorem Targets.moving (p : ℕ) [IsAlgClosed K] [Fact p.Prime] [CharP K p]
    (h : Targets N π J' U P n C D (d 0) W m)
    (q : Stage D (enlarge (liftSystem F π (N.V t))) ⊥ (n+2) d) (hi : IndexTwo D n)
    (hd : Fintype.card σ = n + 2 + r)
    (hc : ∀ i ∈ U, dim ((J' i).comap π) = n+r)
    {j : σ} (hf : f ≠ 0) (hf' : pderiv j f ≠ 0) (hw : N.w j = C)
    (hy : NZ (Ideal.span {π f}) (π (pderiv j f)))
    (hx : π (pderiv j f) ∈ envelope E (π f))
    (hz : P.Y ≤ rate E D n (d 0) (π f))
    (hl : ∀ i ∈ U, orders N π J' C f i ≤ rate E D n (d 0) (π f) / P.Y ∨
      (Touch N π (J' i) C ∧ (m i:ℚ) = P.E * C * C)) :
    P.Factor U W count (orders N π J' C f) (rate E D n (d 0) (π f)) := by
  let B₀ := envelope E (π f)
  have hB : Good B₀ := envelope_good E _
  obtain ⟨S,hS,hs⟩ := pair_total q.good hB q.dim_le
    ((map_ne_zero_iff π h.direct.1).mpr hf) hy (envelope_self E _) hx
  have hm := hi _ hB
  have hv := q.dim_deg.2
  rw [deg,q.dim_deg.1] at hv
  rw [hv] at hm
  have hD : (0:ℚ) < d 0 := Nat.cast_pos.mpr (q.positive _ (Nat.zero_le _))
  have h₁ : (d 0:ℚ) * (∑ i ∈ U, copies S (J' i) * deg (J' i) D) ≤
      price E D (n+1) (π f) ^ 2 :=
    (mul_le_mul_of_nonneg_left ((copies_collect q.good h.distinct).trans hs) hD.le).trans hm
  refine Or.inr (Or.inl ⟨_,factor_normal
    (cost:=fun i => van N ((J' i).comap π) f)
    (b:=fun i => m i) (a:=fun i => copies S (J' i)) (val:=fun i => deg (J' i) D)
    (lt_trans zero_lt_one P.heavy) P.volume hD (Nat.cast_pos.mpr h.positive)
    h.weight (fun i _ => copies_nonneg _ _) h₁ hz ?_ ?_⟩)
  · intro i hq
    have ht := (h.probe i).pair h.direct (h.dim_eq _ hq) q.dim_le hS hf hf' hy
    rw [hw] at ht
    exact partial_cost ht
  · intro i hq
    rcases hl i hq with ha|⟨⟨g,hg,k,hk,hk'⟩,he⟩
    · exact Or.inl ha
    right
    have hh := light_pair (N:=N) (r:=r) p h.direct (h.probe i).prime
      (h.dim_eq i hq) q.dim_le hS hf hf' hy hg hk' (hk.trans hw.symm)
      (by rw [hc i hq,hd];omega) (by rw [hc i hq,h.dim_eq i hq])
    rw [hw] at hh
    rw [he]
    have hE := P.heavy
    refine (mul_le_mul_of_nonneg_left hh (mul_nonneg (zero_le_one.trans hE.le) (Nat.cast_nonneg _))).trans_eq ?_
    ring
end Atlas71.Multi
end
end

/- AtlasRateJet71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 11000
noncomputable section
namespace Atlas71.Multi
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
variable {σ τ ι κ ν K : Type} [Field K] [Fintype σ] [Fintype τ] [Fintype κ] [Fintype ν] [Fintype ι]
variable {E : (Fin 3 ⊕ ι) ≃ σ} {F : (Fin 3 ⊕ κ) ≃ τ} {e : (τ ⊕ ν) ≃ σ}
variable {j : (κ ⊕ ν) ≃ ι} {A : ι → ℕ} {D w : ℕ}
variable {f : MvPolynomial σ K}
def staticFee (E : (Fin 3 ⊕ ι) ≃ σ) (f : MvPolynomial σ K) :=
  jetArea (wt (jetF E) f) (wt (idxF E) f)
theorem Aligned.jet_wt (h : Aligned E F e j) (f : MvPolynomial σ K) :
    wt (jetF F) (generic e K f) = wt (jetF E) f := by
  rw [wt_generic]
  simp only [jetF,keep_at,h.jet]
  rfl
theorem Aligned.idx_wt (h : Aligned E F e j) (f : MvPolynomial σ K) :
    wt (idxF F) (generic e K f) = wt (idxF E) f := by
  rw [wt_generic]
  simp only [idxF,keep_at,h.jet]
  rfl
theorem Aligned.seed_wt (h : Aligned E F e j) (f : MvPolynomial σ K) (i : κ) :
    wt (seedF F i) (generic e K f) = wt (seedF E (j (.inl i))) f := by
  rw [wt_generic]
  simp only [seedF,keep_at,h.seed]
  rfl
def faceRate (F : (Fin 3 ⊕ κ) ≃ τ) (e : (τ ⊕ ν) ≃ σ) (B : κ → ℕ)
    (f : MvPolynomial σ K) :=
  rate F (paddedBox F (Param K ν) B) (Fintype.card τ - 2)
    (spaceMass (Fintype.card τ) B) (generic e K f)
variable [Infinite K]
theorem Aligned.first_rate {F : (Fin 3 ⊕ Fin 0) ≃ τ} {j : (Fin 0 ⊕ ν) ≃ ι}
    (h : Aligned E F e j) (B : Fin 0 → ℕ) (hf : f ≠ 0) :
    faceRate F e B f = staticFee E f / spaceVolume := by
  letI : Infinite (Param K ν) := Infinite.of_injective (algebraMap K (Param K ν))
    (algebraMap K _).injective
  have ht : Fintype.card τ = 3 := by rw [← Fintype.card_congr F]; simp
  rw [faceRate,rate,ht,show 3-2+1=2 by decide,
    unit3 B ((map_ne_zero_iff _ (generic_injective e K)).mpr hf),h.jet_wt,h.idx_wt]
  rfl
theorem Aligned.other_rate {F : (Fin 3 ⊕ Fin 1) ≃ τ} {j : (Fin 1 ⊕ ν) ≃ ι}
    (h : Aligned E F e j) (B : Fin 1 → ℕ) (hf : f ≠ 0) :
    faceRate F e B f = 3/4 * (staticFee E f / spaceVolume) +
      (wt (seedF E (j (.inl 0))) f:ℚ)*88024 / (4*((B 0:ℚ)+1)) := by
  letI : Infinite (Param K ν) := Infinite.of_injective (algebraMap K (Param K ν))
    (algebraMap K _).injective
  have ht : Fintype.card τ = 4 := by rw [← Fintype.card_congr F]; simp
  rw [faceRate,rate,ht,show 4-2+1=3 by decide,
    unit4 B ((map_ne_zero_iff _ (generic_injective e K)).mpr hf),h.jet_wt,h.idx_wt,h.seed_wt]
  rfl
end Atlas71.Multi
end
end

/- AtlasSmallFactor71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
theorem wt_divisor {u : (Fin 5 →₀ ℕ) → ℕ} (hu : ∀ a b, u (a+b) = u a + u b)
    (hd : F ∣ H) (hn : H ≠ 0) : wt u F ≤ wt u H := by
  obtain ⟨g,rfl⟩ := hd
  unfold wt
  rw [sup_weight_mul_field u hu (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  exact Nat.le_add_right _ _
theorem factorBox {m w : ℕ} {A₀ : Fin 2 → ℕ}
    (hd : F ∣ H) (hn : H ≠ 0) (hb : H ∈ boxSpace slots Ω m w A₀) :
    F ∈ boxSpace slots Ω m w A₀ := by
  rw [box_mem slots] at hb ⊢
  exact ⟨(wt_divisor (jetF_add slots) hd hn).trans hb.1,
    (wt_divisor (idxF_add slots) hd hn).trans hb.2.1,
    fun i => (wt_divisor (seedF_add slots i) hd hn).trans (hb.2.2 i)⟩
def SmallFactor (F : R) := F ∈ boxSpace slots Ω 88021 28892 limits
theorem small_var (h : SmallFactor F) (i : Fin 5) : degreeOf i F < p7000 := by
  obtain ⟨hx,_,hs⟩ := (box_mem slots).mp h
  have h₁ := hs 0
  have h₂ := hs 1
  rw [seed_wt] at h₁ h₂
  change degreeOf 3 F ≤ 3611999 at h₁
  change degreeOf 4 F ≤ 277199 at h₂
  apply Nat.lt_of_le_of_lt _ (show 3611999 < p7000 by decide)
  apply MvPolynomial.degreeOf_le_iff.mpr
  intro d hd
  have he := (Finset.le_sup (f:=jetF slots) hd).trans hx
  change d 0+d 1+d 2 ≤ 88021 at he
  have hv := MvPolynomial.degreeOf_le_iff.mp h₁ d hd
  have hw := MvPolynomial.degreeOf_le_iff.mp h₂ d hd
  fin_cases i
  · change d 0 ≤ _; omega
  · change d 1 ≤ _; omega
  · change d 2 ≤ _; omega
  · exact hv
  · exact hw.trans (by decide)
theorem small_deriv (h : SmallFactor F) (hi : degreeOf i₀ F ≠ 0) : pderiv i₀ F ≠ 0 := by
  apply MvPolynomial.pderiv_ne_zero_of_natCast_ne_zero
  rw [Ne,CharP.cast_eq_zero_iff Ω p7000]
  exact fun hd => (small_var h i₀).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) hd)
theorem factor_deriv (h : SmallFactor F) (hp : Prime F) : ∃ i, pderiv i F ≠ 0 := by
  by_contra! hh
  have hzero : F.vars = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    exact small_deriv h (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi) (hh i)
  have he := MvPolynomial.vars_eq_empty_iff_eq_C.mp hzero
  have hn : F.coeff 0 ≠ 0 := fun h => hp.ne_zero (by rw [he,h,map_zero])
  apply hp.not_unit
  rw [he]
  exact (isUnit_iff_ne_zero.mpr hn).map MvPolynomial.C
def Fixed (F : R) := degreeOf 3 F = 0 ∧ degreeOf 4 F = 0
theorem Fixed.deriv (h : Fixed F) (i : Fin 5) : Fixed (pderiv i F) :=
  ⟨Nat.eq_zero_of_le_zero ((deriv_degree 3 i F).trans h.1.le),
    Nat.eq_zero_of_le_zero ((deriv_degree 4 i F).trans h.2.le)⟩
theorem moving_deriv (q : Weigh N G C) (h : SmallFactor F) (hn : ¬ Fixed F) :
    ∃ i, pderiv i F ≠ 0 ∧ N.w i = C := by
  by_cases h₃ : degreeOf 3 F = 0
  · exact ⟨4,small_deriv h (fun h₄ => hn ⟨h₃,h₄⟩),q.second⟩
  exact ⟨3,small_deriv h h₃,q.first⟩
end Iris71.Geo
end
end

/- AtlasFixed71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
local notation "BaseJet" => MvPolynomial (Fin 3) Ω
local notation "embed" => (rename (xSlot slots) : MvPolynomial (Fin 3) Ω →ₐ[Ω] R)
theorem jet_inj : Function.Injective (xSlot slots) :=
  fun _ _ he => Sum.inl.inj (slots.injective he)
theorem Fixed.of_jet (h : Fixed F) : ∃ f : BaseJet, embed f = F := by
  apply MvPolynomial.exists_rename_eq_of_vars_subset_range _ _ jet_inj
  intro i hi
  have hh := MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hi
  fin_cases i
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact (hh h.1).elim
  · exact (hh h.2).elim
theorem fixed_jet (f : BaseJet) : Fixed (embed f) := by
  have he (i : Fin 5) (hi : ∀ j, xSlot slots j ≠ i) : degreeOf i (embed f) = 0 := by
    by_contra hn
    obtain ⟨j,_,h⟩ := MvPolynomial.mem_vars_rename _ _
      (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hn)
    exact hi j h
  exact ⟨he 3 (by intro j;fin_cases j <;> decide),he 4 (by intro j;fin_cases j <;> decide)⟩
theorem jet_axis (hp : Parent P true) : jetIdeal P = ⊥ := by
  have hd : dim (jetIdeal P) = 3 := hp.jets
  exact (prime_eq_of_dim (show (⊥ : Ideal BaseJet).IsPrime from inferInstance)
    (hp.prime.comap embed).ne_top bot_le (by rw [dim_zero_ideal,Fintype.card_fin];exact hd.ge)).symm
theorem Fixed.linked (hf : Fixed F) (h₀ : F ≠ 0) (hp : Parent P axis)
    (hm : F ∈ P) : axis = false := by
  cases axis
  · rfl
  obtain ⟨f,rfl⟩ := hf.of_jet
  have he : f ∈ jetIdeal P := hm
  rw [jet_axis hp,Ideal.mem_bot] at he
  exact False.elim (h₀ (by rw [he,map_zero]))
theorem Fixed.dvd (hf : Fixed F) (hF : Prime F) (hp : Parent P axis)
    (hm : F ∈ P) (h : Fixed H) (hh : H ∈ P) : F ∣ H := by
  obtain rfl := hf.linked hF.ne_zero hp hm
  have hd : dim (jetIdeal P) = 2 := hp.jets
  obtain ⟨g,hg,he⟩ := prime_view hp.prime jet_inj
    (show dim (jetIdeal P) + 1 = Fintype.card (Fin 3) by rw [hd,Fintype.card_fin])
  have hx (y : R) (hy : Fixed y) (hi : y ∈ P) : embed g ∣ y := by
    obtain ⟨f,rfl⟩ := hy.of_jet
    have hf' : f ∈ P.comap embed := hi
    rw [he,Ideal.mem_span_singleton] at hf'
    exact map_dvd embed hf'
  exact ((hF.irreducible.dvd_iff.mp (hx F hf hm)).resolve_left hg.not_isUnit).dvd.trans (hx H h hh)
theorem Fixed.bound (q : Weigh N G C) (hf : Fixed F) (hF : Prime F)
    (hs : SmallFactor F) (hp : Parent P axis) : van N P F ≤ G := by
  by_contra! ht
  have hm := (van_pos N hp.prime hF.ne_zero).mp ((Nat.zero_le _).trans_lt ht)
  obtain ⟨i,hi⟩ := factor_deriv hs hF
  have hd := (van_pos N hp.prime hi).mp
    ((Nat.sub_pos_of_lt ((q.high i).trans_lt ht)).trans_le (van_partial N hp.prime hF.ne_zero hi))
  have hu := hf.dvd hF hp hm (hf.deriv i) hd
  exact (partial_smaller hi).not_ge (MvPolynomial.totalDegree_le_of_dvd_of_isDomain hu hi)
end Iris71.Geo
end
end

/- AtlasFixedJet71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open MvPolynomial (support_rename_of_injective)
variable {f : MvPolynomial (Fin 3) Ω}
variable {u v : Submodule Ω (MvPolynomial (Fin 3) Ω)}
abbrev JetRing := MvPolynomial (Fin 3) Ω
abbrev fromJet : JetRing →ₐ[Ω] R := rename (xSlot slots)
abbrev jetCarry := carry fromJet
structure JetLaw (P : Ideal R) (f : JetRing) (b a : ℕ) : Prop where
  prime : Prime (fromJet f)
  equation : jetIdeal P = Ideal.span {f}
  first : ∀ u v, Good u → Good v →
    mixed P [jetCarry u,jetCarry v,S] = b * mixed (jetIdeal P) [u,v]
  second : ∀ u v, Good u → Good v →
    mixed P [jetCarry u,jetCarry v,T] = a * mixed (jetIdeal P) [u,v]
theorem JetLaw.mem {m n : ℕ} (q : JetLaw P f m n) : fromJet f ∈ P := by
  change f ∈ jetIdeal P
  rw [q.equation];exact Ideal.mem_span_singleton_self _
theorem JetLaw.test {m n : ℕ} (q : JetLaw P f m n) (hp : Parent P false)
    (h : Fixed F) : F ∈ P ↔ fromJet f ∣ F := by
  exact ⟨(fixed_jet f).dvd q.prime hp q.mem h,fun hd => P.mem_of_dvd hd q.mem⟩
theorem mixed_fibre (hp : P.IsPrime) (hd : dim P = 3) (hi : dim (jetIdeal P) = 2)
    (hU : Good U) : ∃ b : ℕ, ∀ u v, Good u → Good v →
    mixed P [jetCarry u,jetCarry v,U] = b * mixed (jetIdeal P) [u,v] := by
  obtain ⟨b,hb⟩ := growth_projection hp fromJet (by change dim P ≤ dim (jetIdeal P)+1;rw [hd,hi]) hU
  refine ⟨b,fun u v hu hv => ?_⟩
  have hl : ProperList [u,v] :=
    ((show ProperList [] by simp [ProperList]).cons hv).cons hu
  have hx := hb _ hl (show dim (jetIdeal P) ≤ 2 from hi.le)
  have h₁ : Good (jetCarry u) := carry_good fromJet hu
  have h₂ : Good (jetCarry v) := carry_good fromJet hv
  rw [mixed_perm (I:=P) ((repeat_pair h₂ hU).cons h₁) hd.le
    (((List.Perm.swap U (jetCarry v) []).cons (jetCarry u)).trans
      (List.Perm.swap U (jetCarry u) [jetCarry v]))]
  exact hx
theorem jet_law (hp : Parent P false) : ∃ f b a, JetLaw P f b a := by
  have hd : dim (jetIdeal P) = 2 := hp.jets
  obtain ⟨f,hf,he⟩ := prime_view hp.prime jet_inj
    (show dim (jetIdeal P) + 1 = Fintype.card (Fin 3) by rw [hd,Fintype.card_fin])
  obtain ⟨b,hb⟩ := mixed_fibre hp.prime hp.size hd S_good
  obtain ⟨a,ha⟩ := mixed_fibre hp.prime hp.size hd T_good
  exact ⟨f,b,a,hf,he,hb,ha⟩
end Iris71.Geo
end
end

/- AtlasJetCarry71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open MvPolynomial (support_rename_of_injective)
variable {f : MvPolynomial (Fin 3) Ω}
variable {u v : Submodule Ω (MvPolynomial (Fin 3) Ω)}
abbrev jetBox : Submodule Ω JetRing := paddedBox threeSlots Ω (rest orderBoth limits)
theorem jet_weight (f : JetRing) : wt (jetF slots) (fromJet f) = wt (jetF threeSlots) f := by
  rw [fromJet,wt,support_rename_of_injective jet_inj,Finset.sup_image]
  apply Finset.sup_congr rfl
  intro a ha
  simp only [jetF,Function.comp_apply,Finsupp.mapDomain_apply_of_injective jet_inj]
  rfl
theorem jet_index_weight (f : JetRing) : wt (idxF slots) (fromJet f) = wt (idxF threeSlots) f := by
  rw [fromJet,wt,support_rename_of_injective jet_inj,Finset.sup_image]
  apply Finset.sup_congr rfl
  intro a ha
  simp only [idxF,Function.comp_apply,Finsupp.mapDomain_apply_of_injective jet_inj]
  rfl
theorem fromJet_mem (f : JetRing) (m w : ℕ) :
    fromJet f ∈ boxSpace slots Ω m w ![0,0] ↔
    f ∈ boxSpace threeSlots Ω m w (fun _ => 0) := by
  rw [box_mem slots,box_mem threeSlots,jet_weight,jet_index_weight]
  have hx : ∀ i : Fin 2, wt (seedF slots i) (fromJet f) ≤ ![0,0] i := by
    intro i
    rw [seed_wt]
    fin_cases i
    · exact (fixed_jet f).1.le
    · exact (fixed_jet f).2.le
  simp [hx]
theorem zero_seeds (h : F ∈ boxSpace slots Ω i j ![0,0]) : Fixed F := by
  have hs := ((box_mem slots).mp h).2.2
  have h₃ := hs 0
  have h₄ := hs 1
  rw [seed_wt] at h₃ h₄
  exact ⟨Nat.eq_zero_of_le_zero h₃,Nat.eq_zero_of_le_zero h₄⟩
theorem carry_box (m w : ℕ) : jetCarry (boxSpace threeSlots Ω m w (fun _ => 0)) =
    boxSpace slots Ω m w ![0,0] := by
  ext F
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact (fromJet_mem f m w).mpr hf
  intro hF
  obtain ⟨f,rfl⟩ := (zero_seeds hF).of_jet
  exact ⟨f,(fromJet_mem f m w).mp hF,rfl⟩
theorem jet_box_eq : jetCarry jetBox = «Y» := by
  rw [«Y»,← carry_box]
  congr 1
  unfold jetBox paddedBox
  congr 1
  funext i
  exact Fin.elim0 i
end Iris71.Geo
end
end

/- AtlasFixedArea71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
open MvPolynomial (support_rename_of_injective)
variable {f : MvPolynomial (Fin 3) Ω}
variable {u v : Submodule Ω (MvPolynomial (Fin 3) Ω)}
variable {m : ℕ}
theorem jet_box_good : Good jetBox := padded_good ..
theorem jet_area_eq (hf : f ≠ 0) :
    mixed (Ideal.span {f}) [jetBox,jetBox] = 88024^2 * staticFee slots (fromJet f) := by
  have hs : Sharp jetBox (envelope threeSlots f) f :=
    box_sharp threeSlots (D:=88024) (m:=14448) (by decide) _ hf
  have he : price threeSlots jetBox 2 f = mixed (Ideal.span {f}) [jetBox,jetBox] := by
    unfold price mixed
    rw [hs.symbol (n:=2) (padded_ample threeSlots Ω (rest orderBoth limits)) jet_box_good (envelope_good ..) (by rw [dim_zero_ideal];decide)]
    rfl
  rw [←he,staticFee,jet_weight,jet_index_weight]
  have hu := unit3 (E:=threeSlots) (rest orderBoth limits) hf
  rw [Multi.normalized,base_mass,Dual.V,spaceVolume] at hu
  unfold jetBox
  linarith only [hu]
theorem JetLaw.degreeI_eq (q : JetLaw P f m n) :
    degreeI P = (m:ℚ) * staticFee slots (fromJet f) := by
  have hf : f ≠ 0 := fun h => q.prime.ne_zero (by rw [h,map_zero])
  have h := q.first _ _ jet_box_good jet_box_good
  rw [jet_box_eq,q.equation,jet_area_eq hf] at h
  rw [degreeI,h]
  ring
theorem JetLaw.degreeJ_eq (q : JetLaw P f m n) :
    degreeJ P = (n:ℚ) * staticFee slots (fromJet f) := by
  have hf : f ≠ 0 := fun h => q.prime.ne_zero (by rw [h,map_zero])
  have h := q.second _ _ jet_box_good jet_box_good
  rw [jet_box_eq,q.equation,jet_area_eq hf] at h
  rw [degreeJ,h]
  ring
end Iris71.Geo
end
end

/- IrisGeoDirectFixed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height MvPolynomial
variable {C Z₀ J : Ideal R} {F : R} {d : ℕ}
local notation "v" => MvPolynomial.X
abbrev PairRing := MvPolynomial (Fin 2) Ω
abbrev fromPair : PairRing →ₐ[Ω] R := rename pairVar
theorem pair_inj : Function.Injective pairVar := by intro i j;fin_cases i <;> fin_cases j <;> decide
theorem pair_excludes (f : PairRing) (i : Fin 5) (hi : 2 ≤ i) :
    degreeOf i (fromPair f) = 0 := by
  by_contra h
  obtain ⟨j,_,he⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
  subst i
  fin_cases j <;> revert hi <;> decide
theorem moving_full (q : PlaneLaw Z₀ F d) (hb : 1 ≤ planeB F) : PairFull Z₀ := by
  apply bot_unique
  intro f hf
  rw [Ideal.mem_bot]
  by_contra hn
  have h₁ := (q.test (fromPair f) (pair_excludes f 2 le_rfl)).mp hf
  have h₂ := var_dvd 4 h₁ ((map_ne_zero_iff _ (rename_injective _ pair_inj)).mpr hn)
  rw [pair_excludes f 4 (by decide)] at h₂
  exact (not_le_of_gt hb) h₂
theorem fixed_dimension (hp : C.IsPrime) (he : pEquation ∈ C) (hs : ¬ Nonconstant C 3) :
    dim (jetIdeal C) = dim C := by
  obtain ⟨c,hc⟩ := not_forall_not.mp hs
  obtain ⟨d,hd⟩ := not_forall_not.mp (graph_fourth he hs)
  let e : R →ₐ[Ω] JetRing := aeval ![v 0,v 1,v 2,MvPolynomial.C c,MvPolynomial.C d]
  let f := geomPoint C
  have hf (g : R) : g ∈ C ↔ f g = 0 := by
    rw [← RingHom.mem_ker]
    exact Iff.of_eq (congrArg (fun I => g ∈ I) (ker_geomPoint C).symm)
  have hh : (f.comp fromJet).comp e = f := by
    ext i
    unfold e
    rw [AlgHom.comp_apply,AlgHom.comp_apply,aeval_X]
    fin_cases i
    · exact congrArg f (rename_X _ _)
    · exact congrArg f (rename_X _ _)
    · exact congrArg f (rename_X _ _)
    · rw [hf,map_sub,sub_eq_zero] at hc
      exact (congrArg f (rename_C _ _)).trans hc.symm
    rw [hf,map_sub,sub_eq_zero] at hd
    exact (congrArg f (rename_C _ _)).trans hd.symm
  have heq : (jetIdeal C).comap e = C := by
    ext g
    change fromJet (e g) ∈ C ↔ _
    rw [hf,hf]
    exact iff_of_eq (congrArg (· = 0) (DFunLike.congr_fun hh g))
  have hv := dim_pullback e (hp.comap fromJet)
  rw [show (C.comap fromJet).comap e = C from heq] at hv
  exact (dim_pullback fromJet hp).antisymm hv
theorem pair_transfer (h : jetIdeal J = jetIdeal C) : J.comap fromPair = C.comap fromPair := by
  let e := rename (![0,1] : Fin 2 → Fin 3) (R:=Ω)
  have he : fromJet.comp e = fromPair := by
    ext i
    unfold e
    rw [AlgHom.comp_apply,rename_X,fromJet,rename_X,fromPair,rename_X]
    fin_cases i <;> rfl
  rw [← he]
  exact congrArg (fun I : Ideal JetRing => I.comap e) h
theorem static_drop (h : Parent Z₀ false) (h₀ : PairFull Z₀) (hp : C.IsPrime) (hl : Z₀ ≤ C)
    (hs : ¬ PairFull C) : dim (jetIdeal C) ≤ 1 := by
  have ht : jetIdeal Z₀ < jetIdeal C := by
    refine lt_of_le_of_ne (fun _ hx => hl hx) ?_
    intro he
    exact hs ((pair_transfer he).symm.trans h₀)
  have he := dim_strict (h.prime.comap fromJet) ht (hp.comap fromJet).ne_top
  change dim (jetIdeal C) < dim (jetIdeal Z₀) at he
  have hd : dim (jetIdeal Z₀) = 2 := h.jets
  omega
theorem static_slice (h : Parent Z₀ false) (h₀ : PairFull Z₀) (hp : C.IsPrime) (hl : Z₀ ≤ C)
    (hs : ¬ PairFull C) (hv : J.IsPrime) (hd : dim J = 1) (hj : C ≤ J)
    (he : pEquation ∈ J) (hs' : ¬ Nonconstant J 3) :
    C.comap fromPair = J.comap fromPair := by
  apply pair_transfer
  refine prime_eq_of_dim (hp.comap fromJet) (hv.comap fromJet).ne_top (fun _ hx => hj hx) ?_
  rw [show dim (jetIdeal J) = 1 from (fixed_dimension hv he hs').trans hd]
  exact static_drop h h₀ hp hl hs
end Iris71.Geo.Flow
end
end

/- IrisGeoStaticPlane -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo.Flow
open Atlas71 Atlas71.Multi Koala73.Geometry Iris71.Height MvPolynomial
variable {J : Ideal R} {i : Fin 2}
local notation "v" => MvPolynomial.X
local notation "B₁" => frame 1 1
theorem pair_width (f : PairRing) : planeX (fromPair f) = f.totalDegree := by
  rw [planeX,fromPair,wt,support_rename_of_injective pair_inj,Finset.sup_image,totalDegree]
  apply Finset.sup_congr rfl
  intro m hm
  have hh : Finsupp.mapDomain pairVar m 2 = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply degreeOf_le_iff.mp (pair_excludes f 2 le_rfl).le
    rw [fromPair,support_rename_of_injective pair_inj]
    exact Finset.mem_image_of_mem _ hm
  change Finsupp.mapDomain pairVar m (pairVar 0)+Finsupp.mapDomain pairVar m (pairVar 1)+
    Finsupp.mapDomain pairVar m 2 = m.degree
  rw [Finsupp.mapDomain_apply_of_injective pair_inj,Finsupp.mapDomain_apply_of_injective pair_inj,
      hh,Finsupp.degree_eq_sum,Fin.sum_univ_two,add_zero]
theorem pair_frame : carry fromPair (standard (Fin 2) Ω) ≤ B₁ := by
  rintro _ ⟨f,hf,rfl⟩
  change fromPair f ∈ B₁
  rw [frame,box_mem]
  have hh : planeX (fromPair f) ≤ 1 := by
    rw [pair_width];simpa [standard,mem_restrictTotalDegree] using hf
  refine ⟨hh,?_,?_⟩
  · apply Finset.sup_le
    intro m hm
    have hu := (Finset.le_sup (f:=jetF slots) hm).trans hh
    have hv := degreeOf_le_iff.mp (pair_excludes f 2 le_rfl).le _ hm
    change m 0+m 1+m 2 ≤ 1 at hu
    change m 1+2*m 2 ≤ 1
    omega
  intro j
  rw [seed_wt]
  fin_cases j
  · exact (pair_excludes f 3 (by decide)).le
  exact (pair_excludes f 4 (by decide)).le
theorem pair_dim (h : J.IsPrime) (hd : dim J = 1) (hv : Nonconstant J (pairVar i)) :
    dim (J.comap fromPair) = 1 := by
  have hm := (dim_pullback fromPair h).trans hd.le
  by_contra hn
  have hz : dim (J.comap fromPair) = 0 := by omega
  let T := PairRing ⧸ J.comap fromPair
  let : (J.comap fromPair).IsPrime := h.comap _
  let : Module.Finite Ω T := moduleFinite_of_natDegree_affineHilbertPolynomial_eq_zero hz
  let f := Ideal.Quotient.mkₐ Ω (J.comap fromPair)
  obtain ⟨a,ha⟩ := closed_const (IsIntegral.of_finite Ω (f (v i))).isAlgebraic
  have hh : v i-MvPolynomial.C a ∈ J.comap fromPair := by
    rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,sub_eq_zero]
    exact ha
  apply hv a
  rwa [Ideal.mem_comap,fromPair,map_sub,rename_X,rename_C] at hh
theorem pair_equation (h : J.IsPrime) (hd : dim J = 1)
    (hv : Nonconstant J 0 ∨ Nonconstant J 1) :
    ∃ f : PairRing, fromPair f ≠ 0 ∧ f ∈ J.comap fromPair ∧
      (planeX (fromPair f):ℚ) ≤ mixed J [B₁] := by
  have hi : dim (J.comap fromPair) = 1 := by
    rcases hv with hv|hv
    · exact pair_dim (i:=0) h hd hv
    exact pair_dim (i:=1) h hd hv
  obtain ⟨f,hf,he⟩ := prime_view h pair_inj
    (show dim (J.comap fromPair)+1 = Fintype.card (Fin 2) by rw [hi];decide)
  have hh : J.comap fromPair = Ideal.span {f} := he
  have hn : f ≠ 0 := fun hz => hf.ne_zero (by simp [hz])
  refine ⟨f,hf.ne_zero,by rw [hh];exact Ideal.mem_span_singleton_self _,?_⟩
  have hu := ordinary_deg (J.comap fromPair)
  rw [deg,hi,List.replicate_succ,List.replicate_zero,hh,affineDegree_span_singleton hn] at hu
  obtain ⟨d,hp,hm⟩ := projection_degree h fromPair (hd.trans hi.symm)
  have hb := hm [standard (Fin 2) Ω] (by simpa [ProperList] using standard_good (Fin 2) Ω) (by simp [hi])
  rw [List.map_cons,List.map_nil,hh,hu] at hb
  rw [pair_width]
  apply le_trans _ (mixed_mono (by simp [ProperList]) hd.le
    (carry_good fromPair (standard_good _ _)) (frame_good ..) pair_frame)
  rw [hb]
  exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hp)
end Iris71.Geo.Flow
end
end
end

section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

/- Removing the common divisor before restricting seed variables keeps the
   first mixed degree and allows the surviving seed width to be counted. -/
noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise

variable {σ τ ι κ ν K : Type} [Field K] [Fintype σ] [Fintype τ]
  [Fintype ι] [Fintype κ] [Fintype ν]
variable {V : Submodule K (MvPolynomial σ K)} {c f : MvPolynomial σ K}
variable {E : (Fin 3 ⊕ ι) ≃ σ} {F : (Fin 3 ⊕ κ) ≃ τ}
variable {e : (τ ⊕ ν) ≃ σ} {j : (κ ⊕ ν) ≃ ι}

theorem Primitive.projected [Infinite K] (h : Primitive V) (e : (τ ⊕ ν) ≃ σ) :
    Primitive (enlarge (liftSystem (Param K ν) (generic e K) V)) := by
  intro x hx
  letI : Infinite (Param K ν) := Infinite.of_injective (algebraMap K (Param K ν))
    (algebraMap K _).injective
  let π := generic e K
  obtain ⟨a,y,ha,he,hd⟩ := (restricted e K).clear hx.ne_zero
  have aux (g : MvPolynomial σ K) (hg : g ≠ 0) (hu : x ∣ π g) :
      ∃ p : MvPolynomial σ K, Prime p ∧ x ∣ π p ∧ p ∣ g := by
    induction g using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact (hg rfl).elim
    | h₂ u hh => exact (hx.not_isUnit (isUnit_of_dvd_unit hu (hh.map π))).elim
    | h₃ u p h0 hp ih =>
      rw [map_mul] at hu
      rcases hx.dvd_or_dvd hu with he|he
      · exact ⟨p,hp,he,dvd_mul_right _ _⟩
      obtain ⟨b,hb,hb',hb''⟩ := ih h0 he
      exact ⟨b,hb,hb',hb''.trans (dvd_mul_left _ _)⟩
  obtain ⟨p,hp,hx',hp'⟩ := aux a ha (show x ∣ π a from ⟨y,he⟩)
  obtain ⟨g,hg,hn⟩ := h p hp
  refine ⟨π g,change_enlarged _ hg,?_⟩
  intro hd'
  have ht : Ideal.span {x} ≠ ⊤ := (Ideal.isPrime_span_singleton_of_prime hx).ne_top
  exact hn (incident_dvd e hp ht (Ideal.mem_span_singleton.mpr hx')
    (((map_dvd π hp').trans hd).trans hd'))

theorem lift_multiple {L : Type} [Field L] [Algebra K L]
    (π : MvPolynomial σ K →ₐ[K] MvPolynomial τ L) :
    liftSystem L π (multiple c V) = multiple (π c) (liftSystem L π V) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
    exact ⟨π g,change_mem L π hg,(map_mul π c g).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hm : liftSystem L π V ≤ discount (liftSystem L π (multiple c V)) (π c) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g,hg,rfl⟩
      change π c * π g ∈ liftSystem L π (multiple c V)
      rw [← map_mul]
      exact change_mem L π (show c*g ∈ multiple c V from ⟨g,hg,rfl⟩)
    exact hm hx

theorem enlarge_multiple :
    enlarge (multiple c V) = multiple c (enlarge V) := by
  apply le_antisymm
  · apply enlarge_le
    rintro _ ⟨g,hg,rfl⟩ u hu
    exact ⟨g*monomial u 1,enlarged hg hu,(mul_assoc c g _).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hm : enlarge V ≤ discount (enlarge (multiple c V)) c := by
      apply enlarge_le
      intro g hg u hu
      change c*(g*monomial u 1) ∈ enlarge (multiple c V)
      rw [← mul_assoc]
      exact enlarged (show c*g ∈ multiple c V from ⟨g,hg,rfl⟩) hu
    exact hm hx

theorem Stage.first_primitive {A : ι → ℕ} {n : ℕ} {d : ℕ → ℕ}
    (p : Stage (paddedBox E K A) (multiple c V) ⊥ (n+2) d)
    (hc : c ≠ 0) [Module.Finite K V] (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains E V f) [Infinite K] :
    price E (paddedBox E K A) (n+1) f = (d 1:ℚ) := by
  have hn : V ≠ ⊥ := by
    intro hz
    rw [hz,Submodule.mem_bot] at hf
    exact ht.1 hf
  have := p.good.2
  have motion : Motion (paddedBox E K A) V ⊥ (n+2) d := by
    unfold Motion
    rw [← ranks_multiple hc]
    exact p.motion
  have q := Stage.initial p.good p.ample hn p.dim_le motion p.positive
  obtain ⟨⟨g,hg⟩,htg,hz,hu⟩ := ((general_attain E hn).and
    (general_filtered q.ample q.good q.free)).choose
  have hfree := hpr.free htg.1
  have hstep := hu.rank hz hg
  rw [bot_sup_eq] at hstep
  have hcap := box_sharp E (m:=14448) (D:=88024) (by decide) (fun i => A i + 1) htg.1
  have hb := hz.cut_dim q.dim_le
  rw [bot_sup_eq] at hb
  obtain ⟨htd,hval⟩ := (q.advance hfree hb hstep).dim_deg
  rw [deg,htd,mixed] at hval
  rw [price,ht.eq hf htg hg,mixed,hcap.symbol q.ample q.good (envelope_good E _) q.dim_le]
  exact hval
end Atlas71.Multi
end

noncomputable section
namespace Atlas71.Multi
open Module Finset MvPolynomial Koala73.Geometry
open scoped Classical Pointwise
variable {σ τ ι κ ν K : Type} [Field K] [Fintype σ] [Fintype τ]
  [Fintype ι] [Fintype κ] [Fintype ν]
variable {V : Submodule K (MvPolynomial σ K)} {c f : MvPolynomial σ K}
variable {E : (Fin 3 ⊕ ι) ≃ σ} {F : (Fin 3 ⊕ κ) ≃ τ}
variable {e : (τ ⊕ ν) ≃ σ} {j : (κ ⊕ ν) ≃ ι}

def allOnce (τ : Type) [Fintype τ] : τ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => 1)

theorem allOnce_val (i : τ) : allOnce τ i = 1 := rfl

theorem Aligned.padded_witness (h : Aligned E F e j) (hf : f ∈ V)
    (ht : Attains E V f) :
    ∃ g ∈ enlarge (liftSystem (Param K ν) (generic e K) V),
      Attains F (enlarge (liftSystem (Param K ν) (generic e K) V)) g ∧
      wt (jetF F) g = wt (jetF E) f + 3 ∧
      wt (idxF F) g = wt (idxF E) f + 3 ∧
      ∀ i, wt (seedF F i) g = wt (seedF E (j (.inl i))) f + 1 := by
  let a := generic e K f
  let b : MvPolynomial τ (Param K ν) := monomial (allOnce τ) 1
  have ha : a ≠ 0 := (map_ne_zero_iff _ (generic_injective e K)).mpr ht.1
  have hb : b ≠ 0 := by
    apply support_nonempty.mp
    simp [b,support_monomial]
  have hj : wt (jetF F) (a*b) = wt (jetF E) f + 3 := by
    rw [← h.jet_wt f]
    change wt _ (a*b) = wt _ a + _
    unfold wt
    rw [sup_weight_mul_field _ (jetF_add F) ha hb]
    simp [b,support_monomial,jetF,allOnce_val]
  have hi : wt (idxF F) (a*b) = wt (idxF E) f + 3 := by
    rw [← h.idx_wt f]
    change wt _ (a*b) = wt _ a + _
    unfold wt
    rw [sup_weight_mul_field _ (idxF_add F) ha hb]
    simp [b,support_monomial,idxF,allOnce_val]
  have hs (i : κ) : wt (seedF F i) (a*b) = wt (seedF E (j (.inl i))) f + 1 := by
    rw [← h.seed_wt f i]
    change wt _ (a*b) = wt _ a + _
    unfold wt
    rw [sup_weight_mul_field _ (seedF_add F i) ha hb]
    simp [b,support_monomial,seedF,allOnce_val]
  refine ⟨a*b,enlarged (change_mem _ _ hf) (fun i => (allOnce_val i).le),
    ⟨mul_ne_zero ha hb,?_⟩,hj,hi,hs⟩
  unfold envelope
  rw [hj,hi]
  exact box_enlarge F (h.box_le ht.2) le_rfl le_rfl (fun i => (hs i).symm.le)

theorem LayerData.first_width {A : κ → ℕ} {n : ℕ} {d : ℕ → ℕ} {R : ℚ}
    (h : Aligned E F e j) (hc : c ≠ 0) (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains E V f) [Infinite K]
    (p : LayerData F A (liftSystem (Param K ν) (generic e K) (multiple c V)) (n+2) R d) :
    ∃ g : MvPolynomial τ (Param K ν), g ≠ 0 ∧
      price F (paddedBox F (Param K ν) A) (n+1) g = (d 1:ℚ) ∧
      wt (jetF F) g = wt (jetF E) f + 3 ∧
      wt (idxF F) g = wt (idxF E) f + 3 ∧
      ∀ i, wt (seedF F i) g = wt (seedF E (j (.inl i))) f + 1 := by
  letI : Infinite (Param K ν) := Infinite.of_injective (algebraMap K (Param K ν))
    (algebraMap K _).injective
  obtain ⟨g,hg,hg',hrest⟩ := h.padded_witness hf ht
  have := (envelope_good F g).2
  have : Module.Finite (Param K ν) (enlarge (liftSystem (Param K ν) (generic e K) V)) :=
    Submodule.finiteDimensional_of_le hg'.2
  have hs := p.stage
  rw [lift_multiple,enlarge_multiple] at hs
  exact ⟨g,hg'.1,hs.first_primitive ((map_ne_zero_iff _ (generic_injective e K)).mpr hc)
    (hpr.projected e) hg hg',hrest⟩
end Atlas71.Multi
end

noncomputable section
namespace Atlas71.Multi
open Module MvPolynomial Koala73.Geometry
open scoped Classical
variable {σ ι K : Type} [Field K] [Fintype σ] [Fintype ι]
variable {V : Submodule K (MvPolynomial σ K)} {c : MvPolynomial σ K}
variable {E : (Fin 3 ⊕ ι) ≃ σ} {A : ι → ℕ}

theorem rank_multiple_eq (hc : c ≠ 0) :
    finrank K (multiple c V) = finrank K V := by
  have hi : Function.Injective (LinearMap.mulLeft K c) := fun _ _ h => mul_left_cancel₀ hc h
  exact (Submodule.equivMapOfInjective _ hi V).symm.finrank_eq

theorem LayerData.full_rank {n : ℕ} {d : ℕ → ℕ} {r : ℚ} [Infinite K]
    (h : LayerData E A V n r d) (ord : MonomialOrder σ) (hv : V ≤ boxSpace E K 88021 28892 A) :
    6 * (finrank K V:ℚ) / (92151602049024 * ∏ i, ((A i:ℚ)+1)) ≤ ratio d n := by
  have hn : V ≠ ⊥ := by
    intro hz
    exact h.pos (bot_unique (enlarge_le (by
      intro f hf u _
      rw [hz,Submodule.mem_bot] at hf
      simp [hf])))
  obtain ⟨e,he⟩ := data_exists ord h.size hv hn le_rfl
  obtain ⟨a,ha⟩ := h.stage.motion 0 n (zero_add _)
  obtain ⟨b,hb⟩ := he.stage.motion 0 n (zero_add _)
  have hn' : d n = e n := by
    exact_mod_cast (ha (a+b) (a+b) (by omega) (by omega)).symm.trans
      (hb (a+b) (a+b) (by omega) (by omega))
  rw [ratio,hn',h.volume,← he.volume]
  exact he.bound
end Atlas71.Multi
end

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance crossInf1 : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
local instance crossInf2 : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}

theorem transverse_width (hc : c ≠ 0) (hpr : Primitive V)
    (hf : f ∈ V) (ht : Attains slots V f)
    (q : LayerData threeSlots (rest orderBoth limits)
      (liftSystem (Generic 2) (generic slots Ω) (multiple c V)) 3 r d)
    (p : LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) (multiple c V)) 4 r e) :
    4*ratio e 1 - 3*ratio d 1 = ((wt (seedF slots 1) f : ℚ)+1)/277200 := by
  obtain ⟨a,ha,ha',haj,hai,_⟩ := LayerData.first_width (n:=1) alignBoth hc hpr hf ht q
  obtain ⟨b,hb,hb',hbj,hbi,hbs⟩ := LayerData.first_width (n:=2) alignS hc hpr hf ht p
  have ht₃ := unit3 (E:=threeSlots) (rest orderBoth limits) ha
  have ht₄ := unit4 (E:=fourSlots) (rest orderS limits) hb
  have hd : d 0 = spaceMass 3 (rest orderBoth limits) := q.volume
  have he : e 0 = spaceMass 4 (rest orderS limits) := p.volume
  have hi : orderS (.inl 0) = 1 := rfl
  have hl : rest orderS limits 0 = 277199 := rfl
  rw [ha',haj,hai,← hd] at ht₃
  rw [hb',hbj,hbi,hbs 0,hi,hl,← he] at ht₄
  unfold Atlas71.Multi.normalized at ht₃ ht₄
  unfold ratio
  push_cast at ht₄
  rw [mul_div_right_comm] at ht₃ ht₄
  linarith only [ht₃,ht₄]
end Iris71.Geo
end

noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
local instance crossInf3 : Infinite (Generic 2) := Infinite.of_injective _ (algebraMap Ω (Generic 2)).injective
variable {U V : System} {c f : R} {r : ℚ} {d e : ℕ → ℕ}

theorem transverse_count (hc : c ≠ 0) [Module.Finite Ω V]
    (hf : f ∈ V) (ht : Attains slots V f)
    (hv : V ≤ boxSpace slots Ω 88021 28892 limits) :
    finrank Ω (multiple c V) ≤ 3612000*(wt (seedF slots 1) f+1) *
      finrank (Generic 2) (liftSystem (Generic 2) (generic slots Ω) (multiple c V)) := by
  have h := alignBoth.rank MonomialOrder.lex ht.2
  rw [rank_multiple_eq hc,lift_multiple,
    rank_multiple_eq ((map_ne_zero_iff _ (generic_injective slots Ω)).mpr hc)]
  refine h.trans (Nat.mul_le_mul_right _ ?_)
  rw [Fin.prod_univ_two]
  change (wt (seedF slots 0) f+1)*(wt (seedF slots 1) f+1) ≤ _
  have hs : wt (seedF slots 0) f ≤ 3611999 := ((box_mem slots).mp (hv hf)).2.2 0
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hs)

theorem transverse_rank
    (hv : U ≤ boxSpace slots Ω 88021 28892 limits)
    (hr : r ≤ 6 * (finrank Ω U:ℚ) / (92151602049024 * ∏ u, ((limits u:ℚ)+1)))
    (q : LayerData threeSlots (rest orderBoth limits)
      (liftSystem (Generic 2) (generic slots Ω) U) 3 r d)
    (p : LayerData fourSlots (rest orderS limits)
      (liftSystem (Generic 1) (generic slotsS Ω) U) 4 r e) :
    r ≤ min 1 (4*p.four.r₁-3*q.three.r₁)*q.three.r₃ := by
  have hn : U ≠ ⊥ := by
    intro hz
    have hh : liftSystem (Generic 2) (generic slots Ω) U = ⊥ := by simp [liftSystem,hz]
    apply q.pos
    rw [hh]
    exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
  obtain ⟨c,hc,hdiv,hpr⟩ := split_content hn
  let V := discount U c
  have hV : V ≤ boxSpace slots Ω 88021 28892 limits :=
    fun _ h => divide_box slots hc (hv h)
  have := (box_good slots Ω 88021 28892 limits).2
  have : Module.Finite Ω V := Submodule.finiteDimensional_of_le hV
  obtain ⟨⟨f,hf⟩,ht⟩ := (general_attain slots (show V ≠ ⊥ from discount_ne hn hdiv)).choose
  have he : multiple c V = U := multiple_discount U hdiv
  have hw := transverse_width (d:=d) (e:=e) (r:=r) hc hpr hf ht
    (by rw [he];exact q) (by rw [he];exact p)
  have hc' := transverse_count hc hf ht hV
  rw [he] at hc'
  have hm := q.full_rank MonomialOrder.lex (alignBoth.box_le hv)
  have ht' : wt (seedF slots 1) f ≤ 277199 := ((box_mem slots).mp (hV hf)).2.2 1
  have hl : ((wt (seedF slots 1) f:ℚ)+1)/277200 ≤ 1 := by
    have : (wt (seedF slots 1) f:ℚ) ≤ 277199 := by exact_mod_cast ht'
    linarith
  change r ≤ min 1 (4*ratio e 1 - 3*ratio d 1)*ratio d 3
  rw [hw,min_eq_right hl]
  refine hr.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hm (by positivity)))
  have hh := Nat.cast_le (α:=ℚ) |>.mpr hc'
  norm_num [Fin.prod_univ_two,limits] at hh ⊢
  linarith only [hh]
end Iris71.Geo
end
end
end

section
section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasStaticCount71 -/
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Atlas71.Static
open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_zero emb45Exp_single toGeo5 proj54 proj54_toGeo5
  ext5 mem_ext5_iff affineHilbertFunction_ext5_eq LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le
  dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7014.Bezout4Cap
open K1_13_6 (GeoField)
open scoped Polynomial BigOperators TensorProduct Pointwise
noncomputable section
open Koala7000.StaticDiff
abbrev T7000 : ℕ := 178363
def Cstat (k : ℕ) : ℕ :=
  max (4 * k) (2 + (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k))
theorem Cstat_upper {k : ℕ} (hk : k ≤ 136504) : Cstat k ≤ 546500 := by
  unfold Cstat
  apply max_le
  · omega
  have hd : 0 < T7000 - k := by unfold T7000;omega
  have hh := (Nat.div_lt_iff_lt_mul hd).mpr (show 2*k*(n7000-T7000)+(T7000-k)-1 <
      546499*(T7000-k) by unfold T7000 n7000;omega)
  omega
structure Data71 where
  overhead : ℕ
  word : I → K
structure Decode (M : Data71) (Γ : Finset K) where
  scalar : K → Polynomial K
  distinct : Set.InjOn scalar (Γ : Set K)
  degree : ∀ z ∈ Γ, (scalar z).natDegree ≤ b7000 + M.overhead
  hits : ∀ z ∈ Γ, T7000 ≤ (univ.filter fun i : I => (scalar z).eval (node i) = M.word i).card
def staticJetPoint (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (γ : K) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, ι sL.derivative, ι (hasse2 sL), 0]
lemma staticJetPoint_injOn (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) : Set.InjOn (staticJetPoint M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [staticJetPoint, Matrix.cons_val_zero] at h0
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
theorem curve_proper_cut_count (M : Data71) {Γ : Finset K}
    (_F : Decode M Γ) {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {c : Class4} (_hc : Chamber4 c.1) {D : Poly4} (hD : HasCap4 D c) (hprop : D ∉ C)
    (pt : K → Fin 4 → BaseField) (hinj : Set.InjOn pt (Γ : Set K))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ))
    (honD : ∀ γ ∈ Γ_C, MvPolynomial.eval (pt γ) D = 0) :
    (Γ_C.card : ℚ) ≤ curveDeg4 C c := by
  classical
  let cs : Fin 4 → Class4 := ![c, unitClass4, unitClass4, unitClass4]
  have hcov : CoversCoords4 cs := coversCoords4_of_unit (i := 1) (by simp [cs, leClass4, leCap4, unitClass4, unitCap4])
  have hdiv := divisorBound4_poly4 hcov C ∅ 0 hP (by simp) (by simpa using hdim) D
    (by simpa [cs] using hD) hprop Γ_C (fun γ => pointKer4 (pt γ)) (fun _ => 1)
    (fun a ha b hb heq => hinj (hsub ha) (hsub hb) (pointKer4_injective heq))
    (fun γ hγ => point_component4_poly4 hP hdim (honC γ hγ) hprop (honD γ hγ))
  have hsum : ∑ γ ∈ Γ_C, ((1 : ℕ) : ℚ) * mixedDeg4 cs (pointKer4 (pt γ)) ∅ = (Γ_C.card : ℚ) := by
    simp [mixedDeg4_pointKer4]
  rw [hsum] at hdiv
  simpa [cs, curveDeg4] using hdiv
def lowerJetPoint (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (γ : K) : Fin 4 → BaseField :=
  let ι := algebraMap (Polynomial L) BaseField
  let sL := liftPoly (F.scalar γ)
  ![ι sL, ι sL.derivative, 0, 0]
lemma lowerJetPoint_injOn (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) : Set.InjOn (lowerJetPoint M F) (Γ : Set K) := by
  intro a ha b hb heq
  have h0 := congrFun heq 0
  dsimp only [lowerJetPoint, Matrix.cons_val_zero] at h0
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField h0
  exact F.distinct ha hb (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
lemma eval_lowerJetPoint_eq_static (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (γ : K) {f : Poly4}
    (hZ : IsZFree f) (hE : ∀ m ∈ f.support, m 2 = 0) :
    MvPolynomial.eval (lowerJetPoint M F γ) f = MvPolynomial.eval (staticJetPoint M F γ) f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  fin_cases i
  · rfl
  · rfl
  · change lowerJetPoint M F γ 2 ^ m 2 = staticJetPoint M F γ 2 ^ m 2
    rw [hE m hm, pow_zero, pow_zero]
  · change lowerJetPoint M F γ 3 ^ m 3 = staticJetPoint M F γ 3 ^ m 3
    rw [hZ m hm, pow_zero, pow_zero]
theorem static_curve_count_constY (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) {C : Ideal Poly4} {c : BaseField}
    (hY : MvPolynomial.X 0 - MvPolynomial.C c ∈ C)
    (pt : K → Fin 4 → BaseField)
    (hpt0 : ∀ γ ∈ Γ, pt γ 0 = algebraMap (Polynomial L) BaseField (liftPoly (F.scalar γ)))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ)) :
    Γ_C.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  have h1 := RingHom.mem_ker.mp (honC a ha hY)
  have h2 := RingHom.mem_ker.mp (honC b hb hY)
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_eq_zero] at h1 h2
  rw [hpt0 a (hsub ha)] at h1
  rw [hpt0 b (hsub hb)] at h2
  have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
    IsFractionRing.injective (Polynomial L) BaseField (h1.trans h2.symm)
  exact F.distinct (hsub ha) (hsub hb)
    (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL)
theorem static_curve_count_gen (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 980 ≤ M.overhead) (hhi : M.overhead ≤ 5433)
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : Poly4} (hRcap : HasCap4 R (P, 0)) (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0)
    (hRinC : R ∈ C) (hsep_nC : sepH h R ∉ C)
    (pt : K → Fin 4 → BaseField)
    (hinj : Set.InjOn pt (Γ : Set K))
    (heval_eq : ∀ γ ∈ Γ, ∀ f : Poly4, IsZFree f → (h = 1 → ∀ m ∈ f.support, m 2 = 0) →
      MvPolynomial.eval (pt γ) f = MvPolynomial.eval (staticJetPoint M F γ) f)
    (hdeg_pos : 1 ≤ curveDeg4 C (P, 0))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (pt γ)) :
    (Γ_C.card : ℚ) ≤ (Cstat (b7000 + M.overhead) : ℚ) * curveDeg4 C (P, 0) := by
  classical
  set m := M.overhead
  set k := b7000 + m
  have hkT : k < T7000 := by dsimp only [k, m, b7000, T7000]; omega
  have hkp : k < p7000 := by dsimp only [k, m, b7000, p7000]; omega
  have hk3 : 3 ≤ k := by dsimp only [k, m, b7000]; omega
  have hRZ : IsZFree R := isZFree_of_hasCap4 hRcap
  have hsepCap : HasCap4 (sepH h R) (P, 0) := by
    rcases P with ⟨d, t, u, w⟩
    rcases hh with rfl | rfl
    · exact hasCap4_mono (leClass4_mk (by omega) (by omega) le_rfl (by omega) le_rfl) (hasCap4_sepH_1 hRcap)
    · exact hasCap4_mono (leClass4_mk (by omega) (by omega) (by omega) (by omega) le_rfl) (hasCap4_sepH_2 hRcap)
  have hsepZ : IsZFree (sepH h R) := isZFree_sepH h hRZ
  have hsepE : h = 1 → ∀ m ∈ (sepH h R).support, m 2 = 0 := fun h1 => by
    subst h1; simp only [sepH, ↓reduceIte]; exact EFree_pderiv (hRE rfl) 1
  let Γ_bad := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) (sepH h R) = 0
  let Γ_good := Γ_C.filter fun γ => MvPolynomial.eval (pt γ) (sepH h R) ≠ 0
  have hcard_split : Γ_C.card = Γ_bad.card + Γ_good.card := by
    have := Finset.card_filter_add_card_filter_not
      (s := Γ_C) (p := fun γ => MvPolynomial.eval (pt γ) (sepH h R) = 0)
    simpa [Γ_bad, Γ_good] using this.symm
  have hbad_le : (Γ_bad.card : ℚ) ≤ curveDeg4 C (P, 0) :=
    curve_proper_cut_count M F hP hdim hCh hsepCap hsep_nC pt hinj
      ((Finset.filter_subset _ _).trans hsub)
      (fun γ hγ => honC γ (Finset.mem_filter.mp hγ).1)
      (fun γ hγ => (Finset.mem_filter.mp hγ).2)
  have hdeg_s : ∀ γ ∈ Γ, (F.scalar γ).natDegree ≤ k := F.degree
  have hhits_s := F.hits
  have hnn : 0 ≤ curveDeg4 C (P, 0) := le_trans (by norm_num) hdeg_pos
  rcases Finset.eq_empty_or_nonempty Γ_good with hge | ⟨γ_ex, hγ_ex⟩
  · rw [hcard_split, hge, Finset.card_empty, add_zero]
    have h1C : (1 : ℚ) ≤ (Cstat k : ℚ) := by
      have : 1 ≤ Cstat k := le_trans (by omega : 1 ≤ 4 * k) (le_max_left _ _)
      exact_mod_cast this
    calc (Γ_bad.card : ℚ) ≤ 1 * curveDeg4 C (P, 0) := by simpa using hbad_le
      _ ≤ (Cstat k : ℚ) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right h1C hnn
  · have hfib : ∀ i : I, (∃ γ ∈ Γ_good, (F.scalar γ).eval (node i) ≠ M.word i) →
        ((Γ_good.filter fun γ => (F.scalar γ).eval (node i) = M.word i).card : ℚ) ≤
          (2 * k : ℚ) * curveDeg4 C (P, 0) := by
      intro i ⟨γ0, hγ0, hmiss⟩
      let Q := taylorCut h R k (nodeL i) (algebraMap K L (M.word i))
      have hQ_cap : HasCap4 Q (scaleClass4 (2 * k) (P, 0)) :=
        hasCap4_taylorCut hCh h hh hact hRcap k hk3 _ _
      have hQZ : IsZFree Q := isZFree_taylorCut h hRZ k _ _
      have hQE : h = 1 → ∀ m ∈ Q.support, m 2 = 0 := by
        intro h1; subst h1
        have hQE_cd : ∀ r, ∀ m ∈ (clearedDeriv 1 R k r).support, m 2 = 0 := by
          intro r m hm
          have hE0 : ∀ n ∈ (MvPolynomial.X (0 : Fin 4) : Poly4).support, n 2 = 0 := by
            intro n hn; rw [MvPolynomial.support_X, Finset.mem_singleton] at hn; subst hn
            exact Finsupp.single_eq_of_ne (by decide)
          have hE1 : ∀ n ∈ (MvPolynomial.X (1 : Fin 4) : Poly4).support, n 2 = 0 := by
            intro n hn; rw [MvPolynomial.support_X, Finset.mem_singleton] at hn; subst hn
            exact Finsupp.single_eq_of_ne (by decide)
          have hEpow : ∀ e, ∀ n ∈ (sepH 1 R ^ e).support, n 2 = 0 := by
            intro e
            induction e with
            | zero =>
              intro n hn
              rw [pow_zero, show (1 : Poly4) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hn
              have := MvPolynomial.support_C_subset hn; rw [Finset.mem_singleton] at this; subst this; rfl
            | succ e ihe =>
              intro n hn; rw [pow_succ] at hn
              obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
              simp [ihe m1 hm1, hsepE rfl m2 hm2]
          unfold clearedDeriv at hm
          split_ifs at hm
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, hE0 m2 hm2]
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, hE1 m2 hm2]
          · exfalso; omega
          · obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
            simp [hEpow _ m1 hm1, EFree_num1 (hRE rfl) _ m2 hm2]
        intro m hm
        unfold Q taylorCut at hm
        rw [sub_eq_add_neg] at hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1' | h2'
        · have hsumE : ∀ (s : Finset ℕ) (f : ℕ → Poly4),
              (∀ r ∈ s, ∀ n ∈ (f r).support, n 2 = 0) → ∀ n ∈ (∑ r ∈ s, f r).support, n 2 = 0 := by
            intro s f hf
            induction s using Finset.induction_on with
            | empty => intro n hn; simp at hn
            | insert a s ha ihs =>
              intro n hn; rw [Finset.sum_insert ha] at hn
              rcases Finset.mem_union.mp (MvPolynomial.support_add hn) with ha' | hs'
              · exact hf a (Finset.mem_insert_self a s) n ha'
              · exact ihs (fun r hr => hf r (Finset.mem_insert_of_mem hr)) n hs'
          refine hsumE _ _ (fun r _ n hn => ?_) m h1'
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
          have := MvPolynomial.support_C_subset hm1; rw [Finset.mem_singleton] at this; subst this
          simp [hQE_cd r m2 hm2]
        · rw [MvPolynomial.support_neg] at h2'
          obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ h2')
          have := MvPolynomial.support_C_subset hm1; rw [Finset.mem_singleton] at this; subst this
          have hEpow : ∀ e, ∀ n ∈ (sepH 1 R ^ e).support, n 2 = 0 := by
            intro e
            induction e with
            | zero =>
              intro n hn
              rw [pow_zero, show (1 : Poly4) = MvPolynomial.C 1 from (map_one MvPolynomial.C).symm] at hn
              have := MvPolynomial.support_C_subset hn; rw [Finset.mem_singleton] at this; subst this; rfl
            | succ e ihe =>
              intro n hn; rw [pow_succ] at hn
              obtain ⟨m1, hm1, m2, hm2, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hn)
              simp [ihe m1 hm1, hsepE rfl m2 hm2]
          simp [hEpow _ m2 hm2]
      have hQ_eval : ∀ γ ∈ Γ_good,
          MvPolynomial.eval (pt γ) Q =
            MvPolynomial.eval (pt γ) (sepH h R) ^ (2 * (k - h) - 1) *
              algebraMap (Polynomial L) BaseField
                (Polynomial.C ((liftPoly (F.scalar γ)).eval (nodeL i) - algebraMap K L (M.word i))) := by
        intro γ hγ
        have hγΓ : γ ∈ Γ := hsub (Finset.mem_filter.mp hγ).1
        rw [heval_eq γ hγΓ Q hQZ hQE, heval_eq γ hγΓ (sepH h R) hsepZ hsepE]
        have hR0 : MvPolynomial.eval (polyJetPoint (liftPoly (F.scalar γ))) R = 0 := by
          have := RingHom.mem_ker.mp (honC γ (Finset.mem_filter.mp hγ).1 hRinC)
          rw [heval_eq γ hγΓ R hRZ hRE] at this
          simpa [staticJetPoint, polyJetPoint] using this
        have hdegL : (liftPoly (F.scalar γ)).natDegree ≤ k := by
          rw [liftPoly, Polynomial.natDegree_map]; exact hdeg_s γ hγΓ
        simpa [staticJetPoint, polyJetPoint, Q] using
          eval_taylorCut h hh hRZ hRE (by omega) hkp (nodeL i) (algebraMap K L (M.word i))
            (liftPoly (F.scalar γ)) hdegL hR0
      have hQ_nC : Q ∉ C := by
        intro hQinC
        have h0 : MvPolynomial.eval (pt γ0) Q = 0 :=
          RingHom.mem_ker.mp (honC γ0 (Finset.mem_filter.mp hγ0).1 hQinC)
        rw [hQ_eval γ0 hγ0] at h0
        have hS0 : MvPolynomial.eval (pt γ0) (sepH h R) ≠ 0 :=
          (Finset.mem_filter.mp hγ0).2
        have hdiff0 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hS0)
        have hC0 : Polynomial.C ((liftPoly (F.scalar γ0)).eval (nodeL i) - algebraMap K L (M.word i)) = 0 :=
          IsFractionRing.injective (Polynomial L) BaseField (by simpa using hdiff0)
        have hsub0 : (liftPoly (F.scalar γ0)).eval (nodeL i) - algebraMap K L (M.word i) = 0 :=
          Polynomial.C_eq_zero.mp hC0
        have hev : (liftPoly (F.scalar γ0)).eval (nodeL i) = algebraMap K L ((F.scalar γ0).eval (node i)) := by
          rw [liftPoly, nodeL, Polynomial.eval_map_apply]
        rw [hev, sub_eq_zero] at hsub0
        exact hmiss ((algebraMap K L).injective hsub0)
      have hcut := curve_proper_cut_count M F hP hdim (chamber4_scale hCh (2 * k)) hQ_cap hQ_nC
        pt hinj (Γ_C := Γ_good.filter fun γ => (F.scalar γ).eval (node i) = M.word i)
        ((Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans hsub))
        (fun γ hγ => honC γ (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1)
        (fun γ hγ => by
          have hγg := (Finset.mem_filter.mp hγ).1
          have hhit : (F.scalar γ).eval (node i) = M.word i := (Finset.mem_filter.mp hγ).2
          rw [hQ_eval γ hγg]
          have hev : (liftPoly (F.scalar γ)).eval (nodeL i) = algebraMap K L (M.word i) := by
            rw [liftPoly, nodeL, Polynomial.eval_map_apply, hhit]
          rw [hev, sub_self, map_zero, map_zero, mul_zero])
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hcut.trans_eq (curveDeg4_scale hdim hCh (c := (P, 0)) (2 * k))
    let dNat : ℕ := ⌊(2 * k : ℚ) * curveDeg4 C (P, 0)⌋₊
    have hinc := incidence_bound hkT M.word F.scalar
      (F.distinct.mono ((Finset.filter_subset _ _).trans hsub))
      (fun γ hγ => hdeg_s γ (hsub (Finset.mem_filter.mp hγ).1))
      (fun γ hγ => hhits_s γ (hsub (Finset.mem_filter.mp hγ).1))
      dNat (fun i hi => Nat.le_floor (hfib i hi))
    have hincQ : ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ) ≤
        ((n7000 - T7000 : ℕ) : ℚ) * ((2 * k : ℚ) * curveDeg4 C (P, 0)) := by
      have h1 : (((T7000 - k) * (Γ_good.card - 1) : ℕ) : ℚ) ≤ (((n7000 - T7000) * dNat : ℕ) : ℚ) := by
        exact_mod_cast hinc
      push_cast at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Nat.floor_le (mul_nonneg (by positivity : (0 : ℚ) ≤ (2 * k : ℚ)) hnn)) (Nat.cast_nonneg _))
    have hpos_g : 1 ≤ Γ_good.card := Finset.card_pos.mpr ⟨γ_ex, hγ_ex⟩
    have hTpos : (0 : ℚ) < ((T7000 - k : ℕ) : ℚ) := by exact_mod_cast (show 0 < T7000 - k by omega)
    have hceil_le : ((2 * k * (n7000 - T7000) : ℕ) : ℚ) ≤
        (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * ((T7000 - k : ℕ) : ℚ) := by
      have hnat : 2 * k * (n7000 - T7000) ≤
          (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) * (T7000 - k) := by
        have hD : 0 < T7000 - k := by omega
        have hdm := Nat.div_add_mod (2 * k * (n7000 - T7000) + (T7000 - k) - 1) (T7000 - k)
        have hmod := Nat.mod_lt (2 * k * (n7000 - T7000) + (T7000 - k) - 1) hD
        rw [Nat.mul_comm] at hdm
        omega
      exact_mod_cast hnat
    have hCstat_ge : (2 : ℚ) + (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) ≤
        (Cstat k : ℚ) := by
      exact_mod_cast (le_max_right (4 * k) (2 + (2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k)))
    have hgood_le : ((Γ_good.card - 1 : ℕ) : ℚ) ≤
        (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by
      have hmul : ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ) ≤
          ((T7000 - k : ℕ) : ℚ) *
            ((((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0)) := by
        calc ((T7000 - k : ℕ) : ℚ) * ((Γ_good.card - 1 : ℕ) : ℚ)
            ≤ ((n7000 - T7000 : ℕ) : ℚ) * ((2 * k : ℚ) * curveDeg4 C (P, 0)) := hincQ
          _ = ((2 * k * (n7000 - T7000) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by push_cast; ring
          _ ≤ ((((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) *
                ((T7000 - k : ℕ) : ℚ)) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right hceil_le hnn
          _ = _ := by ring
      exact le_of_mul_le_mul_left hmul hTpos
    have hcardQ : (Γ_C.card : ℚ) = (Γ_bad.card : ℚ) + 1 + ((Γ_good.card - 1 : ℕ) : ℚ) := by
      have : Γ_C.card = Γ_bad.card + 1 + (Γ_good.card - 1) := by omega
      exact_mod_cast this
    rw [hcardQ]
    calc (Γ_bad.card : ℚ) + 1 + ((Γ_good.card - 1 : ℕ) : ℚ)
        ≤ curveDeg4 C (P, 0) + curveDeg4 C (P, 0) +
            (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ) * curveDeg4 C (P, 0) := by
          linarith
      _ = (2 + (((2 * k * (n7000 - T7000) + (T7000 - k) - 1) / (T7000 - k) : ℕ) : ℚ)) * curveDeg4 C (P, 0) := by
          ring
      _ ≤ (Cstat k : ℚ) * curveDeg4 C (P, 0) := mul_le_mul_of_nonneg_right hCstat_ge hnn
theorem static_curve_count (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 980 ≤ M.overhead) (hhi : M.overhead ≤ 5433)
    {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (h : ℕ) (hh : h = 1 ∨ h = 2)
    (hact : (h = 1 → 1 ≤ P.2.1) ∧ (h = 2 → 1 ≤ P.2.2.1))
    {R : Poly4} (hRcap : HasCap4 R (P, 0)) (hRE : h = 1 → ∀ m ∈ R.support, m 2 = 0)
    (hRinC : R ∈ C) (hsep_nC : sepH h R ∉ C)
    (hdeg_pos : 1 ≤ curveDeg4 C (P, 0))
    {Γ_C : Finset K} (hsub : Γ_C ⊆ Γ)
    (honC : ∀ γ ∈ Γ_C, C ≤ pointKer4 (staticJetPoint M F γ)) :
    (Γ_C.card : ℚ) ≤ (Cstat (b7000 + M.overhead) : ℚ) * curveDeg4 C (P, 0) :=
  static_curve_count_gen M F hlo hhi hP hdim hCh h hh hact hRcap hRE hRinC hsep_nC
    (staticJetPoint M F) (staticJetPoint_injOn M F) (fun _ _ _ _ _ => rfl) hdeg_pos hsub honC
lemma one_le_curveDeg4_of_nonconstY (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) {C : Ideal Poly4} (hP : C.IsPrime) (hdim : DimLE4 C 1)
    {P : Cap4} (hCh : Chamber4 P) (hd : 1 ≤ P.1)
    (pt : K → Fin 4 → BaseField) (hinj : Set.InjOn pt (Γ : Set K))
    {γ : K} (hγ : γ ∈ Γ) (honC : C ≤ pointKer4 (pt γ))
    (hY : MvPolynomial.X 0 - MvPolynomial.C (pt γ 0) ∉ C) :
    1 ≤ curveDeg4 C (P, 0) := by
  have hcap : HasCap4 (MvPolynomial.X 0 - MvPolynomial.C (pt γ 0)) (P, 0) :=
    hasCap4_sub (hasCap4_mono (leClass4_mk hd (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl) hasCap4_X_0) (hasCap4_C _ _)
  have hc := curve_proper_cut_count M F hP hdim hCh hcap hY pt hinj (Γ_C := {γ})
    (Finset.singleton_subset_iff.mpr hγ)
    (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact honC)
    (fun a ha => by rw [Finset.mem_singleton.mp ha]; simp)
  simpa using hc
end
end Atlas71.Static
end

/- AtlasStaticLower71 -/
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000
namespace Atlas71.Static
open Polynomial MvPolynomial Finset
open K1 (I K node)
open K1_14 (L liftPoly)
open K1_14_1 (PoleData MarkResidues nodeL)
open Koala6971.Order2 (hasse2)
open Koala7000.IsolatedJet22J (p7000 BaseField Poly4)
open Koala7000.Bezout3Cap (emb45Exp emb45Exp_zero emb45Exp_single toGeo5 proj54 proj54_toGeo5
  ext5 mem_ext5_iff affineHilbertFunction_ext5_eq LengthAt4 DimLE4 dimLE4_bot dimLE4_of_le
  dimLE4_after_section one_le_lengthAt4 pointKer4 pointKer4_injective)
open Koala7014.Bezout4Cap
open K1_13_6 (GeoField)
open scoped Polynomial BigOperators TensorProduct Pointwise
noncomputable section
open Koala7000.StaticDiff
theorem static_lower_irred_count (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 980 ≤ M.overhead) (hhi : M.overhead ≤ 5433)
    {d : ℕ} (hd1 : 1 ≤ d) (hdp : d < p7000)
    {R : Poly4} (hirr : Irreducible R)
    (hRcap : HasCap4 R ((d, d, 0, d), 0))
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint M F γ) R = 0) :
    (Γ_R.card : ℚ) ≤ (Cstat (b7000 + M.overhead) : ℚ) * (d : ℚ) ^ 2 := by
  classical
  set k := b7000 + M.overhead
  have hRZ : IsZFree R := isZFree_of_hasCap4 hRcap
  have hRE : ∀ m ∈ R.support, m 2 = 0 := fun m hm => Nat.eq_zero_of_le_zero (hRcap m hm).2.1
  by_cases hsep0 : MvPolynomial.pderiv 1 R = 0
  ·
    have hZ0 : ∀ m ∈ R.support, m 1 = 0 := by
      intro m hm
      by_contra hne
      have hpos : 0 < m 1 := Nat.pos_of_ne_zero hne
      have hlt : m 1 < p7000 := by
        have hm_cap := hRcap m hm
        simp only [Support4Cap, Set.mem_ofPred_eq] at hm_cap
        omega
      let m' := m - Finsupp.single 1 1
      have hm_eq : m' + Finsupp.single 1 1 = m := by
        ext i; simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        split_ifs with hi
        · subst hi; omega
        · omega
      have hc := congrArg (fun p : Poly4 => p.coeff m') hsep0
      rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, hm_eq] at hc
      have hm'1 : (m' 1 + 1 : ℕ) = m 1 := by
        have := congrFun (congrArg DFunLike.coe hm_eq) 1
        simp at this; omega
      change R.coeff m * ((m' 1 + 1 : ℕ) : BaseField) = 0 at hc
      rw [hm'1] at hc
      rcases mul_eq_zero.mp hc with h0 | h0
      · exact MvPolynomial.mem_support_iff.mp hm h0
      · exact natCast_ne_zero_baseField hpos hlt h0
    let r : Polynomial BaseField := ∑ m ∈ R.support, Polynomial.monomial (m 0) (R.coeff m)
    have hR_eq : R = Polynomial.aeval (MvPolynomial.X (0 : Fin 4) : Poly4) r := by
      rw [R.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, MvPolynomial.smul_eq_C_mul, mul_one]
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_four, hZ0 m hm, hRE m hm, hRZ m hm, pow_zero, pow_zero, pow_zero,
        mul_one, mul_one, mul_one]
    have hr_irr : Irreducible r := by
      have hne : r ≠ 0 := fun h0 => hirr.ne_zero (by rw [hR_eq, h0, map_zero])
      let ret : Poly4 →+* Polynomial BaseField :=
        MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 0, 0, 0]
      have hret : ∀ p : Polynomial BaseField, ret (Polynomial.aeval (MvPolynomial.X 0) p) = p := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p q hp hq => simp [map_add, hp, hq]
        | monomial n c => simp [ret, Polynomial.C_mul_X_pow_eq_monomial]
      refine ⟨fun hu => hirr.not_isUnit (by rw [hR_eq]; exact hu.map (Polynomial.aeval (MvPolynomial.X 0)).toRingHom),
        fun a b hab => ?_⟩
      have hmul : R = Polynomial.aeval (MvPolynomial.X 0) a * Polynomial.aeval (MvPolynomial.X 0) b := by
        rw [hR_eq, hab, map_mul]
      rcases hirr.isUnit_or_isUnit hmul with ha | hb
      · left
        have hu' : IsUnit (ret (Polynomial.aeval (MvPolynomial.X 0) a)) := ha.map ret
        rwa [hret] at hu'
      · right
        have hu' : IsUnit (ret (Polynomial.aeval (MvPolynomial.X 0) b)) := hb.map ret
        rwa [hret] at hu'
    have hcard1 : Γ_R.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun a ha b hb => ?_
      have hev : ∀ γ ∈ Γ_R, r.eval (staticJetPoint M F γ 0) = 0 := by
        intro γ hγ
        have h0 := honR γ hγ
        rw [hR_eq] at h0
        have hcomp : ∀ p : Polynomial BaseField,
            MvPolynomial.eval (staticJetPoint M F γ) (Polynomial.aeval (MvPolynomial.X 0) p) =
              p.eval (staticJetPoint M F γ 0) := by
          intro p
          induction p using Polynomial.induction_on' with
          | add p q hp hq => simp [map_add, hp, hq]
          | monomial n c => simp [Polynomial.eval_monomial]
        rwa [hcomp] at h0
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr (hev a ha)
      have hlin_nu : ¬ IsUnit (Polynomial.X - Polynomial.C (staticJetPoint M F a 0)) := by
        intro hu
        have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
        rw [Polynomial.natDegree_X_sub_C] at h0
        exact one_ne_zero h0
      have hq_u : IsUnit q := (hr_irr.isUnit_or_isUnit hq).resolve_left hlin_nu
      have hq_ne : q ≠ 0 := hq_u.ne_zero
      have hq_C : q = Polynomial.C (q.coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hq_u)
      have hq0_ne : q.coeff 0 ≠ 0 := fun h0 => hq_ne (by rw [hq_C, h0, map_zero])
      have hb0 := hev b hb
      rw [hq, hq_C, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_C] at hb0
      have hab_eq : staticJetPoint M F a 0 = staticJetPoint M F b 0 :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_right hq0_ne)).symm
      exact staticJetPoint_injOn M F (hsub ha) (hsub hb) (by
        have hL : liftPoly (F.scalar a) = liftPoly (F.scalar b) :=
          IsFractionRing.injective (Polynomial L) BaseField hab_eq
        have hs : F.scalar a = F.scalar b :=
          Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective hL
        funext i; simp [staticJetPoint, hs])
    have hC1 : 1 ≤ Cstat k := le_trans (by dsimp only [k, b7000]; omega : 1 ≤ 4 * k) (le_max_left _ _)
    have hd2 : 1 ≤ d ^ 2 := by nlinarith
    have hnat : Γ_R.card ≤ Cstat k * d ^ 2 := hcard1.trans (Nat.mul_le_mul hC1 hd2)
    exact_mod_cast hnat
  ·
    let π : Poly4 →ₐ[BaseField] MvPolynomial (Fin 2) BaseField :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0, 0]
    let ι2 : MvPolynomial (Fin 2) BaseField →ₐ[BaseField] Poly4 :=
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1]
    have hπι : ∀ p : MvPolynomial (Fin 2) BaseField, π (ι2 p) = p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp [π, ι2]
      | add p q hp hq => rw [map_add, map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, map_mul, hp]
        fin_cases i <;> simp [π, ι2]
    have hιπ_free : ∀ f : Poly4, IsZFree f → (∀ m ∈ f.support, m 2 = 0) → ι2 (π f) = f := by
      intro f hfZ hfE
      rw [f.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C,
        MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_four,
        hfE m hm, hfZ m hm, pow_zero, pow_zero, mul_one, mul_one]
      simp [π, ι2]
    have hR_irr2 : Irreducible (π R) := by
      refine ⟨fun hu => hirr.not_isUnit (by rw [← hιπ_free R hRZ hRE]; exact hu.map ι2.toRingHom), fun a b hab => ?_⟩
      have hmul : R = ι2 a * ι2 b := by rw [← hιπ_free R hRZ hRE, hab, map_mul]
      rcases hirr.isUnit_or_isUnit hmul with ha | hb
      · left; simpa [hπι] using ha.map π.toRingHom
      · right; simpa [hπι] using hb.map π.toRingHom
    let C : Ideal Poly4 := Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2, R}
    have hker_sub : ∀ p : Poly4, p - ι2 (π p) ∈ Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp [π, ι2]
      | add p q hp hq =>
        rw [map_add, map_add, show p + q - (ι2 (π p) + ι2 (π q)) = (p - ι2 (π p)) + (q - ι2 (π q)) by ring]
        exact Ideal.add_mem _ hp hq
      | mul_X p i hp =>
        rw [map_mul, map_mul]
        have hid : p * MvPolynomial.X i - ι2 (π p) * ι2 (π (MvPolynomial.X i)) =
            (p - ι2 (π p)) * MvPolynomial.X i + ι2 (π p) * (MvPolynomial.X i - ι2 (π (MvPolynomial.X i))) := by
          ring
        rw [hid]
        refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
        fin_cases i
        · simp [π, ι2]
        · simp [π, ι2]
        · change MvPolynomial.X 2 - ι2 (π (MvPolynomial.X 2)) ∈ _
          simp only [π, ι2, MvPolynomial.aeval_X, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, map_zero, sub_zero]
          exact Ideal.subset_span (Or.inr rfl)
        · change MvPolynomial.X 3 - ι2 (π (MvPolynomial.X 3)) ∈ _
          simp only [π, ι2, MvPolynomial.aeval_X, Matrix.cons_val_three, Matrix.head_cons,
            Matrix.tail_cons, map_zero, sub_zero]
          exact Ideal.subset_span (Or.inl rfl)
    have hC_eq : C = (Ideal.span {π R}).comap π.toRingHom := by
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro f (rfl | rfl | rfl)
        · simp [π]
        · simp [π]
        · exact Ideal.subset_span rfl
      · intro f hf
        rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hf
        obtain ⟨q, hq⟩ := hf
        have hq' : π f = π R * q := hq
        have hspan_le : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) ≤ C :=
          Ideal.span_mono (by intro x hx; rcases hx with rfl | rfl <;> simp)
        have hιπ_mem : ι2 (π f) ∈ C := by
          rw [hq', map_mul, hιπ_free R hRZ hRE]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
        have := Ideal.add_mem C (hspan_le (hker_sub f)) hιπ_mem
        rwa [sub_add_cancel] at this
    have hC_prime : C.IsPrime := by
      rw [hC_eq]
      have : (Ideal.span {π R}).IsPrime :=
        (Ideal.span_singleton_prime hR_irr2.ne_zero).mpr hR_irr2.prime
      exact Ideal.IsPrime.comap π.toRingHom
    have hsep_nC : sepH 1 R ∉ C := by
      intro hmem
      rw [hC_eq, Ideal.mem_comap, Ideal.mem_span_singleton] at hmem
      obtain ⟨q, hq⟩ := hmem
      have hq' : π (sepH 1 R) = π R * q := hq
      have hd1 : (π (sepH 1 R)).degreeOf 1 < (π R).degreeOf 1 := by
        have hEq : π (sepH 1 R) = MvPolynomial.pderiv 1 (π R) := by
          rw [show sepH 1 R = MvPolynomial.pderiv 1 R by simp [sepH]]
          rw [R.as_sum, map_sum, map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmon : MvPolynomial.monomial m (R.coeff m) =
              MvPolynomial.C (R.coeff m) * MvPolynomial.X 0 ^ m 0 * MvPolynomial.X 1 ^ m 1 := by
            rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
              Fin.prod_univ_four, hRE m hm, hRZ m hm, pow_zero, pow_zero, mul_one, mul_one, mul_assoc]
          rw [hmon]
          simp [π, Derivation.leibniz, MvPolynomial.pderiv_X]
        rw [hEq]
        have hpos1 : 0 < (π R).degreeOf 1 := by
          by_contra h0; push Not at h0
          have hz : MvPolynomial.pderiv 1 (π R) = 0 := by
            ext e; rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
            have : e + Finsupp.single 1 1 ∉ (π R).support := by
              intro hmem'
              have := MvPolynomial.le_degreeOf_of_mem_support 1 hmem'
              simp at this; omega
            rw [MvPolynomial.notMem_support_iff.mp this]; simp
          rw [← hEq] at hz
          have hsepZ := isZFree_sepH 1 hRZ
          have hsepE : ∀ m ∈ (sepH 1 R).support, m 2 = 0 := by
            simp only [sepH, ↓reduceIte]; exact EFree_pderiv hRE 1
          have := hιπ_free (sepH 1 R) hsepZ hsepE
          rw [hz, map_zero] at this
          exact hsep0 (by simpa [sepH] using this.symm)
        rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_lt_iff hpos1]
        intro e he
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at he
        have hne_c : (π R).coeff (e + Finsupp.single 1 1) ≠ 0 := by
          intro h0; exact he (by simp [h0])
        have hle := MvPolynomial.le_degreeOf_of_mem_support 1 (MvPolynomial.mem_support_iff.mpr hne_c)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
        omega
      have hne_s : π (sepH 1 R) ≠ 0 := by
        intro h0
        have hsepZ := isZFree_sepH 1 hRZ
        have hsepE : ∀ m ∈ (sepH 1 R).support, m 2 = 0 := by
          simp only [sepH, ↓reduceIte]; exact EFree_pderiv hRE 1
        have := hιπ_free (sepH 1 R) hsepZ hsepE
        rw [h0, map_zero] at this
        exact hsep0 (by simpa [sepH] using this.symm)
      have hq_ne : q ≠ 0 := fun h0 => hne_s (by rw [hq', h0, mul_zero])
      have hdeg_mul := MvPolynomial.degreeOf_mul_eq (n := 1) hR_irr2.ne_zero hq_ne
      rw [← hq'] at hdeg_mul
      omega
    let cs : Fin 4 → Class4 := ![((d, d, 0, d), 0), UClass4, J0Class4, ((d, d, 0, d), 0)]
    have hChD : Chamber4 (d, d, 0, d) := by unfold Chamber4; dsimp only; omega
    have hcov : CoversCoords4 cs :=
      ⟨⟨2, by simp [cs, J0Class4]⟩, ⟨2, by simp [cs, J0Class4]⟩,
       ⟨2, by simp [cs, J0Class4]⟩, ⟨1, by simp [cs, UClass4]⟩⟩
    have hP0_prime : (Ideal.span ({MvPolynomial.X 3} : Set Poly4)).IsPrime :=
      (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero 3)).mpr MvPolynomial.prime_X
    have hX3_reg : IsLeftRegular (Ideal.Quotient.mk (⊥ : Ideal Poly4) (MvPolynomial.X 3)) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp (by
        simp [MvPolynomial.X_ne_zero]))
    have hdim3 : DimLE4 (Ideal.span ({MvPolynomial.X 3} : Set Poly4)) 3 := by
      simpa using dimLE4_after_section hX3_reg dimLE4_bot
    have hX2_nP0 : MvPolynomial.X 2 ∉ Ideal.span ({MvPolynomial.X 3} : Set Poly4) := by
      rw [Ideal.mem_span_singleton]
      intro ⟨q, hq⟩
      have := congrArg (MvPolynomial.eval ![0, 0, 1, 0]) hq
      simp at this
    have hP1_prime : (Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4)).IsPrime := by
      let π32 : Poly4 →+* MvPolynomial (Fin 2) BaseField := π.toRingHom
      have heq : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) = RingHom.ker π32 := by
        apply le_antisymm
        · rw [Ideal.span_le]; rintro f (rfl | rfl) <;> simp [π32, π]
        · intro f hf
          have h0 : π f = 0 := RingHom.mem_ker.mp hf
          have hsub := hker_sub f
          rw [h0, map_zero, sub_zero] at hsub
          exact hsub
      rw [heq]; exact RingHom.ker_isPrime π32
    have hX2_reg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 3} : Set Poly4)) (MvPolynomial.X 2)) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hX2_nP0)
    have hP1_eq : Ideal.span ({MvPolynomial.X 3} : Set Poly4) ⊔ Ideal.span {MvPolynomial.X 2} =
        Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) := by
      rw [← Ideal.span_union]; congr 1
    have hdim2 : DimLE4 (Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4)) 2 := by
      rw [← hP1_eq]; exact dimLE4_after_section hX2_reg hdim3
    have hR_nP1 : R ∉ Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) := by
      intro hmem
      have hker : π R = 0 := by
        have hle : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) ≤ RingHom.ker π.toRingHom := by
          rw [Ideal.span_le]; rintro f (rfl | rfl) <;> simp [π]
        exact RingHom.mem_ker.mp (hle hmem)
      exact hR_irr2.ne_zero hker
    have hR_reg : IsLeftRegular (Ideal.Quotient.mk (Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4)) R) :=
      IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.mp hR_nP1)
    have hC_sup : Ideal.span ({MvPolynomial.X 3, MvPolynomial.X 2} : Set Poly4) ⊔ Ideal.span {R} = C := by
      dsimp only [C]; rw [← Ideal.span_union]; congr 1; ext x; simp [or_assoc, or_comm]
    have hdim1 : DimLE4 C 1 := by
      rw [← hC_sup]; exact dimLE4_after_section hR_reg hdim2
    have hdegC_le : curveDeg4 C ((d, d, 0, d), 0) ≤ (d : ℚ) ^ 2 := by
      have hstep0 := properCut4_poly4 cs ⊥ ({0, 2, 3} : Finset (Fin 4)) 1 (by decide) (by simpa using dimLE4_bot)
        (MvPolynomial.X 3) (by simpa [cs] using hasCap4_X_3) hX3_reg
      have hstep1 := properCut4_poly4 cs (Ideal.span {MvPolynomial.X 3}) ({0, 3} : Finset (Fin 4)) 2 (by decide)
        (by simpa using hdim3) (MvPolynomial.X 2) (by simpa [cs, J0Class4] using hasCap4_X_2) hX2_reg
      have hstep2 := properCut4_poly4 cs (Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2}) ({0} : Finset (Fin 4)) 3 (by decide)
        (by simpa using hdim2) R (by simpa [cs] using hRcap) hR_reg
      rw [bot_sup_eq] at hstep0
      rw [hP1_eq] at hstep1
      rw [hC_sup] at hstep2
      have hbot := mixedDeg4_bot_eq_I4 cs (fun i => by fin_cases i <;> [exact hChD; exact chamber4_U; exact chamber4_J0; exact hChD])
      have hfin : insert (1 : Fin 4) ({0, 2, 3} : Finset (Fin 4)) = Finset.univ := by decide
      have hins1 : insert (2 : Fin 4) ({0, 3} : Finset (Fin 4)) = ({0, 2, 3} : Finset (Fin 4)) := by decide
      have hins2 : insert (3 : Fin 4) ({0} : Finset (Fin 4)) = ({0, 3} : Finset (Fin 4)) := by decide
      rw [hfin] at hstep0; rw [hins1] at hstep1; rw [hins2] at hstep2
      have hcur := mixedDeg4_curve_eq_curveDeg4 hdim1 (cs := cs)
        (fun i => by fin_cases i <;> [exact hChD; exact chamber4_U; exact chamber4_J0; exact hChD])
        (by
          have h1 : cs 1 = UClass4 := rfl
          have h2 : cs 2 = J0Class4 := rfl
          have h3 : cs 3 = ((d, d, 0, d), 0) := rfl
          rw [h1, h2, h3]
          simp only [leClass4, leCap4, addClass4, addCap4, UClass4, J0Class4, unitClass4, unitCap4]
          omega)
      have hI4 : I4 (cs 0) (cs 1) (cs 2) (cs 3) = (d : ℤ) ^ 2 := by
        simp only [cs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, I4, UClass4, J0Class4,
          M4, M4Z, cap4Z]
        ring
      calc curveDeg4 C ((d, d, 0, d), 0)
          = mixedDeg4 cs C {0} := hcur.symm
        _ ≤ mixedDeg4 cs (Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2}) {0, 3} := hstep2
        _ ≤ mixedDeg4 cs (Ideal.span {MvPolynomial.X 3}) {0, 2, 3} := hstep1
        _ ≤ mixedDeg4 cs ⊥ Finset.univ := hstep0
        _ = (I4 (cs 0) (cs 1) (cs 2) (cs 3) : ℚ) := hbot
        _ = (d : ℚ) ^ 2 := by rw [hI4]; push_cast; rfl
    have honC : ∀ γ ∈ Γ_R, C ≤ pointKer4 (lowerJetPoint M F γ) := by
      intro γ hγ
      rw [show C = Ideal.span {MvPolynomial.X 3, MvPolynomial.X 2, R} from rfl, Ideal.span_le]
      rintro f (rfl | rfl | rfl)
      · simp [pointKer4, RingHom.mem_ker, lowerJetPoint]
      · simp [pointKer4, RingHom.mem_ker, lowerJetPoint]
      · rw [SetLike.mem_coe, pointKer4, RingHom.mem_ker, eval_lowerJetPoint_eq_static M F γ hRZ hRE]
        exact honR γ hγ
    by_cases hconstY : ∃ c : BaseField, MvPolynomial.X 0 - MvPolynomial.C c ∈ C
    · obtain ⟨c, hc⟩ := hconstY
      have hc1 := static_curve_count_constY M F hc (lowerJetPoint M F) (fun _ _ => rfl) hsub honC
      have hC1 : 1 ≤ Cstat k := le_trans (by dsimp only [k, b7000]; omega : 1 ≤ 4 * k) (le_max_left _ _)
      have hd2 : 1 ≤ d ^ 2 := by nlinarith
      exact_mod_cast (hc1.trans (Nat.mul_le_mul hC1 hd2))
    · push Not at hconstY
      rcases Finset.eq_empty_or_nonempty Γ_R with rfl | ⟨γ0, hγ0⟩
      · simp; positivity
      · have hdeg1 := one_le_curveDeg4_of_nonconstY M F hC_prime hdim1 hChD hd1
          (lowerJetPoint M F) (lowerJetPoint_injOn M F) (hsub hγ0) (honC γ0 hγ0)
          (hconstY (lowerJetPoint M F γ0 0))
        have hcnt := static_curve_count_gen M F hlo hhi hC_prime hdim1 hChD 1 (Or.inl rfl)
          ⟨fun _ => hd1, fun h => by omega⟩ hRcap (fun _ => hRE)
          (Ideal.subset_span (by simp)) hsep_nC
          (lowerJetPoint M F) (lowerJetPoint_injOn M F)
          (fun γ _ f hfZ hfE => eval_lowerJetPoint_eq_static M F γ hfZ (hfE rfl))
          hdeg1 hsub honC
        exact hcnt.trans (mul_le_mul_of_nonneg_left hdegC_le (Nat.cast_nonneg _))
theorem static_lower_count (M : Data71) {Γ : Finset K}
    (F : Decode M Γ) (hlo : 980 ≤ M.overhead) (hhi : M.overhead ≤ 5433)
    {d0 : ℕ} (hdp : d0 < p7000)
    {R : Poly4} (hRne : R ≠ 0) (hRcap : HasCap4 R ((d0, d0, 0, d0), 0))
    {Γ_R : Finset K} (hsub : Γ_R ⊆ Γ)
    (honR : ∀ γ ∈ Γ_R, MvPolynomial.eval (staticJetPoint M F γ) R = 0) :
    (Γ_R.card : ℚ) ≤ 546500 * (d0 : ℚ) ^ 2 := by
  classical
  set k := b7000 + M.overhead
  have hC_le_cp : (Cstat k : ℚ) ≤ 546500 := by exact_mod_cast Cstat_upper (by unfold k b7000;omega)
  suffices hgen : ∀ (D : ℕ) (P : Poly4) (Γ_P : Finset K),
      P ≠ 0 → P.totalDegree ≤ D → D < p7000 →
      IsZFree P → (∀ m ∈ P.support, m 2 = 0) →
      Γ_P ⊆ Γ → (∀ γ ∈ Γ_P, MvPolynomial.eval (staticJetPoint M F γ) P = 0) →
      (Γ_P.card : ℚ) ≤ (Cstat k : ℚ) * (P.totalDegree : ℚ) ^ 2 by
    have htd_le : R.totalDegree ≤ d0 := by
      refine Finset.sup_le fun m hm => ?_
      have hm_cap := hRcap m hm
      simp only [Support4Cap, Set.mem_ofPred_eq] at hm_cap
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_four]; omega
    have hres := hgen d0 R Γ_R hRne htd_le hdp (isZFree_of_hasCap4 hRcap)
      (fun m hm => Nat.eq_zero_of_le_zero (hRcap m hm).2.1) hsub honR
    have htdQ : (R.totalDegree : ℚ) ≤ (d0 : ℚ) := by exact_mod_cast htd_le
    calc (Γ_R.card : ℚ) ≤ (Cstat k : ℚ) * (R.totalDegree : ℚ) ^ 2 := hres
      _ ≤ (546500 : ℚ) * (d0 : ℚ) ^ 2 :=
          mul_le_mul hC_le_cp (sq_le_sq' (by linarith) htdQ) (sq_nonneg _) (by norm_num)
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro P Γ_P hPne hPtd hDp hPZ hPE hPsub honP
    by_cases htd0 : P.totalDegree = 0
    ·
      have hP_C : P = MvPolynomial.C (P.coeff 0) := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
      have hc0 : P.coeff 0 ≠ 0 := fun h0 => hPne (by rw [hP_C, h0, map_zero])
      have hempty : Γ_P = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro γ hγ
        have h0 := honP γ hγ
        rw [hP_C, MvPolynomial.eval_C] at h0
        exact hc0 h0
      simp only [hempty, Finset.card_empty, Nat.cast_zero]
      positivity
    · by_cases hirr : Irreducible P
      · have hPcap : HasCap4 P ((P.totalDegree, P.totalDegree, 0, P.totalDegree), 0) := by
          intro m hm
          have hdeg : m.degree ≤ P.totalDegree := MvPolynomial.le_totalDegree hm
          rw [Finsupp.degree_eq_sum, Fin.sum_univ_four] at hdeg
          simp only [Support4Cap, Set.mem_ofPred_eq]
          have h2 := hPE m hm; have h3 := hPZ m hm
          omega
        exact static_lower_irred_count M F hlo hhi (Nat.pos_of_ne_zero htd0) (lt_of_le_of_lt hPtd hDp)
          hirr hPcap hPsub honP
      ·
        have hnu : ¬ IsUnit P := by
          intro hu
          obtain ⟨u, hu⟩ := hu
          have h1 : (P * (u⁻¹ : Poly4ˣ)).totalDegree = 0 := by
            rw [← hu, Units.mul_inv]; simp
          rw [MvPolynomial.totalDegree_mul_of_isDomain hPne (Units.ne_zero _)] at h1
          omega
        have hfac : ∃ A B : Poly4, P = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
          rw [irreducible_iff] at hirr
          push Not at hirr
          exact hirr hnu
        obtain ⟨A, B, hAB, hAnu, hBnu⟩ := hfac
        have hAne : A ≠ 0 := fun h0 => hPne (by rw [hAB, h0, zero_mul])
        have hBne : B ≠ 0 := fun h0 => hPne (by rw [hAB, h0, mul_zero])
        have hAtd_pos : 0 < A.totalDegree := by
          by_contra h0; push Not at h0
          have hAC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
          exact hAnu (by rw [hAC]; exact (isUnit_iff_ne_zero.mpr (fun h => hAne (by rw [hAC, h, map_zero]))).map MvPolynomial.C)
        have hBtd_pos : 0 < B.totalDegree := by
          by_contra h0; push Not at h0
          have hBC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h0)
          exact hBnu (by rw [hBC]; exact (isUnit_iff_ne_zero.mpr (fun h => hBne (by rw [hBC, h, map_zero]))).map MvPolynomial.C)
        have htd_add : P.totalDegree = A.totalDegree + B.totalDegree := by
          rw [hAB]; exact MvPolynomial.totalDegree_mul_of_isDomain hAne hBne
        have hdeg_add_var : ∀ i : Fin 4, (A * B).degreeOf i = A.degreeOf i + B.degreeOf i :=
          fun i => MvPolynomial.degreeOf_mul_eq hAne hBne
        have hP3 : P.degreeOf 3 = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Nat.eq_zero_of_le_zero (Finset.sup_le fun n hn => le_of_eq (hPZ n hn))
        have hP2 : P.degreeOf 2 = 0 := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Nat.eq_zero_of_le_zero (Finset.sup_le fun n hn => le_of_eq (hPE n hn))
        have hAZ : IsZFree A := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 3 hm
          rw [hAB, hdeg_add_var 3] at hP3; omega
        have hBZ : IsZFree B := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 3 hm
          rw [hAB, hdeg_add_var 3] at hP3; omega
        have hAE : ∀ m ∈ A.support, m 2 = 0 := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 2 hm
          rw [hAB, hdeg_add_var 2] at hP2; omega
        have hBE : ∀ m ∈ B.support, m 2 = 0 := by
          intro m hm
          have hle := MvPolynomial.le_degreeOf_of_mem_support 2 hm
          rw [hAB, hdeg_add_var 2] at hP2; omega
        let Γ_A := Γ_P.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) A = 0
        let Γ_B := Γ_P.filter fun γ => MvPolynomial.eval (staticJetPoint M F γ) B = 0
        have hcov : Γ_P ⊆ Γ_A ∪ Γ_B := by
          intro γ hγ
          have h0 := honP γ hγ
          rw [hAB, map_mul] at h0
          rcases mul_eq_zero.mp h0 with h1 | h2
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, h1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, h2⟩)
        have hcard_le : Γ_P.card ≤ Γ_A.card + Γ_B.card :=
          (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have hA_cnt := ih A.totalDegree (by omega) A Γ_A hAne le_rfl (by omega) hAZ hAE
          ((Finset.filter_subset _ _).trans hPsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        have hB_cnt := ih B.totalDegree (by omega) B Γ_B hBne le_rfl (by omega) hBZ hBE
          ((Finset.filter_subset _ _).trans hPsub) (fun γ hγ => (Finset.mem_filter.mp hγ).2)
        calc (Γ_P.card : ℚ) ≤ (Γ_A.card : ℚ) + (Γ_B.card : ℚ) := by exact_mod_cast hcard_le
          _ ≤ (Cstat k : ℚ) * (A.totalDegree : ℚ) ^ 2 + (Cstat k : ℚ) * (B.totalDegree : ℚ) ^ 2 :=
              add_le_add hA_cnt hB_cnt
          _ ≤ (Cstat k : ℚ) * ((A.totalDegree : ℚ) + (B.totalDegree : ℚ)) ^ 2 := by
              have hnnC : (0 : ℚ) ≤ (Cstat k : ℚ) := Nat.cast_nonneg _
              have hnnAB : (0 : ℚ) ≤ 2 * (A.totalDegree : ℚ) * (B.totalDegree : ℚ) := by positivity
              nlinarith
          _ = (Cstat k : ℚ) * (P.totalDegree : ℚ) ^ 2 := by rw [htd_add]; push_cast; rfl
end
end Atlas71.Static
end

/- AtlasActive71 -/
section
set_option maxHeartbeats 1250000
noncomputable section
namespace Iris71.Motion
open Finset
open scoped Classical
variable {ι κ : Type} {I J : Finset ι} {P : Motion}
variable {w N t : ι → ℚ} {x y v R : ℚ}
def liftZero (B : Finset ι) (f : B → ℚ) (i : ι) : ℚ :=
  if h : i ∈ B then f ⟨i,h⟩ else 0
theorem liftZero_eq (f : J → ℚ) (i : J) : liftZero J f i = f i := by
  rw [liftZero,dif_pos i.property]
theorem sum_lift (h : J ⊆ I) (hw : ∀ i ∈ I, i ∉ J → w i = 0)
    (f : ι → ℚ) : (∑ i ∈ I, w i*f i) = ∑ i ∈ J.attach, w i*f i := by
  rw [Finset.sum_attach J (fun i => w i*f i)]
  exact (sum_subset h (by intro i hi hn;rw [hw i hi hn,zero_mul])).symm
theorem Factor.inclusion {a : J → ℚ}
    (h : J ⊆ I) (hw : ∀ i ∈ I, i ∉ J → w i = 0)
    (ha : P.Factor J.attach (fun i => w i) (fun i => N i) a y) :
    P.Factor I w N (liftZero J a) y := by
  rcases ha with ⟨hy,hm⟩|⟨f,hf⟩|⟨S,hS,D,hD,h₁,h₂,h₃⟩
  · left
    refine ⟨hy,?_⟩
    intro i hi
    unfold liftZero
    split
    next hj => exact hm ⟨i,hj⟩ (mem_attach ..)
    exact le_rfl
  · right;left
    refine ⟨liftZero J f,hf.degree,?_,?_,?_⟩
    · intro i hi
      by_cases hj : i ∈ J
      · simp only [liftZero,dif_pos hj];exact hf.quad ⟨i,hj⟩ (mem_attach ..)
      simp [liftZero,hj]
    · intro i hi
      by_cases hj : i ∈ J
      · simp only [liftZero,dif_pos hj];exact hf.alt ⟨i,hj⟩ (mem_attach ..)
      left
      simp only [liftZero,dif_neg hj]
      exact div_nonneg (P.degree.le.trans hf.degree) P.degree.le
    rw [sum_lift h hw]
    simp only [liftZero_eq];exact hf.bezout
  right;right
  refine ⟨S.image Subtype.val,?_,D,hD,?_,h₂,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact h j.property
  · rw [sum_image (fun _ _ _ _ he => Subtype.ext he)]
    exact h₁
  rw [sum_lift h hw,sum_image (fun _ _ _ _ he => Subtype.ext he)]
  simp only [liftZero_eq];exact h₃
theorem Layer.inclusion (h : J ⊆ I) (hw : ∀ i ∈ I, i ∉ J → w i = 0)
    (ha : P.Layer κ J.attach (fun i => w i) (fun i => t i) (fun i => N i) R v) :
    P.Layer κ I w t N R v := by
  obtain ⟨r₁,r₂,hp,S,m,y,a,hf,hz,hs⟩ := ha
  refine ⟨r₁,r₂,hp,S,m,y,fun j => liftZero J (a j),
    fun j hj => ⟨(hf j hj).1,Factor.inclusion h hw (hf j hj).2⟩,hz,?_⟩
  rw [sum_lift h hw]
  simp only [liftZero_eq]
  exact hs
end Iris71.Motion
end
end

/- AtlasLens71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
def topRate : ℚ := 88024/21672
def intrinsic (F : R) := staticFee slots F / Dual.V
theorem intrinsic_nn (F : R) : 0 ≤ intrinsic F :=
  div_nonneg (area_pos ..) Dual.V_pos.le
theorem intrinsic_dvd (hd : F ∣ H) (hn : H ≠ 0) : intrinsic F ≤ intrinsic H := by
  apply div_le_div_of_nonneg_right _ Dual.V_pos.le
  unfold staticFee
  rw [area_formula,area_formula]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (wt_divisor (jetF_add slots) hd hn)) (by norm_num))
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (wt_divisor (idxF_add slots) hd hn)) (by norm_num))
theorem high_factor (F : R) : topRate * degreeOf 2 F ≤ intrinsic F := by
  have h₁ : degreeOf 2 F ≤ wt (jetF slots) F := by
    apply MvPolynomial.degreeOf_le_iff.mpr
    intro d hd
    exact le_trans (Nat.le_add_left _ _) (Finset.le_sup (f:=jetF slots) hd)
  have h₂ : 2*degreeOf 2 F ≤ wt (idxF slots) F := by
    rw [MvPolynomial.degreeOf_eq_sup]
    obtain h | h := F.support.eq_empty_or_nonempty
    · simp [h]
    obtain ⟨d,hd,he⟩ := F.support.exists_mem_eq_sup h (fun d => d 2)
    rw [he]
    exact le_trans (Nat.le_add_left _ _) (Finset.le_sup (f:=idxF slots) hd)
  rw [intrinsic,staticFee,area_formula,topRate,Dual.V]
  have h₃ : (degreeOf 2 F:ℚ) ≤ wt (jetF slots) F := by exact_mod_cast h₁
  have h₄ : 2*(degreeOf 2 F:ℚ) ≤ wt (idxF slots) F := by exact_mod_cast h₂
  linarith only [h₃,h₄]
structure Lens (τ ι ν : Type) [Fintype τ] [Fintype ι] [Fintype ν] where
  e : (τ ⊕ ν) ≃ Fin 5
  u : (Fin 3 ⊕ ι) ≃ τ
  lim : ι → ℕ
  n : ℕ
  card : Fintype.card τ = n+2
  add : n+Fintype.card ν = 3
  coeff : ℚ
  positive : 0 < coeff
  magnitude : R → ℚ
  price : ∀ {F : R}, F ≠ 0 → faceRate u e lim F = magnitude F
  rel : ∀ F : R, coeff * intrinsic F ≤ magnitude F
  dvd : ∀ {F H : R}, F ∣ H → H ≠ 0 → magnitude F ≤ magnitude H
  primary : ∀ {P axis}, Parent P axis → independent e P
  bill : ℚ → Bool → Ideal R → ℚ
  nn : ∀ {P axis E}, 0 < E → Parent P axis → 0 ≤ bill E axis P
  degree : ∀ {P axis E G C}, ScaleEq G C E → Parent P axis →
    bill E axis P / (E*Dual.V) * (spaceMass (n+2) lim:ℚ) / (unitC C)^2 *
      normal2 axis G C = deg (P.map (generic e Ω)) (paddedBox u (Param Ω ν) lim)
def baseLens : Lens (Fin 3) (Fin 0) (Fin 2) where
  e := slots
  u := threeSlots
  lim := rest orderBoth limits
  n := 1
  card := Fintype.card_fin _
  add := by simp
  coeff := 1
  positive := zero_lt_one
  magnitude := intrinsic
  price := alignBoth.first_rate _
  rel := by intro F;rw [one_mul]
  dvd := intrinsic_dvd
  primary := fun hp => independent_slots hp.seeds
  bill := fun E axis P => multiplier axis E*degreeG P
  nn := fun he hp => mul_nonneg (mult_pos he _).le (degreeG_nn hp)
  degree := degree_jet
def Pane.rate (p : Pane) (F : R) := 3/4 * intrinsic F +
  (wt (seedF slots (p.o (.inl 0))) F:ℚ)*88024 / (4*((rest p.o limits 0:ℚ)+1))
def Pane.lens (p : Pane) : Lens (Fin 4) (Fin 1) (Fin 1) where
  e := p.e
  u := fourSlots
  lim := rest p.o limits
  n := 2
  card := Fintype.card_fin _
  add := by simp
  coeff := 3/4
  positive := by norm_num
  magnitude := p.rate
  price := p.h.other_rate _
  rel := by intro F;unfold rate;exact le_add_of_nonneg_right (by positivity)
  dvd := by
    intro F H hd hn
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (intrinsic_dvd hd hn) (by norm_num)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (wt_divisor (seedF_add slots _) hd hn)) (by norm_num)
  primary := fun hp => p.ind hp.prime hp.seeds
  bill := p.actual
  nn := p.actual_nn
  degree := p.weight_parent
end Iris71.Geo
end
end
end

section
-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasLensControl71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
abbrev π := generic l₀.e Ω
abbrev image (P : Ideal R) := P.map l₀.π
abbrev D := paddedBox l₀.u Fν l₀.lim
abbrev W := spaceMass (l₀.n+2) l₀.lim
structure Compatible (Q : Motion) (E : ℚ) : Prop where
  size : Q.dim = l₀.n + 2
  heavy : Q.E = E
  volume : Q.V = Dual.V
  threshold : Q.Y ≤ l₀.coeff * topRate
  staticCost : E * Dual.V ≤ Q.C * l₀.coeff
def Screen (Q : Motion) (P : Ideal R) := ∃ F d, PlaneLaw P F d ∧ Q.Y ≤ l₀.magnitude F
theorem direct : Restriction l₀.π := restricted l₀.e Ω
theorem prime (hp : Parent P axis) : (l₀.image P).IsPrime :=
  (generic_prime l₀.e hp.prime (l₀.primary hp)).1
theorem center (hp : Parent P axis) : (l₀.image P).comap l₀.π = P :=
  (generic_prime l₀.e hp.prime (l₀.primary hp)).2
theorem dim_eq (hp : Parent P axis) : dim (l₀.image P) = l₀.n := by
  have he := generic_dimension l₀.e hp.prime (l₀.primary hp)
  rw [hp.size] at he
  have := l₀.add
  unfold image π
  omega
theorem probe (q : Weigh N G C) (hp : Parent P axis) :
    Nonempty (Probe N l₀.π (l₀.image P) (l₀.n+2) (normal2 axis G C)) := by
  have ha := l₀.add
  obtain ⟨p,_⟩ := q.parent l₀.direct (l₀.prime hp) (n:=l₀.n+2)
    (r:=Fintype.card ν) (axis:=axis) (by rw [l₀.center hp];exact hp)
    (by rw [l₀.dim_eq hp,l₀.center hp,hp.size];exact ha) (by omega)
  exact ⟨p⟩
theorem cost_nonneg (F : R) : 0 ≤ l₀.magnitude F :=
  (mul_nonneg l₀.positive.le (intrinsic_nn F)).trans (l₀.rel F)
theorem price_eq (h : F ≠ 0) :
    rate l₀.u l₀.D l₀.n l₀.W (l₀.π F) = l₀.magnitude F := by
  have he := l₀.price h
  rw [faceRate,l₀.card,Nat.add_sub_cancel] at he
  exact he
theorem charge_eq (hs : ScaleEq G C E) (hm : l₀.Compatible Q E) (hp : Parent P axis) :
    Atlas71.Multi.charge Q.E Q.V l₀.W C (l₀.bill E axis P) * normal2 axis G C = deg (l₀.image P) l₀.D := by
  rw [Atlas71.Multi.charge,hm.heavy,hm.volume]
  refine Eq.trans ?_ (l₀.degree hs hp)
  unfold Atlas71.Physical.factor
  ring
theorem floor (hm : l₀.Compatible Q E) (h : l₀.Screen Q P) (hF : F ≠ 0) (hP : F ∈ P) :
    Q.Y ≤ l₀.magnitude F ∧ Q.Y * degreeOf 2 F ≤ l₀.magnitude F := by
  have he : Q.Y * degreeOf 2 F ≤ l₀.magnitude F := calc
    _ ≤ l₀.coeff * topRate * degreeOf 2 F := mul_le_mul_of_nonneg_right hm.threshold (Nat.cast_nonneg _)
    _ ≤ l₀.coeff * intrinsic F := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (high_factor _) l₀.positive.le
    _ ≤ _ := l₀.rel F
  refine ⟨?_,he⟩
  by_cases hd : degreeOf 2 F = 0
  · obtain ⟨f,d,hf,hc⟩ := h
    exact hc.trans (l₀.dvd ((hf.test F hd).mp hP) hF)
  exact (le_mul_of_one_le_right Q.degree.le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd)).trans he
theorem axis_control (hm : l₀.Compatible Q E) (h : l₀.Screen Q P)
    (q : Weigh N G C) (hp : Parent P true) (hf : Prime F) (hs : SmallFactor F) :
    (van N P F:ℚ)/C ≤ l₀.magnitude F / Q.Y := by
  by_cases ht : F ∈ P
  · have hc := l₀.floor hm h hf.ne_zero ht
    obtain ⟨f,d,hf',_⟩ := h
    obtain ⟨i,hi⟩ := factor_deriv hs hf
    have hd : jetPlaces.card = dim P := by rw [hp.size];decide
    have hu := Polar.bound (p:=p7000) hp.prime (q.solves hp.prime hp.light)
      hd q.outside hf hi hf'.polar hf'.free hf'.prime.not_isUnit (small_var hs 2)
    apply le_trans (b:=((max (degreeOf 2 F) 1:ℕ):ℚ))
    · apply (div_le_iff₀ (Nat.cast_pos.mpr q.pos)).mpr
      rw [mul_comm]
      exact_mod_cast hu
    rw [le_div_iff₀ Q.degree,mul_comm,Nat.cast_max,Nat.cast_one,mul_max_of_nonneg _ _ Q.degree.le,mul_one]
    exact max_le hc.2 hc.1
  rw [Nat.eq_zero_of_not_pos (mt (van_pos N hp.prime hf.ne_zero).mp ht),Nat.cast_zero,zero_div]
  exact div_nonneg (l₀.cost_nonneg _) Q.degree.le
end Lens
end Iris71.Geo
end
end

/- AtlasLensTargets71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {j₀ : ℕ} {d₀ : ℕ → ℕ}
def Invoices (Q : Motion) (U₀ : Finset κ) (M : κ → Ideal R) (count : κ → ℚ) : Prop :=
  ∀ F : R, Prime F → Fixed F → SmallFactor F →
    staticFee slots F < Q.L → ∀ I ⊆ U₀, (∀ i ∈ I, F ∈ M i) →
    (∑ i ∈ I, count i) ≤ Q.A * staticFee slots F ^ 3
theorem targets (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hn : Set.InjOn M U₀) (hp : ∀ i, Parent (M i) (ax i))
    (hw : ∀ i ∈ U₀, w i = l₀.bill E (ax i) (M i)) :
    Nonempty (Targets N l₀.π (fun i => l₀.image (M i)) U₀ Q l₀.n C l₀.D l₀.W
      w (fun i => normal2 (ax i) G C)) := by
  refine ⟨⟨l₀.direct,hs.pos,hm.size,fun i => (l₀.probe q (hp i)).some,fun i _ => l₀.dim_eq (hp i),?_,?_,?_⟩⟩
  · intro i hi j hj he
    exact hn hi hj ((l₀.center (hp i)).symm.trans ((congrArg (Ideal.comap l₀.π) he).trans (l₀.center (hp j))))
  · intro i hi
    rw [hw i hi];exact l₀.nn hs.large (hp i)
  intro i hi
  rw [hw i hi]
  exact (l₀.charge_eq hs hm (hp i)).le
theorem static_bound (hm : l₀.Compatible Q E) (F : R) :
    Q.E * staticFee slots F ≤ Q.C * l₀.magnitude F := by
  rw [hm.heavy]
  calc
    _ = E * Dual.V * intrinsic F := by rw [intrinsic,Dual.V];ring
    _ ≤ Q.C * l₀.coeff * intrinsic F := mul_le_mul_of_nonneg_right hm.staticCost (intrinsic_nn _)
    _ ≤ _ := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (l₀.rel _) Q.constant.le
theorem order_eq (q : Parent P axis) (F : R) :
    (van N ((l₀.image P).comap l₀.π) F:ℚ)/C = (van N P F:ℚ)/C := by rw [l₀.center q]
theorem fixed_bill (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hp : ∀ i, Parent (M i) (ax i)) (hw : ∀ i ∈ U₀, 0 ≤ w i) (hc : Invoices Q U₀ M count)
    (hf : Prime F) (hh : Fixed F) (hb : SmallFactor F) :
    Q.Factor U₀ w count (orders N l₀.π (fun i => l₀.image (M i)) C F) (l₀.magnitude F) := by
  let I := U₀.filter (fun i => F ∈ M i)
  refine Or.inr (Or.inr ⟨I,filter_subset _ _,staticFee slots F,area_pos ..,
    fun ht => hc F hf hh hb ht I (filter_subset _ _) (fun i h => (mem_filter.mp h).2),
    l₀.static_bound hm F,?_⟩)
  rw [mul_sum,show I = U₀.filter (fun i => F ∈ M i) from rfl,Finset.sum_filter]
  apply sum_le_sum
  intro i hi
  rw [Multi.orders,l₀.center (hp i)]
  split
  · rw [mul_comm Q.E]
    refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
    rw [hm.heavy,div_le_iff₀ (Nat.cast_pos.mpr hs.pos),← hs.ratio]
    exact Nat.cast_le.mpr (hh.bound q hf hb (hp i))
  next he =>
    rw [Nat.eq_zero_of_not_pos (mt (van_pos N (hp i).prime hf.ne_zero).mp he),
      Nat.cast_zero,zero_div,mul_zero]
theorem touching (q : Weigh N G C) (hp : Parent P false) : Touch N l₀.π (l₀.image P) C := by
  obtain ⟨f,hf,hd⟩ := (show OneLight P from hp.light)
  rw [Touch,l₀.center hp]
  rcases hd with hd|hd
  · exact ⟨f,hf,3,q.first,hd⟩
  · exact ⟨f,hf,4,q.second,hd⟩
end Lens
end Iris71.Geo
end
end

/- AtlasLensFactor71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {j₀ : ℕ} {d₀ : ℕ → ℕ}
theorem volume_eq (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀) :
    d₀ 0 = l₀.W := p.volume
theorem layer_ne (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀) :
    N.V j₀ ≠ ⊥ := by
  intro he
  have h : liftSystem Fν l₀.π (N.V j₀) = ⊥ := by simp [liftSystem,he]
  apply p.pos
  rw [h]
  exact bot_unique (enlarge_le (by intro f hf _ _;rw [Submodule.mem_bot] at hf;simp [hf]))
theorem per_factor (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
    (hbox : N.V j₀ ≤ boxSpace slots Ω 88021 28892 limits)
    (hp : ∀ i, Parent (M i) (ax i)) (hl : ∀ i ∈ U₀, l₀.Screen Q (M i))
    (hd : Targets N l₀.π (fun i => l₀.image (M i)) U₀ Q l₀.n C l₀.D (d₀ 0) w
      (fun i => normal2 (ax i) G C))
    (hc : Invoices Q U₀ M count) (hf : Prime F)
    (hdiv : ∀ f ∈ enlarge (liftSystem Fν l₀.π (N.V j₀)), l₀.π F ∣ f) :
    Q.Factor U₀ w count (Multi.orders N l₀.π (fun i => l₀.image (M i)) C F)
      (rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F)) := by
  have he : rate l₀.u l₀.D l₀.n (d₀ 0) (l₀.π F) = l₀.magnitude F := by
    rw [l₀.volume_eq p];exact l₀.price_eq hf.ne_zero
  by_cases ht : ∃ i ∈ U₀, F ∈ M i
  · obtain ⟨i,hi,hh⟩ := ht
    have hu : l₀.π F ∈ l₀.image (M i) := by
      rw [← Ideal.mem_comap,l₀.center (hp i)]
      exact hh
    obtain ⟨g,hg,hg',hg''⟩ := incident_factor l₀.e (l₀.layer_ne p) hf
      (l₀.prime (hp i)).ne_top hu hdiv
    have hb : SmallFactor F := factorBox hg'' hg' (hbox hg)
    by_cases h : Fixed F
    · rw [he]
      exact l₀.fixed_bill q hs hm hp hd.nonneg hc hf h hb
    obtain ⟨j,hj,hw⟩ := moving_deriv q hb h
    have hy := incident_nz l₀.e hf (l₀.prime (hp i)).ne_top hu hj
    have hdim : Fintype.card (Fin 5) = l₀.n + 2 + Fintype.card ν := by
      have := l₀.add;rw [Fintype.card_fin];omega
    refine hd.moving (E:=l₀.u) p7000 p.stage p.second hdim ?_ hf.ne_zero hj hw hy
      (generic_deriv l₀.e l₀.u j F) ?_ ?_
    · intro i' _
      rw [l₀.center (hp i'),(hp i').size,l₀.add]
    · rw [he]
      exact (l₀.floor hm (hl i hi) hf.ne_zero hh).1
    intro k hk
    have hpk := hp k
    cases hh' : ax k with
    | true =>
      rw [hh'] at hpk
      left
      rw [Multi.orders,l₀.center hpk,he]
      exact l₀.axis_control hm (hl k hk) q hpk hf hb
    | false =>
      rw [hh'] at hpk
      right
      refine ⟨l₀.touching q hpk,?_⟩
      simp [normal2,hs.ratio,hm.heavy]
  push Not at ht
  left
  rw [he]
  refine ⟨l₀.cost_nonneg _,?_⟩
  intro i hi
  rw [Multi.orders,l₀.center (hp i),Nat.eq_zero_of_not_pos
    (mt (van_pos N (hp i).prime hf.ne_zero).mp (ht i hi)),Nat.cast_zero,zero_div]
end Lens
end Iris71.Geo
end
end

/- AtlasLensSource71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
open MvPolynomial (degreeOf pderiv rename)
variable {F H : R} {i₀ : Fin 5}
variable {τ ι ν : Type} [Fintype τ] [Fintype ι] [Fintype ν]
variable {Q : Motion}
namespace Lens
variable (l₀ : Lens τ ι ν)
local notation "Fν" => Param Ω ν
local instance : Infinite (Param Ω ν) := Infinite.of_injective _ (algebraMap Ω (Param Ω ν)).injective
variable {κ : Type} {U₀ : Finset κ} {M : κ → Ideal R} {ax : κ → Bool}
variable {w t count : κ → ℚ} {j₀ : ℕ} {d₀ : ℕ → ℕ}
theorem layer (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (p : LayerData l₀.u l₀.lim (liftSystem Fν l₀.π (N.V j₀)) (l₀.n+2) x d₀)
    (ht : j₀ ≤ N.T) (hx : 0 < x) (hbox : N.V j₀ ≤ boxSpace slots Ω 88021 28892 limits)
    (hn : Set.InjOn M U₀) (hp : ∀ i, Parent (M i) (ax i))
    (hw : ∀ i ∈ U₀, w i = l₀.bill E (ax i) (M i))
    (hl : ∀ i ∈ U₀, l₀.Screen Q (M i)) (hc : Invoices Q U₀ M count)
    (hz : ∀ i ∈ U₀, age N C (M i) ≤ t i) :
    Q.Layer ℕ U₀ w t count x (j₀ / unitC C) := by
  have h := l₀.targets q hs hm hn hp hw
  rw [←l₀.volume_eq p] at h
  exact layer_motion p h.some hx ht le_rfl
    (by intro i hi; rw [l₀.center (hp i)]; exact hz i hi)
    (fun _ => l₀.per_factor q hs hm p hbox hp hl h.some hc)
theorem Invoices.lift (hc : Invoices Q U₀ M count) {I : Finset κ} (hi : I ⊆ U₀) :
    Invoices Q I.attach (fun j => M j) (fun j => count j) := by
  intro F hf hh hb hl S hS hs
  have h := hc F hf hh hb hl (S.image Subtype.val)
    (by intro i h;obtain ⟨k,_,rfl⟩ := mem_image.mp h;exact hi k.property)
    (by intro i h;obtain ⟨k,hk,rfl⟩ := mem_image.mp h;exact hs k hk)
  rw [sum_image (fun _ _ _ _ he => Subtype.ext he)] at h
  exact h
theorem source (q : Weigh N G C) (hs : ScaleEq G C E) (hm : l₀.Compatible Q E)
    (hF : Focus N l₀.π l₀.u l₀.lim (unitC C) (l₀.n+2) rows)
    (hbox : ∀ j, N.V j ≤ boxSpace slots Ω 88021 28892 limits)
    (hw : ∀ i ∈ U₀, 0 ≤ w i) (ht : ∀ i ∈ U₀, 0 ≤ t i)
    (hprice : ∀ i ∈ U₀, Q.f * w i ≤ count i)
    (hn : ∀ i ∈ U₀, w i ≠ 0 → ∀ j ∈ U₀, w j ≠ 0 → M i = M j → i = j)
    (hp : ∀ i ∈ U₀, w i ≠ 0 → Parent (M i) (ax i) ∧ w i = l₀.bill E (ax i) (M i) ∧
      l₀.Screen Q (M i) ∧ age N C (M i) ≤ t i)
    (hc : Invoices Q U₀ M count) : Q.Source ℕ rows U₀ w t count := by
  refine ⟨hw,ht,hprice,?_⟩
  intro I hI _ i hi hR
  obtain ⟨j,d,hj,he,hd⟩ := hF.layer i hi hR
  let J := I.filter (fun k => w k ≠ 0)
  have hj' : J ⊆ I := filter_subset _ _
  have hU := hj'.trans hI
  have hne (k : J) : w k ≠ 0 := (mem_filter.mp k.property).2
  have hp' (k : J) := hp k (hU k.property) (hne k)
  rw [←he]
  apply Motion.Layer.inclusion hj' (fun k hk hn => by
    by_contra h;exact hn (mem_filter.mpr ⟨hk,h⟩))
  exact l₀.layer (M:=fun k : J => M k) (ax:=fun k => ax k) q hs hm hd hj hR (hbox j)
    (fun k _ i _ h => Subtype.ext (hn k (hU k.property) (hne k) i (hU i.property) (hne i) h))
    (fun k => (hp' k).1) (fun k _ => (hp' k).2.1) (fun k _ => (hp' k).2.2.1)
    (hc.lift hU) (fun k _ => (hp' k).2.2.2)
end Lens
end Iris71.Geo
end
end

/- AtlasPaneSum71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Iris71.Geo
open Atlas71 Atlas71.Multi Atlas71.Physical Koala73.Geometry Finset Module
open scoped Classical
variable {J P : Ideal R} {L : List System} {U V : System}
variable {n i j G C : ℕ} {N : Net Ω (Fin 5)}
open Iris71.Dual (A B)
variable {axis : Bool} {d : ℕ}
variable {E z s r b a x : ℚ}
variable {μ : ℚ} {rows : Layers μ}
variable {k l : ℕ}
local notation "unitC" => Atlas71.Physical.factor
namespace Pane
variable (p : Pane)
variable {ι : Type} {U₀ : Finset ι} {M : ι → Ideal R}
variable {f : ι → Bool} {t : ι → ℚ} {d₀ : ι → ℕ}
local instance : Infinite (Generic 1) := Infinite.of_injective _ (algebraMap Ω (Generic 1)).injective
def payment (E b r : ℚ) (P : Ideal R) (k : ℕ) := share b k r (p.cost E P k)
theorem pay_nn (hs : 0 < E) (hb : 0 ≤ b) (hr : 0 ≤ r) (hp : Child P k) :
    0 ≤ p.payment E b r P k := by
  have := p.child_nonneg hs hp
  unfold payment share
  split <;> positivity
theorem coarse (q : Weigh N G C) (hs : ScaleEq G C E) (hz : 0 ≤ z) (hs' : 0 < s)
    (hF : Focus N p.π fourSlots (rest p.o limits) (unitC C) 4 rows)
    (hn : Set.InjOn M U₀) (hp : ∀ i ∈ U₀, Parent (M i) (f i))
    (ht : ∀ i ∈ U₀, Early N C (M i) z s (t i)) (hl : ∀ i ∈ U₀, z ≤ t i) :
    CoarseSource rows z s (E*Dual.V) U₀ (fun i => p.actual E (f i) (M i)) t := by
  refine hF.coarse (L:=fun i => p.image (M i)) hs' hz (mul_pos hs.large Dual.V_pos) ?_
    (fun i hi => p.site_parent q hs (hp i hi) (ht i hi)) hl
  intro i hi j hj h
  have h₁ := hp i hi
  have h₂ := hp j hj
  have h₃ := p.compare h₁.prime (p.ind h₁.prime h₁.seeds) h₂.prime (p.ind h₂.prime h₂.seeds) h
  exact hn hi hj (prime_eq_of_dim h₁.prime h₂.prime.ne_top h₃ (by rw [h₁.size,h₂.size]))
theorem child_compare (hn : ∀ i ∈ U₀, ∀ j ∈ U₀, M i ≤ M j → i = j)
    (hp : ∀ i ∈ U₀, Child (M i) (d₀ i)) :
    ∀ i ∈ U₀, ∀ j ∈ U₀, p.image (M i) ≤ p.image (M j) → i = j := by
  intro i hi j hj h
  exact hn i hi j hj (p.compare (hp i hi).prime (p.child_ind (hp i hi)) (hp j hj).prime
    (p.child_ind (hp j hj)) h)
theorem pressure (q : Weigh N G C) (hs : ScaleEq G C E) (hs' : 0 < s) (hb : 0 ≤ b)
    (hF : Focus N p.π fourSlots (rest p.o limits) (unitC C) 4 rows)
    (hn : ∀ i ∈ U₀, ∀ j ∈ U₀, M i ≤ M j → i = j)
    (hp : ∀ i ∈ U₀, Child (M i) (d₀ i))
    (ht : ∀ i ∈ U₀, Later N C (M i) (d₀ i) z s b (t i))
    (hl : ∀ i ∈ U₀, 0 ≤ t i) (hr : ∀ i ∈ U₀, t i ≤ childCap s) :
    Pressure rows z s b (∑ i ∈ U₀, p.payment E b (t i) (M i) (d₀ i)) :=
  hF.pressure (L:=fun i => p.image (M i)) (q:=fun i => p.cost E (M i) (d₀ i)) (k:=d₀)
    hs' hb (p.child_compare hn hp) (fun i hi => p.site_child q hs (hp i hi) (ht i hi))
    (fun i hi => (hp i hi).small) hl hr
end Pane
end Iris71.Geo
end
end

/- IrisDualRoot -/
section
namespace Iris71.Dual
structure Step where
  g : ℕ
  v : ℕ
  y : ℕ
def Step.large (a : Step) : Bool :=
  decide ((unit+timesUp 119700000 a.g)*unit ≤ a.v^2)
def Phase.recN (P : Phase) (g : ℕ) := reciprocalN (P.L₂*g)
def Phase.argument (P : Phase) (g h : ℕ) :=
  overUp (timesUp (timesUp g g) h) (P.recN g)
def Step.root (a : Step) (P : Phase) (h : ℕ) : Bool :=
  decide (P.recN a.g = 0 ∨ (P.argument a.g h)^3 * unit ≤ a.y^4)
def Step.top (a : Step) (P : Phase) (h : ℕ) : ℕ :=
  if P.recN a.g = 0 then 265*unit else
    min (265*unit) (timesUp 649064 (timesUp a.g h)+timesUp 167182 a.y)
variable {a : Step} {P : Phase} {z : Entry} {h t y : ℕ}
theorem Step.large_bound (hv : a.large = true) :
    1+val 119700000 * val a.g ≤ (val a.v)^2 := by
  apply le_trans (add_le_add le_rfl (le_timesUp _ _))
  rw [← val_unit, ← val_add]
  have h' := Nat.cast_le (α := ℚ) |>.mpr (of_decide_eq_true hv)
  push_cast at h'
  have := unit_q
  unfold val Certificate.rat
  field_simp
  push_cast
  linarith only [h']
theorem root_bound (hv : t^3 * unit ≤ y^4) : (val t)^3 ≤ (val y)^4 := by
  have h' := Nat.cast_le (α := ℚ) |>.mpr hv
  push_cast at h'
  have := unit_q
  unfold val Certificate.rat
  field_simp
  linarith only [h']
theorem Phase.recN_bound (P : Phase) (g : ℕ) :
    val (P.recN g) ≤ reciprocal (P.L₂*val g) :=
  reciprocalN_le (val_scale _ _).ge
theorem Phase.argument_bound (P : Phase) (g h : ℕ) (hu : 0 < P.recN g) :
    val g ^2 * val h / reciprocal (P.L₂*val g) ≤ val (P.argument g h) := by
  have hn := P.recN_bound g
  apply (div_le_iff₀ ((val_pos hu).trans_le hn)).mpr
  apply le_trans _ (mul_le_mul_of_nonneg_left hn (val_nn _))
  apply le_trans _ (le_overUp _ hu)
  rw [sq]
  exact (mul_le_mul_of_nonneg_right (le_timesUp _ _) (val_nn _)).trans (le_timesUp _ _)
theorem Step.top_bound (hz : Charged P z) (hb : P.Sleeping z)
    (hg : z.G ≤ val a.g) (hh : z.J - z.G/2 ≤ val h)
    (hu : a.root P h = true) : z.N ≤ val (a.top P h) := by
  have hn : z.N ≤ val (265*unit) := by rw [val_whole]; norm_num; exact hz.limit
  unfold top
  split
  · exact hn
  rename_i he
  rw [val_min,val_add]
  refine le_min hn ?_
  have hp : 0 < P.recN a.g := Nat.pos_of_ne_zero he
  have hx := (val_pos hp).trans_le (P.recN_bound _)
  have hy := root_bound ((of_decide_eq_true hu).resolve_left he)
  have ht : (val a.g ^ 2 * val h / reciprocal (P.L₂ * val a.g)) ^ 3 ≤ val a.y ^ 4 :=
    (pow_le_pow_left₀ (div_nonneg (mul_nonneg (sq_nonneg _) (val_nn _)) hx.le)
      (P.argument_bound _ _ hp) _).trans hy
  apply le_trans (hb _ hg _ hh hx _ (val_nn a.y) ht)
  rw [mul_assoc]
  exact add_le_add (timesUp₂ _ _ _) (le_timesUp _ _)
theorem Step.sleeping_price (hz : Charged P z) (hb : P.Sleeping z)
    (hg : z.G ≤ val a.g) (hh : z.J - z.G/2 ≤ val h)
    (hu : a.root P h = true) : Price z (val 0) (val 0) (val (a.top P h)) :=
  ⟨by simpa using hz.front, by simpa using hz.reverseHalf, top_bound hz hb hg hh hu⟩
end Iris71.Dual
end

/- IrisDualProjected -/
section
namespace Iris71.Dual
def Phase.projectN (P : Phase) (W : Window) (d c : ℕ) :=
  P.payoutN W.r (P.directN W.r (timesUp 101000000 d) c)
variable {P : Phase} {W : Window} {z : Entry} {a : Step} {c d g : ℕ} {D : ℚ → ℚ}
theorem Phase.Projected.bound (hp : 0 < P.C) (hi : W.Inside z) (hz : z.Basic)
    (hc : 0 < c) (hh : z.H ≤ val c) (hq : P.Projected z D)
    (hd : Active z (val W.r) → 0 < D (val W.r) ∧ D (val W.r) ≤ val d) :
    val (P.projectN W d c) * z.N ≤ z.Q := by
  apply Phase.Paid.localBound hp (hq _ hh) hz hi
  intro ht
  obtain ⟨hl,hr⟩ := hd ht
  exact P.directN_le W.r (mul_pos (val_pos (by decide)) hl)
    ((mul_le_mul_of_nonneg_left hr (val_nn _)).trans (le_timesUp _ _)) hc
theorem Phase.Projected.low (hp : 0 < P.C) (hi : W.Inside z) (hz : z.Basic)
    (hc : 0 < W.C) (hg : z.G ≤ val g) (hq : ∀ x ≥ z.G, P.Projected z (fun _ => lowDegree x)) :
    val (P.projectN W (lowDegreeN g) W.C) * z.N ≤ z.Q :=
  (hq _ hg).bound hp hi hz hc hi.front (fun _ => ⟨lowDegree_pos _,lowDegreeN_bound g⟩)
theorem Phase.Projected.high (hp : 0 < P.C) (hi : W.Inside z) (hz : z.Basic)
    (hc : 0 < W.H) (hh : z.H ≤ val W.H)
    (hg : z.G ≤ val g) (hx : 0 < val g) (hq : ∀ x ≥ z.G, P.Projected z (fun _ => jetDegree x)) :
    val (P.projectN W (jetDegreeN g) W.H) * z.N ≤ z.Q :=
  (hq _ hg).bound hp hi hz hc hh (fun _ => ⟨jetDegree_pos hx,jetDegreeN_bound g⟩)
theorem Phase.LargePaid.bound (hp : 0 < P.C) (hi : W.Inside z) (hz : z.Basic)
    (hc : 0 < W.H) (hh : z.H ≤ val W.H) (hg : z.G ≤ val a.g) (hx : 0 < val a.g)
    (hv : a.large = true) (hq : P.LargePaid z) :
    val (P.projectN W (invDegreeN a.g W.r a.v) W.H) * z.N ≤ z.Q := by
  apply (hq _ hg _ (val_nn _) (Step.large_bound hv)).bound hp hi hz hc hh
  intro ht
  have hr : 0 < W.r := Nat.pos_of_ne_zero fun h =>
    ht.2.1.ne' (by rw [h,val_zero])
  exact ⟨lt_of_lt_of_le (jetDegree_pos hx) (le_max_left _ _),invDegreeN_bound _ _ hr⟩
theorem floor_half {l b : ℕ} {x u : ℚ} (hl : val l ≤ x)
    (hv : x/2 ≤ u) (hb : u ≤ val b) :
    l ≤ 2*b ∧ u-x/2 ≤ val (b-l/2) := by
  constructor
  · apply val_le.mp
    rw [val_scale]
    norm_num
    linarith only [hl,hv,hb]
  · rw [val_ramp]
    apply le_max_of_le_right
    linarith only [hl,hb,val_half l]
end Iris71.Dual
end

/- IrisDualLow -/
section
namespace Iris71.Dual
open Certificate
def Score.low (s : Score) (P : Phase) (W : Window) (l g : ℕ) : Bool :=
  let u := P.lowRateN g
  let q := P.projectN W (lowDegreeN g) W.C
  s.direct P .base l u W.C 364898893 0 q &&
    (if l ≤ W.g then s.direct P .weak l u (min W.C W.h) (265*unit) 0 q else true) &&
    (if l ≤ 2*W.H then s.direct P .front l u W.H (265*unit) 0 q else true)
variable {P : Phase} {W : Window} {z : Entry} {p : Parameters} {w : Weights}
variable {l g n ρ : ℕ}
theorem Score.low_sound (hp : 0 < P.C) (hi : W.Inside z) (hz : Charged P z)
    (hc : 0 < W.C) (hl : val l ≤ z.G) (hg : z.G ≤ val g) (hcase : LowCase z.family n ρ)
    (hb : ∀ x ≥ z.G, Price z (P.lowRate x) (val ρ) (val n))
    (hq : ∀ x ≥ z.G, P.Projected z (fun _ => lowDegree x))
    (hs : (w.atTime p W.t).low P W l g = true) :
    z.N ≤ w.charge p z := by
  have hq' := Phase.Projected.low hp hi hz.toBasic hc hg hq
  have hb' := (hb _ hg).round hz.samples (P.lowRateN_bound _) le_rfl
  unfold low at hs
  dsimp only at hs
  obtain ⟨h₀₁,h₂⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp h₀₁
  have side := fun h : l ≤ 2*W.H => by
    rw [ite_eq_left h] at h₂
    exact h₂
  generalize hf : z.family = f at hcase
  cases hcase with
  | medium =>
    have hG : z.G ≤ val W.g := by simpa [Entry.g,hf,Family.useG] using hi.g
    have hH : z.H ≤ val W.h := by simpa [Entry.h,hf,Family.useH] using hi.h
    rw [ite_eq_left (val_le.mp (hl.trans hG))] at h₁
    exact direct_sound hb' hz hf (by rw [val_min]; exact le_min hi.front hH) hl hq' hi.right h₁
  | front =>
    have hH : z.H ≤ val W.H := by simpa [Entry.sH,hf,Family.strongH] using hi.H
    exact direct_sound hb' hz hf hH hl hq' hi.right (side (floor_half hl hz.front hH).1)
  | cheap => exact direct_sound hb' hz hf hi.front hl hq' hi.right h₀
end Iris71.Dual
end

/- IrisDualHigh -/
section
namespace Iris71.Dual
open Certificate
def Score.high (s : Score) (P : Phase) (W : Window) (l : ℕ) (a : Step) : Bool :=
  if l ≤ W.G ∧ l ≤ 2*W.H then
    let h := W.H-l/2
    let q := P.projectN W (invDegreeN a.g W.r a.v) W.H
    a.large && a.root P h &&
      s.direct P .full l (P.properRateN a.g) W.H (265*unit) 0
        (P.projectN W (jetDegreeN a.g) W.H) &&
      s.direct P .full l («over» unit (graphCostN a.g h)) W.H (265*unit) 0 q &&
      s.direct P .full l 0 W.H (a.top P h) 0 q
  else true
def Step.check (a : Step) (s : Score) (P : Phase) (W : Window) (l : ℕ) :=
  s.low P W l a.g && s.high P W l a
variable {P : Phase} {W : Window} {z : Entry} {p : Parameters} {w : Weights}
variable {a : Step} {l : ℕ}
theorem Price.round_zero {x : ℚ} {u : ℕ} (h : Price z x 0 265)
    (hn : 0 ≤ z.N) (hu : val u ≤ x) : Price z (val u) (val 0) (val (265*unit)) := by
  have hr : Price z x 0 (val (265*unit)) := by rw [val_whole]; norm_num; exact h
  exact hr.round hn hu val_zero.le
theorem Step.sound (hp : 0 < P.C) (hi : W.Inside z) (hz : Charged P z)
    (hc : 0 < W.C) (hd : 0 < W.H) (hl : val l ≤ z.G)
    (hx : 0 < z.G) (hg : z.G ≤ val a.g) (hr : Linked P z)
    (hs : a.check (w.atTime p W.t) P W l = true) :
    z.N ≤ w.charge p z := by
  have hx' := hx.trans_le hg
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp hs
  have high := fun hf : z.family = .full => by
    have hG : z.G ≤ val W.G := by simpa [Entry.sG,hf,Family.strongG] using hi.G
    have hH : z.H ≤ val W.H := by simpa [Entry.sH,hf,Family.strongH] using hi.H
    have hJ : z.J ≤ val W.H := by simpa [Entry.sJ,hf,Family.strongJ] using hi.J
    obtain ⟨hlt,hh⟩ := floor_half hl hz.front hH
    have hj := (floor_half hl hz.reverseHalf hJ).2
    have hlg := val_le.mp (hl.trans hG)
    rw [Score.high,ite_eq_left (And.intro hlg hlt)] at h₁
    simp only [Bool.and_eq_true] at h₁
    exact And.intro hH (And.intro hh (And.intro hj h₁))
  cases hr with
  | low hf hb hq => exact Score.low_sound hp hi hz hc hl hg hf hb hq h₀
  | proper hf hb hq =>
    obtain ⟨hH,_,_,⟨⟨⟨_,hs⟩,_⟩,_⟩⟩ := high hf
    have hq' := Phase.Projected.high hp hi hz.toBasic hd hH hg hx' hq
    have hb' := (hb _ hg).round_zero hz.samples (P.properRateN_bound _)
    exact Score.direct_sound hb' hz hf hH hl hq' hi.right hs
  | graph hf hb hq =>
    obtain ⟨hH,hh,_,⟨⟨⟨⟨hv,_⟩,_⟩,hs⟩,_⟩⟩ := high hf
    have hq' := Phase.LargePaid.bound hp hi hz.toBasic hd hH hg hx' hv hq
    have hb' := (hb _ hg _ hh).round_zero hz.samples (graphRateN_bound _ hx')
    exact Score.direct_sound hb' hz hf hH hl hq' hi.right hs
  | dormant hf hb hq =>
    obtain ⟨hH,_,hj,⟨⟨⟨⟨hv,hu⟩,_⟩,_⟩,hs⟩⟩ := high hf
    have hq' := Phase.LargePaid.bound hp hi hz.toBasic hd hH hg hx' hv hq
    have hb' := Step.sleeping_price hz hb hg hj hu
    exact Score.direct_sound hb' hz hf hH hl hq' hi.right hs
end Iris71.Dual
end

/- IrisDualPlan -/
section
namespace Iris71.Dual
open Certificate Finset
structure Strip where
  size : ℕ
  step : ℕ → Step
def Strip.left (S : Strip) (i : ℕ) := if i = 0 then 15000000 else (S.step (i-1)).g
def Strip.check (S : Strip) (s : Score) (P : Phase) (W : Window) : Bool :=
  decide (0 < S.size ∧ 2*W.C ≤ (S.step (S.size-1)).g) &&
    allN S.size fun i => (S.step i).check s P W (S.left i)
structure Plan where
  atlas : Atlas
  row : ℕ → ℕ
  strip : ℕ → Strip
  w : Weights
def Plan.check (A : Plan) (k : ℕ) (P : Phase) (p : Parameters) (D : Catalog) : Bool :=
  decide (0 < P.C) && A.w.free P &&
    allN A.atlas.size fun i =>
      let W := A.atlas.window i
      let s := A.w.atTime p W.t
      decide (0 < W.C ∧ 0 < W.H) && s.small P W && D.axes k s P W && (A.strip i).check s P W
def Plan.fits (A : Plan) (b : Bin) (n : ℕ) : Bool :=
  A.atlas.covers b.table A.row && A.w.check b n
structure Bound (P : Phase) (p : Parameters) (D : Catalog) (b : Bin) (n : ℕ) : Prop where
  result : ∀ {ι : Type*} {I : Finset ι} {r : ι → Entry},
    b.table.Valid → Upper I r b.table → Totals p b r I →
    (∀ i ∈ I, (r i).Basic) → (∀ i ∈ I, Local P D (r i)) →
    (∑ i ∈ I, (r i).N) ≤ val n
variable {P : Phase} {W : Window} {z : Entry} {p : Parameters} {w : Weights}
variable {S : Strip} {A : Plan} {D : Catalog} {b : Bin} {n : ℕ}
theorem Strip.cover (hs : 0 < S.size) (hl : val 15000000 ≤ z.G)
    (hu : z.G ≤ val (S.step (S.size-1)).g) :
    ∃ i < S.size, val (S.left i) ≤ z.G ∧ z.G ≤ val (S.step i).g := by
  by_contra! h
  have hh : ∀ i < S.size, val (S.step i).g < z.G := by
    intro i
    induction i with
    | zero => exact fun hi => h _ hi hl
    | succ i ih =>
      intro hi
      exact h _ hi (by simpa [left] using (ih (Nat.lt_of_succ_lt hi)).le)
  exact (hh (S.size-1) (Nat.sub_lt hs (by decide))).not_ge hu
theorem Strip.sound (hp : 0 < P.C) (hi : W.Inside z) (hz : Charged P z)
    (hc : 0 < W.C) (hd : 0 < W.H) (hl : val 15000000 ≤ z.G) (hr : Linked P z)
    (hs : S.check (w.atTime p W.t) P W = true) :
    z.N ≤ w.charge p z := by
  obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp hs
  obtain ⟨h₀,h₁⟩ := of_decide_eq_true hu
  have hh : z.G ≤ val (2*W.C) := by
    rw [val_scale]
    norm_num
    linarith only [hz.front,hi.front]
  obtain ⟨i,hh',hl',hg⟩ := cover h₀ hl (hh.trans (val_le.mpr h₁))
  exact Step.sound hp hi hz hc hd hl' ((val_pos (by decide)).trans_le hl) hg hr
    (allN_eq.mp hv i hh')
theorem Plan.local_bound {k : ℕ} (hd : D.valid = true) (ha : A.check k P p D = true)
    {i : ℕ} (hi : i < A.atlas.size) (hw : (A.atlas.window i).Inside z)
    (hz : z.Basic) (hc : Local P D z) (hk : z.Q ≤ rat 200 k) :
    z.N ≤ A.w.charge p z := by
  obtain ⟨h₀,h₁⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨hP,hF⟩ := Bool.and_eq_true_iff.mp h₀
  have hp := of_decide_eq_true hP
  have hm := allN_eq.mp h₁ i hi
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hm
  obtain ⟨⟨⟨⟨hh,hj⟩,hs⟩,hx⟩,hl⟩ := hm
  cases hc with
  | free ht hf hq => exact Weights.free_sound hp hF ht hz hf hq
  | small hc hq => exact Score.small_sound hp hw hz hc hq hs
  | axis hc ha => exact Catalog.sound hp hd hw hc ha hk hx
  | linked hc hg ha => exact Strip.sound hp hw hc hh hj hg ha hl
theorem Plan.sound {k : ℕ} (hd : D.valid = true) (ha : A.check k P p D = true)
    (hc : A.fits b n = true) (hk : b.upper ≤ k) : Bound P p D b n := by
  obtain ⟨hc',hn⟩ := Bool.and_eq_true_iff.mp hc
  refine ⟨?_⟩
  intro ι I r hv hu ht hz hl
  apply ht.bound (Weights.check.sound hn)
  intro z h
  obtain ⟨i,hi,hw⟩ := Atlas.exists_window hc' hv hu hz h
  refine local_bound hd ha hi hw (hz z h) (hl z h) ?_
  have hq := Finset.single_le_sum (f:=fun j => (r j).Q)
    (fun j hj => (hz j hj).charge) h
  exact hq.trans (ht.Q.trans ((rat_le (by decide : 0 < 200)).mpr hk))
end Iris71.Dual
end

/- IrisDualSource -/
section
namespace Iris71.Dual
open Certificate Finset
structure Sources (κ : Type*) {ι : Type*} (p : Parameters) (P : Phase) (D : Catalog)
    (I : Finset ι) (r : ι → Entry) (L : Layers (val p.mass)) (Q : ℚ) : Prop where
  basic : ∀ i ∈ I, (r i).Basic
  localBound : ∀ i ∈ I, Local P D (r i)
  total : (∑ i ∈ I, (r i).Q) ≤ Q
  pressure : Pressure L (val 250000) (val p.gap) (val 205000) Q
  sG : Motion.Source κ p.G L I (fun i => (r i).sG) (fun i => (r i).t) (fun i => (r i).N)
  sH : Motion.Source κ p.H L I (fun i => (r i).sH) (fun i => (r i).t) (fun i => (r i).N)
  sJ : Motion.Source κ p.H L I (fun i => (r i).sJ) (fun i => (r i).t) (fun i => (r i).N)
  g : Motion.Source κ p.g L I (fun i => (r i).g) (fun i => (r i).t) (fun i => (r i).N)
  h : Motion.Source κ p.h L I (fun i => (r i).h) (fun i => (r i).t) (fun i => (r i).N)
  H : CoarseSource L (val 250000) (val p.gap) (p.G.E*p.G.V) I
    (fun i => (r i).H) (fun i => (r i).t)
  J : CoarseSource L (val 250000) (val p.gap) (p.G.E*p.G.V) I
    (fun i => (r i).J) (fun i => (r i).t)
universe u v
variable {κ : Type v} {ι : Type u} {p : Parameters} {P : Phase} {D : Catalog} {I : Finset ι}
variable {r : ι → Entry} {L : Layers (val p.mass)} {Q : ℚ} {b : Bin} {n : ℕ}
theorem Sources.mass (h : Sources κ p P D I r L Q) {f : ι → ℚ} (hf : ∀ i ∈ I, 0 ≤ f i) :
    Mass I f (fun i => (r i).t) (val 250000) (val 5310000) :=
  ⟨hf,fun i hi => (h.basic i hi).time,fun i hi => (h.basic i hi).endTime⟩
theorem Sources.sum_bound (h : Sources κ p P D I r L Q)
    (hs : b.Selected L Q) (hv : Bin.Valid.{u,v,u,v,u,v,u,v,u} b p) (hd : Bound.{u} P p D b n) :
    (∑ i ∈ I, (r i).N) ≤ val n := by
  have g := hv.weakG hs.2 h.g (h.mass h.g.nonneg)
  have h' := hv.weakH hs.2 h.h (h.mass h.h.nonneg)
  have H := hv.coarse hs.2 h.H (h.mass h.H.nonneg)
  have J := hv.coarse hs.2 h.J (h.mass h.J.nonneg)
  apply hd.result hv.grid _ _ h.basic h.localBound
  · exact ⟨hv.strongG hs.2 h.sG,hv.strongH hs.2 h.sH,hv.strongH hs.2 h.sJ,
      g.pref,h'.pref,H.pref,J.pref⟩
  · exact ⟨h.total.trans hs.1,⟨g.moment₀,g.moment₁⟩,⟨h'.moment₀,h'.moment₁⟩,
      ⟨H.moment₀,H.moment₁⟩,⟨J.moment₀,J.moment₁⟩⟩
end Iris71.Dual
end

/- IrisConfig -/
section
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
namespace Iris71.Certificate.Data
def cfg880G : Motion :=
  ⟨3, (15803 / 1000), (92151602049024 / 682029720077824), (88024 / 21672), (355535099409357 / 166511162128375), 11,
    (1266700866061 / 1000000000000000), (300 / 10000), Or.inl rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,(1000/1000)⟩
def rates880G : Rates := ⟨1000000000000000000000, 4061646363971945367294, 2135202798808468712164, 2279444020102021958949, 2228967857251052743192, 1067553874214686212255, 194109345346224428379, 411026859625231792781⟩
theorem valid880G : rates880G.Valid cfg880G := by
  constructor <;> norm_num [rates880G, cfg880G, rat]
def cfg880H : Motion :=
  ⟨4, (15803 / 1000), (92151602049024 / 682029720077824), (88024 / 28896), (474046799212476 / 166511162128375), 11,
    (1266700866061 / 1000000000000000), (303 / 10000), Or.inr rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,(1000/1000)⟩
def rates880H : Rates := ⟨1000000000000000000000, 3046234772978959025470, 2135202798808468712164, 2279444020102021958949, 1253794419703717168046, 1067553874214686212255, 258812460461632571172, 964639494536664273485⟩
theorem valid880H : rates880H.Valid cfg880H := by
  constructor <;> norm_num [rates880H, cfg880H, rat]
def cfg880g : Motion :=
  ⟨3, (15803 / 1000), (92151602049024 / 682029720077824), (95307986 / 24914673), (355535099409357 / 166511162128375), 11,
    (1266700866061 / 1000000000000000), (300 / 10000), Or.inl rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,(1000/1000)⟩
def rates880g : Rates := ⟨1000000000000000000000, 3825375753476676173915, 2135202798808468712164, 2279444020102021958949, 1977187206247680438441, 1067553874214686212255, 194109345346224428379, 411026859625231792781⟩
theorem valid880g : rates880g.Valid cfg880g := by
  constructor <;> norm_num [rates880g, cfg880g, rat]
def cfg880h : Motion :=
  ⟨4, (15803 / 1000), (92151602049024 / 682029720077824), (23087077759 / 7830325800), (474046799212476 / 166511162128375), 11,
    (1266700866061 / 1000000000000000), (303 / 10000), Or.inr rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,(1000/1000)⟩
def rates880h : Rates := ⟨1000000000000000000000, 2948418539494231517161, 2135202798808468712164, 2279444020102021958949, 1174567166823450313580, 1067553874214686212255, 258812460461632571172, 964639494536664273485⟩
theorem valid880h : rates880h.Valid cfg880h := by
  constructor <;> norm_num [rates880h, cfg880h, rat]
def cfg1080G : Motion :=
  ⟨3, (404 / 27), (92151602049024 / 682029720077824), (88024 / 21672), (2693087907104 / 1332089297027), 11,
    (1541308001784 / 1000000000000000), (300 / 10000), Or.inl rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,(1000/1000)⟩
def rates1080G : Rates := ⟨1000000000000000000000, 4061646363971945367294, 2021702233562360076296, 2166492579202104697145, 2228967857251052743192, 1071618037135278514589, 183791112142032734209, 918769384299768172090⟩
theorem valid1080G : rates1080G.Valid cfg1080G := by
  constructor <;> norm_num [rates1080G, cfg1080G, rat]
def cfg1080H : Motion :=
  ⟨4, (404 / 27), (92151602049024 / 682029720077824), (88024 / 28896), (10772351628416 / 3996267891081), 11,
    (1541308001784 / 1000000000000000), (303 / 10000), Or.inr rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,(1000/1000)⟩
def rates1080H : Rates := ⟨1000000000000000000000, 3046234772978959025470, 2021702233562360076296, 2166492579202104697145, 1253794419703717168046, 1071618037135278514589, 245054816189376978945, 1222794468964840214463⟩
theorem valid1080H : rates1080H.Valid cfg1080H := by
  constructor <;> norm_num [rates1080H, cfg1080H, rat]
def cfg1080g : Motion :=
  ⟨3, (404 / 27), (92151602049024 / 682029720077824), (95307986 / 24914673), (2693087907104 / 1332089297027), 11,
    (1541308001784 / 1000000000000000), (300 / 10000), Or.inl rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,(1000/1000)⟩
def rates1080g : Rates := ⟨1000000000000000000000, 3825375753476676173915, 2021702233562360076296, 2166492579202104697145, 1977187206247680438441, 1071618037135278514589, 183791112142032734209, 918769384299768172090⟩
theorem valid1080g : rates1080g.Valid cfg1080g := by
  constructor <;> norm_num [rates1080g, cfg1080g, rat]
def cfg1080h : Motion :=
  ⟨4, (404 / 27), (92151602049024 / 682029720077824), (23087077759 / 7830325800), (10772351628416 / 3996267891081), 11,
    (1541308001784 / 1000000000000000), (303 / 10000), Or.inr rfl,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,(1000/1000)⟩
def rates1080h : Rates := ⟨1000000000000000000000, 2948418539494231517161, 2021702233562360076296, 2166492579202104697145, 1174567166823450313580, 1071618037135278514589, 245054816189376978945, 1222794468964840214463⟩
theorem valid1080h : rates1080h.Valid cfg1080h := by
  constructor <;> norm_num [rates1080h, cfg1080h, rat]
end Iris71.Certificate.Data
end
end
end
