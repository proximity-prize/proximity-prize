import ProximityPrize.SubmissionLower.FiveCycle7044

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

private lemma finset_sum_mem_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → Exponent} {S : ι → Set Exponent} (h : ∀ i ∈ s, f i ∈ S i) :
    (∑ i ∈ s, f i) ∈ ∑ i ∈ s, S i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact Set.add_mem_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))


lemma diagonal_sum (B : Family) (t : Grade) :
    diagonalExponents B t = ∑ i : Fin 5, t i • B i := by
  ext m
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hmem : ∀ i : Fin 5, (∑ j : Fin (t i), u i j) ∈ (t i) • B i := by
      intro i
      have hstep : ∀ (k : ℕ) (f : Fin k → Exponent), (∀ j, f j ∈ B i) →
          (∑ j : Fin k, f j) ∈ k • B i := by
        intro k
        induction k with
        | zero => intro f _; simp
        | succ k ih =>
          intro f hf
          rw [Fin.sum_univ_castSucc, succ_nsmul]
          exact Set.add_mem_add (ih _ fun j => hf j.castSucc) (hf (Fin.last k))
      exact hstep (t i) (u i) (hu i)
    exact finset_sum_mem_sum Finset.univ (fun i _ => hmem i)
  · intro hm
    have hex : ∀ (s : Finset (Fin 5)) {m : Exponent}, m ∈ ∑ i ∈ s, (t i) • B i →
        ∃ u : (i : Fin 5) → Fin (t i) → Exponent,
          (∀ i ∈ s, ∀ j, u i j ∈ B i) ∧ m = ∑ i ∈ s, ∑ j, u i j := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro m hm; simp only [Finset.sum_empty, Set.mem_zero] at hm; subst hm
        exact ⟨fun _ _ => 0, fun _ h => (Finset.notMem_empty _ h).elim, by simp⟩
      | insert i s hi ih =>
        intro m hm
        rw [Finset.sum_insert hi] at hm
        rcases hm with ⟨a, ha, b, hb, rfl⟩
        obtain ⟨u, hu, rfl⟩ := ih hb
        have h1 : ∀ (k : ℕ) {a : Exponent}, a ∈ k • B i →
            ∃ v : Fin k → Exponent, (∀ j, v j ∈ B i) ∧ a = ∑ j, v j := by
          intro k
          induction k with
          | zero =>
            intro a ha; simp only [zero_smul, Set.mem_zero] at ha; subst ha
            exact ⟨fun j => j.elim0, fun j => j.elim0, by simp⟩
          | succ k ihk =>
            intro a ha; rw [succ_nsmul] at ha
            rcases ha with ⟨a1, ha1, a2, ha2, rfl⟩
            obtain ⟨v, hv, rfl⟩ := ihk ha1
            refine ⟨Fin.snoc v a2, fun j => Fin.lastCases (by simpa using ha2) (fun j' => by simpa using hv j') j, ?_⟩
            rw [Fin.sum_univ_castSucc]; simp
        obtain ⟨v, hv, rfl⟩ := h1 (t i) ha
        refine ⟨Function.update u i v, ?_, ?_⟩
        · intro k hk j
          rcases Finset.mem_insert.mp hk with rfl | hks
          · simp [hv j]
          · have hne : k ≠ i := fun he => hi (he ▸ hks)
            simp [Function.update_of_ne hne, hu k hks j]
        · rw [Finset.sum_insert hi, Function.update_self]
          congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          have hne : k ≠ i := fun he => hi (he ▸ hk)
          simp [Function.update_of_ne hne]
    obtain ⟨u, hu, rfl⟩ := hex Finset.univ hm
    exact ⟨u, fun i j => hu i (Finset.mem_univ i) j, rfl⟩

def flat (cs : Fin 4 → Class4) : Family :=
  Fin.lastCases 0 (fun i => family4 cs i.castSucc)

@[simp] lemma flat_first (cs : Fin 4 → Class4) (i : Fin 4) :
    flat cs i.castSucc = family4 cs i.castSucc := Fin.lastCases_castSucc _

@[simp] lemma flat_last (cs : Fin 4 → Class4) : flat cs (Fin.last 4) = 0 :=
  Fin.lastCases_last

instance flat_finite (cs : Fin 4 → Class4) (i : Fin 5) : Finite (flat cs i) := by
  refine Fin.lastCases ?_ ?_ i
  · rw [flat_last]; exact (Set.finite_singleton _).to_subtype
  · intro j; rw [flat_first]; infer_instance

lemma flat_zero (cs : Fin 4 → Class4) (i : Fin 5) : (0 : Exponent) ∈ flat cs i := by
  refine Fin.lastCases ?_ ?_ i
  · rw [flat_last]; rfl
  · intro j; rw [flat_first]; exact zero_mem_family4 _ _

lemma flat_eq (cs : Fin 4 → Class4) (t : Grade) :
    ∀ m ∈ diagonalExponents (flat cs) t, m 4 = 0 := by
  rintro _ ⟨u,hu,rfl⟩
  simp only [Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  have hi := hu i j
  suffices ∀ k : Fin 5, ∀ m ∈ flat cs k, m 4 = 0 from this _ _ hi
  intro k
  refine Fin.lastCases ?_ ?_ k
  · rw [flat_last]; rintro _ rfl; rfl
  · intro l; rw [flat_first,family4_castSucc]
    intro m hm
    rw [support4Cap5_eq_image] at hm
    obtain ⟨m',-,rfl⟩ := hm
    exact emb45Exp_apply_last m'

def layers (cs : Fin 4 → Class4) (h : Fin 5 → ℕ) : Family :=
  fun i => flat cs i + h i • lastSlotSet

instance layers_finite (cs : Fin 4 → Class4) (h : Fin 5 → ℕ) (i : Fin 5) :
    Finite (layers cs h i) :=
  ((Set.toFinite (flat cs i)).add (lastSlotSet_nsmul_finite _)).to_subtype

lemma layers_zero (cs : Fin 4 → Class4) (h : Fin 5 → ℕ) (i : Fin 5) :
    (0 : Exponent) ∈ layers cs h i := by
  exact ⟨_,flat_zero cs i,_,zero_mem_nsmul_lastSlotSet (h i),add_zero _⟩

lemma layers_eq (cs : Fin 4 → Class4) (h : Fin 5 → ℕ) (t : Grade) :
    diagonalExponents (layers cs h) t = diagonalExponents (flat cs) t +
      (∑ i, t i * h i) • lastSlotSet := by
  rw [diagonal_sum,diagonal_sum]
  rw [Finset.sum_smul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold layers
  rw [nsmul_add,mul_comm (t i),mul_nsmul]

def simple : Fin 5 → ℕ := fun i => if i = Fin.last 4 then 1 else 0

lemma layers_simple (cs : Fin 4 → Class4) : layers cs simple = family4 cs := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · unfold layers simple
    rw [flat_last, family4_last, ite_eq_left rfl, one_nsmul, zero_add]
  · intro j
    unfold layers simple
    rw [flat_first, ite_eq_right (Fin.castSucc_ne_last j), zero_smul, add_zero]

lemma last_interval (k : ℕ) (m : Exponent) :
    m ∈ k • lastSlotSet ↔ ∃ j ≤ k, m = Finsupp.single (4 : Fin 5) j := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul]
    constructor
    · rintro ⟨a,ha,b,hb,rfl⟩
      obtain ⟨j,hj,rfl⟩ := (ih a).mp ha
      rcases hb with rfl|hb
      · exact ⟨j,by omega,add_zero _⟩
      · change b = Finsupp.single (4 : Fin 5) 1 at hb
        subst b
        exact ⟨j+1,by omega,(Finsupp.single_add _ _ _).symm⟩
    · rintro ⟨j,hj,rfl⟩
      cases j with
      | zero => simpa only [Finsupp.single_zero,succ_nsmul] using zero_mem_nsmul_lastSlotSet (k+1)
      | succ j =>
        exact ⟨_,(ih _).mpr ⟨j,by omega,rfl⟩,_,Or.inr rfl,(Finsupp.single_add _ _ _).symm⟩

def box (cs : Fin 4 → Class4) (h : Fin 5 → ℕ) (hc : CoversCoords4 cs)
    (hh : 1 ≤ h 4) : Shape where
  B := layers cs h
  finite := layers_finite cs h
  zero := layers_zero cs h
  coords := by
    intro v
    obtain ⟨i,hi⟩ := coords_family4 hc v
    refine ⟨i,?_⟩
    rw [← layers_simple] at hi
    obtain ⟨a,ha,b,hb,he⟩ := hi
    refine ⟨a,ha,b,?_,he⟩
    obtain ⟨j,hj,hb⟩ := (last_interval _ b).mp hb
    apply (last_interval _ _).mpr
    refine ⟨j,hj.trans ?_,hb⟩
    unfold simple
    split
    · subst i; exact hh
    · exact Nat.zero_le _

end
end Koala7044.Five
