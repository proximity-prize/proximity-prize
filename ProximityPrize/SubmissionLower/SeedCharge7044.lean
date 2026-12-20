import ProximityPrize.SubmissionLower.SeedOrder7044
import ProximityPrize.SubmissionLower.SeedWeight7044

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

namespace Koala7044.Seed

open Polynomial Finset
noncomputable section


open scoped ENat
variable {R : Type*} [CommRing R] {S : Ideal R} {T D : Ideal R[X]} {F : R[X]} {g : ℕ}

def Full (F : R[X]) (g : ℕ) (D : Ideal R[X]) : Prop :=
  ∀ i ≤ g, hasseDeriv i F ∈ D

lemma Full.mem (h : Full F g D) : F ∈ D := by
  simpa using h 0 (Nat.zero_le _)

def contact (T D : Ideal R[X]) : ℕ := sInf {n | ∃ f ∈ T, hasseDeriv n f ∉ D}

def cutOrder (F : R[X]) (g : ℕ) (T D : Ideal R[X]) : ℕ :=
  min (g+1 - depth F T) (contact T D)

def nextCut (F : R[X]) (T : Ideal R[X]) : R[X] := hasseDeriv (depth F T) F

lemma contact_ge (h : Live F D) (ht : F ∈ T) {e : ℕ}
    (he : ∀ f ∈ T, ∀ i < e, hasseDeriv i f ∈ D) : e ≤ contact T D := by
  have hn : {n | ∃ f ∈ T, hasseDeriv n f ∉ D}.Nonempty := ⟨_,F,ht,h.first⟩
  obtain ⟨f,hf,hi⟩ := Nat.sInf_mem hn
  exact le_of_not_gt fun hl => hi (he _ hf _ hl)

lemma contact_lt (T D : Ideal R[X]) (f : R[X]) (hf : f ∈ T) (i : ℕ)
    (hi : i < contact T D) : hasseDeriv i f ∈ D := by
  by_contra hn
  exact hi.not_ge (Nat.sInf_le (s := {n | ∃ f ∈ T, hasseDeriv n f ∉ D}) ⟨f,hf,hn⟩)

lemma second_length (hd : D.IsPrime) (h : Live F D) (hdeg : Safe F)
    (hf : Full F g D) :
    (cutOrder F g T D : ℕ∞) ≤ localLength (T ⊔ Ideal.span {nextCut F T}) D hd := by
  refine length_cut hd h hdeg hf.mem ?_ ?_
  · exact fun v hv i hi => contact_lt T D v hv i (lt_of_lt_of_le hi (min_le_right _ _))
  intro i hi
  have hh : i < g+1 - depth F T := lt_of_lt_of_le hi (min_le_left _ _)
  rw [nextCut,iter]
  exact D.mul_mem_left _ (hf _ (by omega))

lemma cut_lower (h : Live F D) (htd : T ≤ D) (ht : F ∈ T)
    (hl : depth F T ≤ g) {m e : ℕ}
    (hm : ∀ i < m, hasseDeriv i F ∈ T)
    (he : ∀ f ∈ T, ∀ i < e, hasseDeriv i f ∈ D) :
    min g (m * e) ≤ depth F T * cutOrder F g T D := by
  have hm' := (h.mono htd).ge hm
  have he' := contact_ge h ht he
  have hp := (h.mono htd).pos ht
  unfold cutOrder
  by_cases hx : g+1-depth F T ≤ contact T D
  · rw [min_eq_left hx]
    apply (min_le_left _ _).trans
    have heq : depth F T * (g+1-depth F T) = g + (depth F T - 1) * (g-depth F T) := by
      have ha : g = (g-depth F T) + depth F T := by omega
      have hb : g+1-depth F T = (g-depth F T) + 1 := by omega
      rw [hb,mul_add,mul_one,Nat.sub_mul,one_mul]
      have hh := Nat.mul_le_mul_right (g-depth F T) (show 1 ≤ depth F T from hp)
      rw [one_mul] at hh
      omega
    rw [heq]; exact Nat.le_add_right _ _
  · rw [min_eq_right (le_of_not_ge hx)]
    exact (min_le_right _ _).trans (Nat.mul_le_mul hm' he')

/-- The local weight available from all generic surfaces through a
full curve suffices to pay for g copies of that curve. -/
lemma full_charge (hs : S.IsPrime) (hd : D.IsPrime) (hsd : S.map C ≤ D)
    (h : Live F D) (hf : Full F g D) {t : Finset (Ideal R[X])}
    (ht : ∀ T : Ideal R[X], (S.map C ⊔ Ideal.span {F}).IsMinimalPrime T →
      T.comap C = S → T ≤ D → T ∈ t ∧ depth F T ≤ g) :
    g ≤ ∑ T ∈ t, depth F T * cutOrder F g T D := by
  have hj : min g (depth F D) = g := min_eq_left (h.ge (fun i hi => hf _ hi.le))
  refine hj.ge.trans (specialize hs hd hsd h.first (depth_lt F D) ?_)
  intro T hm hc htd m e _ _ ha hb
  obtain ⟨hT,hg⟩ := ht T hm hc htd
  have hft : F ∈ T := hm.le (Ideal.mem_sup_right (Ideal.subset_span rfl))
  exact ⟨hT,cut_lower h htd hft hg ha hb⟩

lemma exists_horizontal (hs : S.IsPrime) (hd : D.IsPrime) (hsd : S.map C ≤ D)
    (h : Live F D) (hf : F ∈ D) :
    ∃ T : Ideal R[X], (S.map C ⊔ Ideal.span {F}).IsMinimalPrime T ∧
      T.comap C = S ∧ T ≤ D := by
  classical
  by_contra hn
  have hbad := specialize (t := ∅) (c := fun _ => 0) (g := 1)
    hs hd hsd h.first (depth_lt F D) (fun T hm hc hl => (hn ⟨T,hm,hc,hl⟩).elim)
  rw [min_eq_left (show 1 ≤ depth F D from h.pos hf),sum_empty] at hbad
  contradiction


end

end Koala7044.Seed
