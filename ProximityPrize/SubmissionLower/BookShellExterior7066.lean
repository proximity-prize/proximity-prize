import ProximityPrize.SubmissionLower.BookShellWeight7065
import ProximityPrize.SubmissionLower.BookShellSlice7066
import ProximityPrize.SubmissionLower.BookShellTail7066

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer.Persistent.Shell
noncomputable section
open Finset Module
open scoped Classical BigOperators Pointwise
open K1 (K)
open K1_14 (L)
open Koala6971.Order2 (Source2)
open Koala7000.IsolatedJet22J (Poly4 BaseField p7000)
open Koala7000.StaticDiff (b7000 zCoeff hasCap4_zCoeff IsZFree isZFree_zCoeff exists_zCoeff_ne_zero)
open Koala7000.StaticSurface (embedL4 zvCoeff4 TrueWeightLT)
open Koala7000.FloorBeforeFrob (coeff_zCoeff coeff_zCoeff_self zCoeff_coeff_sourceToPoly5
  embedL4_monomial)
open Koala7014.Bezout4Cap
open Koala7054.Columns
open Rect Rect.Ladder Rect.Ladder.LocalCount Motion Roof

variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178798 M Γ} {D w A W d a r j k N : ℕ} {q : Poly4}
  {U : Submodule L Source2} {T G₀ B₀ : ℚ} {P : Source2}
  {ι : Type} [Fintype ι]

lemma entry_cut (hk : 131071 ≤ k) (hP : P ∈ Amb D w A k W) (m : Fin 4 →₀ ℕ) :
    ∃ p : Polynomial L, p.natDegree ≤ W - 131069 * (m 0 + m 1 + m 2) ∧
      (chooseQ P).coeff m = algebraMap (Polynomial L) BaseField p := by
  let Q := zvCoeff4 P (m 3) 0
  let t := m - Finsupp.single (3 : Fin 4) (m 3)
  let u := fun b : Fin 4 →₀ ℕ =>
    Finsupp.single (0 : Fin 4) (b 0) + Finsupp.single 1 (b 1) + Finsupp.single 2 (b 2)
  let a := fun b : Fin 4 →₀ ℕ =>
    if u b = t then Polynomial.monomial (b 3) (Q.coeff b) else 0
  refine ⟨∑ b ∈ Q.support, a b,?_,?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro b hb
    have ht := entry_weight (by omega : 2 ≤ k) hP (m 3) 0 b hb
    dsimp only [a]
    split
    · rename_i he
      have h0 : b 0 = m 0 := by simpa [u,t] using DFunLike.congr_fun he (0 : Fin 4)
      have h1 : b 1 = m 1 := by simpa [u,t] using DFunLike.congr_fun he (1 : Fin 4)
      have h2 : b 2 = m 2 := by simpa [u,t] using DFunLike.congr_fun he (2 : Fin 4)
      have h₀ := Nat.mul_le_mul_right (b 0) (show 131069 ≤ k by omega)
      have h₁ := Nat.mul_le_mul_right (b 1) (show 131069 ≤ k-1 by omega)
      have h₂ := Nat.mul_le_mul_right (b 2) (show 131069 ≤ k-2 by omega)
      exact (Polynomial.natDegree_monomial_le _).trans (by omega)
    · simp
  rw [← coeff_zCoeff_self,chooseQ,zCoeff_coeff_sourceToPoly5]
  change (embedL4 Q).coeff t = _
  conv_lhs => rw [Q.as_sum,map_sum,MvPolynomial.coeff_sum]
  rw [map_sum]
  apply sum_congr rfl
  intro b _
  rw [embedL4_monomial,MvPolynomial.coeff_monomial]
  dsimp [a,u]
  split <;> simp


def tailCap (w u l : ℕ) := if l = 0 then 0 else tail12 w l - tail12 u l

def shortfall (D w A l : ℕ) (m : Fin 4 →₀ ℕ) : ℕ := by
  classical
  exact if m ∈ support4 (Slim.box D w) A then l - (m 0 + m 1 + m 2) else 0

lemma shortfall_total {l v z : ℕ} (hw : w = 2*v) (hz : 2*z ≤ a)
    (ha : a ≤ w) (hl : l ≤ d) (hL : l = 0 ∨ w ≤ l)
    (s : Finset {m : Fin 4 →₀ ℕ // m ∉ support4 (Slim.box d a) A}) :
    12 * (∑ j ∈ s, shortfall D w A l j.val) ≤ (A+1) * tailCap v z l := by
  classical
  rcases hL with hL|hL
  · subst l
    simp [shortfall,tailCap]
  by_cases hl0 : l = 0
  · subst l
    simp [shortfall,tailCap]
  let b := s.filter fun j => 0 < shortfall D w A l j.val
  have hm : ∀ j ∈ b, j.val 3 ≤ A ∧ 2*z < j.val 1 + 2*j.val 2 ∧
      j.val 1 + 2*j.val 2 ≤ 2*v ∧ shortfall D w A l j.val = l - (j.val 0+j.val 1+j.val 2) := by
    intro j hj
    have hp := (mem_filter.mp hj).2
    have hn := j.property
    unfold shortfall at hp ⊢
    split at hp
    · rename_i h
      rw [if_pos h]
      simp only [support4,Slim.box,Support4Cap,Set.mem_setOf_eq] at h hn
      omega
    · omega
  have he : (∑ j ∈ s, shortfall D w A l j.val) =
      ∑ m ∈ b.image Subtype.val, (l - (m 0+m 1+m 2)) := by
    rw [sum_image Subtype.val_injective.injOn]
    have ht : (∑ j ∈ b, shortfall D w A l j.val) =
        ∑ j ∈ s, shortfall D w A l j.val := by
      apply sum_subset (filter_subset _ _)
      intro j hj hj'
      exact Nat.eq_zero_of_not_pos (fun hp => hj' (mem_filter.mpr ⟨hj,hp⟩))
    rw [←ht]
    exact sum_congr rfl fun j hj => (hm j hj).2.2.2
  rw [he,tailCap,if_neg hl0]
  apply exterior_tail (by omega) (by omega)
  intro m hm'
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hm'
  exact ⟨(hm j hj).1,(hm j hj).2.1,(hm j hj).2.2.1⟩

lemma sliced_slots {l v z H : ℕ} (hw : w = 2*v) (hz : 2*z ≤ a)
    (ha : a ≤ w) (hl : l ≤ d) (hL : l = 0 ∨ w ≤ l)
    (s : Finset {m : Fin 4 →₀ ℕ // m ∉ support4 (Slim.box d a) A}) :
    12 * (∑ j ∈ s, (H - 131069*l + 131069*shortfall D w A l j.val + N)) ≤
      12 * s.card * (H - 131069*l + N) + 131069 * ((A+1) * tailCap v z l) := by
  have h := shortfall_total (D:=D) hw hz ha hl hL s
  rw [sum_add_distrib,sum_add_distrib,←Finset.mul_sum,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left 131069 h) (12*s.card*(H-131069*l+N)))
  exact le_of_eq (by ring)

/-- Project a row family on the outer shell. Tests of degree at least l
    consume at most H−131069·l polynomial slots beyond their input. The
    remaining tests lie in the explicit strip counted by exterior_tail. -/
theorem sliced_projection {f : ι → Source2} {l v z H : ℕ}
    (hf : ∀ i, f i ∈ Amb D w A (b7000+M.overhead.toNat) W)
    (hf' : ∀ i, chooseQ (f i) ∈ rows M F D w A r)
    (ht : LinearIndependent BaseField (fun i => chooseQ (f i)))
    (hd : d ≤ D) (ha : a ≤ w) (hN : W + N ≤ p7000) (hn : 0 < N)
    (hH : W ≤ H) (hw : w = 2*v) (hz : 2*z ≤ a) (hl : l ≤ d)
    (hL : l = 0 ∨ w ≤ l) (hK : 131069*l ≤ H)
    (hnow : ¬witness M F d a A r) :
    12 * Fintype.card ι * N + 12 * finrank BaseField (rows M F d a A r) * (H - 131069*l + N) ≤
      12 * finrank BaseField (rows M F D w A r) * (H - 131069*l + N) +
        131069 * ((A+1) * tailCap v z l) := by
  haveI : Module.Finite BaseField (rows M F D w A r) := finite_rows
  rw [← rows_interior hd ha]
  let J := {m : Fin 4 →₀ ℕ // m ∉ support4 (Slim.box d a) A}
  let test : J → Poly4 →ₗ[BaseField] BaseField := fun j => MvPolynomial.lcoeff BaseField j.val
  let wt := fun j : J => H - 131069*l + 131069*shortfall D w A l j.val
  suffices hr : ∃ s : Finset J, s.card + finrank BaseField
      ↥(rows M F D w A r ⊓ plane (Slim.box d a) A) ≤ finrank BaseField (rows M F D w A r) ∧
      Fintype.card ι * N ≤ ∑ j ∈ s, (wt j + N) by
    obtain ⟨s,hs,hh⟩ := hr
    have hb := (Nat.mul_le_mul_left 12 hh).trans (sliced_slots (H:=H) (D:=D) hw hz ha hl hL s)
    have hi := Nat.mul_le_mul_right (H-131069*l+N) (Nat.mul_le_mul_left 12 hs)
    rw [Nat.mul_add 12 s.card _, Nat.add_mul] at hi
    rw [←mul_assoc] at hb
    omega
  refine sliced_rank (K:=L) _ _ test ?_ ?_ (fun i => chooseQ (f i)) hf' wt hn ?_ ?_
  · intro x hx j
    change x.coeff j.val = 0
    by_contra he
    exact j.property (hx (MvPolynomial.mem_support_iff.mpr he))
  · intro x hx m hm
    by_contra he
    exact MvPolynomial.mem_support_iff.mp hm (hx ⟨m,he⟩)
  · intro i j
    by_cases h : j.val ∈ support4 (Slim.box D w) A
    · obtain ⟨p,hp,he⟩ := entry_cut (by have : b7000 = 131071 := rfl; omega) (hf i) j.val
      refine ⟨p,?_,he⟩
      unfold wt shortfall
      rw [if_pos h]
      omega
    · have hx := rows_cap (hf' i)
      refine ⟨0,by simp,?_⟩
      rw [map_zero]
      change (chooseQ (f i)).coeff j.val = 0
      by_contra hh
      exact h (hx (MvPolynomial.mem_support_iff.mpr hh))
  intro b hb hc
  let x := ∑ i, (algebraMap (Polynomial L) BaseField (b i)) • chooseQ (f i)
  have hq : x ∈ rows M F D w A r :=
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf' i)
  have hzero : x = 0 := by
    by_contra hne
    have hh : Hold M F D w A r x := Or.resolve_left hq hne
    obtain ⟨i,hi⟩ := exists_zCoeff_ne_zero hne
    exact hnow ⟨x,⟨hc,hh.deep⟩,i,hi,mixed_weight b hf hb hN rfl hi⟩
  intro i
  have he := Fintype.linearIndependent_iff.mp ht
    (fun i => algebraMap (Polynomial L) BaseField (b i)) hzero i
  exact (map_eq_zero_iff _ (IsFractionRing.injective (Polynomial L) BaseField)).mp he

end
end Koala7054.Layer.Persistent.Shell
