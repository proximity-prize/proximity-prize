import ProximityPrize.SubmissionLower.CropRank
import ProximityPrize.SubmissionLower.CropLocal
set_option linter.all false

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 16
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace Atlas71.Crop
noncomputable section
open K1_14 (L)
open Koala7000.TriNodeRank

/-- Accumulate a linear cost over the removed corner of the support. -/
def fee (P : ℕ) (c r : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => fee P c r n + ((P : ℤ) - n) * (2 * (n + (1 : ℤ))) * (c + r * (n + (1 : ℤ)))

theorem fee_total (P : ℕ) (c r : ℤ) :
    6 * fee P c r P = (P : ℤ)*(P+1)*(P+2)*(2*c+(P+1)*r) := by
  have gen (n : ℕ) : 6 * fee P c r n =
      6*((P : ℤ)+1)*c*n*(n+1) + 2*((P+1)*r-c)*n*(n+1)*(2*n+1) - 3*r*n^2*(n+1)^2 := by
    induction n with
    | zero => simp [fee]
    | succ n ih =>
      rw [fee, mul_add, ih]
      push_cast
      ring
  rw [gen]
  ring

def keep (D w P n : ℕ) (e : Fin 3 →₀ ℕ) : Prop :=
  ∀ j : ℕ, 0 < j → j ≤ n → e 1 + e 2 = w-P+j → e 0 + e 1 + e 2 ≤ D - 2*j

/-- The image is covered by triangular images with decreasing degree limits. -/
def cover (S D w P : ℕ) : ℕ → Submodule L (LocalJet L)
  | 0 => box S D w (w-P) (w/2)
  | n+1 => box S (D-2*(n+1)) w (w-P+n+1) (w/2) ⊔ cover S D w P n

theorem cover_finite (S D w P n : ℕ) : Module.Finite L (cover S D w P n) := by
  induction n with
  | zero => exact box_finite _ _ _ _ _
  | succ n ih =>
    rw [cover]
    have := box_finite S (D-2*(n+1)) w (w-P+n+1) (w/2)
    infer_instance

theorem cover_support (S D w P n : ℕ) (e : Fin 3 →₀ ℕ)
    (he : TriSupport D w (w-P+n) (w/2) e) (hk : keep D w P n e) :
    ∃ d t', TriSupport d w t' (w/2) e ∧ box S d w t' (w/2) ≤ cover S D w P n := by
  induction n with
  | zero => exact ⟨D,w-P,he,le_rfl⟩
  | succ n ih =>
    rw [cover]
    by_cases h : e 1 + e 2 = w-P+n+1
    · have hdeg := hk (n+1) (by omega) le_rfl (by omega)
      refine ⟨D-2*(n+1),w-P+n+1,?_,le_sup_left⟩
      unfold TriSupport at he ⊢
      omega
    · obtain ⟨d,t,hd,hin⟩ := ih (by unfold TriSupport at he ⊢; omega)
        (fun j hj hjn => hk j hj (by omega))
      exact ⟨d,t,hd,hin.trans le_sup_right⟩

private theorem box_le {S d d' w t t' u : ℕ} (hd : d ≤ d') (ht : t ≤ t') :
    box S d w t u ≤ box S d' w t' u := by
  rintro _ ⟨⟨Q,hQ⟩,rfl⟩
  have hQ' : Q ∈ LocalTri L S d' w t' u := by
    intro e a hnot
    apply hQ e a
    rintro ⟨⟨hg,ha,hu,hw⟩,hS⟩
    exact hnot ⟨⟨hg.trans hd, ha.trans ht, hu, hw⟩,hS⟩
  exact ⟨⟨Q,hQ'⟩,rfl⟩

private theorem head_le (S D w P n : ℕ) :
    box S (D - 2*n) w (w-P+n) (w/2) ≤ cover S D w P n := by
  cases n with
  | zero => simp only [cover, Nat.mul_zero, Nat.sub_zero, Nat.add_zero, le_refl]
  | succ n =>
    rw [cover]
    exact le_sup_left

private theorem box_rank (S D w t u : ℕ) :
    Module.finrank L (box S D w t u) = triRank S D w t u :=
  triOrdContact_finrank_eq L S D w t u

private theorem cover_step (S D w P n : ℕ) :
    Module.finrank L (cover S D w P (n+1)) +
      triRank S (D-2*(n+1)) w (w-P+n) (w/2) ≤
    triRank S (D-2*(n+1)) w (w-P+n+1) (w/2) + Module.finrank L (cover S D w P n) := by
  let U := box S (D-2*(n+1)) w (w-P+n+1) (w/2)
  let V := cover S D w P n
  have hu : Module.Finite L U := box_finite _ _ _ _ _
  have hv : Module.Finite L V := cover_finite _ _ _ _ _
  have hint : box S (D-2*(n+1)) w (w-P+n) (w/2) ≤ U ⊓ V :=
    le_inf (box_le le_rfl (by omega))
      ((box_le (show D-2*(n+1) ≤ D-2*n by omega) le_rfl).trans (head_le S D w P n))
  have h := Submodule.finrank_mono hint
  rw [box_rank] at h
  have he := Submodule.finrank_sup_add_finrank_inf_eq U V
  rw [← box_rank S (D-2*(n+1)) w (w-P+n+1) (w/2)]
  change Module.finrank L (U ⊔ V : Submodule L (LocalJet L)) + _ ≤ Module.finrank L U + Module.finrank L V
  rw [← he]
  exact Nat.add_le_add_left h _

def locBase (S D w P : ℕ) : ℤ := 2 * ((S : ℤ) + w - P - D) - 1

theorem cover_bound (S D w P n : ℕ) (hw : 2*P ≤ w) (hd : w + 2*P ≤ D)
    (hs : 2*S + 8*P ≤ w + 2*D) (hn : n ≤ P) :
    6 * (Module.finrank L (cover S D w P n) : ℤ) + fee P (locBase S D w P) 4 n ≤
      6 * (triRank S D w (w-P+n) (w/2) : ℤ) := by
  induction n with
  | zero => simp [cover, box_rank, fee]
  | succ n ih =>
    have hprev := ih (by omega)
    let d := D - 2*(n+1)
    let t := w-P+n+1
    have hdrop := rank_drop S d (2*(n+1)) w t (by unfold t; omega)
      (by unfold d; omega) (by unfold t; omega) (by unfold d t; omega)
    rw [show d + 2*(n+1) = D by unfold d; omega, show t - 1 = w-P+n by unfold t; omega] at hdrop
    have hstep : (Module.finrank L (cover S D w P (n+1)) : ℤ) +
        triRank S d w (w-P+n) (w/2) ≤
        triRank S d w t (w/2) + (Module.finrank L (cover S D w P n) : ℤ) := by
      exact_mod_cast cover_step S D w P n
    have ht : (t : ℤ) = w - (P : ℤ) + n + 1 := by unfold t; omega
    have hdeg : (d : ℤ) = D - 2 * (n + (1 : ℤ)) := by unfold d; omega
    rw [ht, hdeg] at hdrop
    rw [fee]
    change _ ≤ 6 * (triRank S D w t (w/2) : ℤ)
    unfold locBase at hprev ⊢
    push_cast at hdrop
    linarith only [hdrop,hstep,hprev]

end
end Atlas71.Crop
