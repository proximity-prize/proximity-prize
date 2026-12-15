import ProximityPrize.SubmissionLower.R6960HelperPrefix
import ProximityPrize.SubmissionLower.R6960RescueSourceReceipt2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 600000
namespace Oct86
open Finset
open KoalaRect (AxisIndex axisExponent)

def delta (n : ℕ) := n * (n + 1) / 2

lemma twice (n : ℕ) : 2 * delta n = n * (n+1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self n).two_dvd

lemma delta_step (n : ℕ) : delta (n+1) = delta n + (n+1) := by
  have one := twice n
  have two := twice (n+1)
  nlinarith only [one,two]

lemma delta_diff (n k : ℕ) :
    (∑ i ∈ range k, (n-i)) + delta (n-k) = delta n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.sub_succ, Nat.pred_eq_sub_one]
    have d : delta (n-k) = (n-k) + delta (n-k-1) := by
      cases n-k with
      | zero => simp
      | succ y => simp [delta_step, add_comm]
    omega

def area3 (t x y : ℕ) :=
  delta (t+1) + delta (t-y-x-1) - (delta (t-x) + delta (t-y))

def area (t : ℕ) (U : Fin 2 → ℕ) := area3 t (U 0) (U 1)

lemma rows (t x y : ℕ) :
    (∑ i ∈ range (min t x + 1), (min (t-i) y + 1)) + delta (t-x) + delta (t-y)
      = delta (t+1) + delta (t-y-x-1) := by
  have rel : (∑ i ∈ range (min t x + 1), (min (t-i) y + 1)) +
        (∑ i ∈ range (min t x + 1), (t-y-i)) = ∑ i ∈ range (min t x + 1), (t+1-i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i hi
    rw [mem_range] at hi
    omega
  have a := delta_diff (t+1) (min t x+1)
  have b := delta_diff (t-y) (min t x+1)
  rw [show t+1-(min t x+1) = t-x by omega] at a
  rw [show t-y-(min t x+1) = t-y-x-1 by omega] at b
  omega

lemma area3_exact (t x y : ℕ) :
    area3 t x y + delta (t-x) + delta (t-y) = delta (t+1) + delta (t-y-x-1) := by
  unfold area3
  have := rows t x y
  omega

lemma area3_comm (t x y : ℕ) : area3 t x y = area3 t y x := by
  unfold area3
  rw [show t-y-x-1=t-x-y-1 by omega, add_comm (delta (t-x))]

lemma area3_lift (t x y d : ℕ) (hy : y ≤ t) :
    area3 (t+d) (x+d) y = area3 t x y + (y+1)*d := by
  have a := area3_exact t x y
  have b := area3_exact (t+d) (x+d) y
  rw [show t+d-(x+d)=t-x by omega, show t+d-y-(x+d)-1=t-y-x-1 by omega,
    show t+d-y=t-y+d by omega] at b
  have rel : delta (t+d+1) + delta (t-y) = delta (t+1) + delta (t-y+d) + (y+1)*d := by
    let l := t-y
    have hh : t = l+y := by dsimp [l]; omega
    change delta (t+d+1) + delta l = delta (t+1) + delta (l+d) + (y+1)*d
    rw [hh]
    have eq1 := twice (l+y+d+1)
    have eq2 := twice l
    have eq3 := twice (l+y+1)
    have eq4 := twice (l+d)
    nlinarith only [eq1,eq2,eq3,eq4]
  omega

abbrev Index (t : ℕ) (U : Fin 2 → ℕ) :=
  {a : AxisIndex U // (a 0).val + (a 1).val ≤ t}

noncomputable def expo {U : Fin 2 → ℕ} {t : ℕ} (a : Index t U) := axisExponent a.val

@[simp] theorem expo_apply {U : Fin 2 → ℕ} {t : ℕ} (a : Index t U) (z : Fin 2) :
    expo a z = (a.val z).val := by simp [expo]

theorem expo_injective (t : ℕ) (U : Fin 2 → ℕ) : Function.Injective (expo (t:=t) (U:=U)) := by
  intro a b eq
  exact Subtype.ext (KoalaRect.axisExponent_injective U eq)

theorem exists_idx {t : ℕ} {U : Fin 2 → ℕ} (e : Fin 2 →₀ ℕ) (he : ∀ z, e z ≤ U z)
    (ht : e 0 + e 1 ≤ t) : ∃ a : Index t U, expo a = e := by
  obtain ⟨a,rfl⟩ := KoalaRect.exists_axisIndex e he
  exact ⟨⟨a, by simpa only [KoalaRect.axisExponent_apply] using ht⟩, rfl⟩

private abbrev Rows (t : ℕ) (U : Fin 2 → ℕ) :=
  Σ i : Fin (min t (U 0) + 1), Fin (min (t-i.val) (U 1) + 1)

private def idxrows (t : ℕ) (U : Fin 2 → ℕ) : Index t U ≃ Rows t U where
  toFun a := ⟨⟨(a.val 0).val, by have := a.property; omega⟩,
    ⟨(a.val 1).val, by have := a.property; dsimp; omega⟩⟩
  invFun x := ⟨Fin.cases (motive:=fun z=>Fin (U z + 1)) ⟨x.1.val, by omega⟩
    (Fin.cases (motive:=fun z=>Fin (U z.succ + 1)) ⟨x.2.val, by change x.2.val < U 1 + 1; omega⟩ (fun w => Fin.elim0 w)),
    by change x.1.val + x.2.val ≤ t; omega⟩
  left_inv a := by
    apply Subtype.ext
    funext z
    fin_cases z <;> rfl
  right_inv a := by
    rcases a with ⟨i,j⟩
    rfl

theorem idx_card (t : ℕ) (U : Fin 2 → ℕ) : Fintype.card (Index t U) = area t U := by
  rw [Fintype.card_congr (idxrows t U)]
  simp only [Rows, Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => min (t-i) (U 1) + 1)]
  unfold area area3
  have := rows t (U 0) (U 1)
  omega

end Oct86
