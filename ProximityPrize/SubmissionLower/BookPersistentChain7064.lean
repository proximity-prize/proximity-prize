import ProximityPrize.SubmissionLower.BookLayerLight7059

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1650000
set_option maxRecDepth 18000

namespace Koala7054.Layer.Persistent
noncomputable section

open Finset
open scoped BigOperators

/-- A threshold and the increase of normalized stake, scaled by one million. -/
abbrev Pulse := ℕ × ℕ
def norm (v : ℕ) : ℚ := (v : ℚ) / 1000000

/-- Partitions of the first j thresholds into contiguous intervals.  A block
    [i,j) buys its entire share at the first threshold in the block. -/
inductive Path (v : ℕ → ℕ) (e : ℕ → ℕ → ℕ) : ℕ → List Pulse → Prop
  | nil : Path v e 0 []
  | step {i j : ℕ} {p : List Pulse} (h : Path v e i p) (hlt : i < j) :
      Path v e j ((v i, e i j) :: p)

def value (w : ℕ → ℚ) : List Pulse → ℚ
  | [] => 0
  | x :: xs => value w xs + w x.1 * norm x.2

variable {G B t u a b m l c d f g x : ℚ}

/-- The supporting functional may have zero coefficients after the last
    nonempty layer. Extend the two positive-weight alternatives to this case. -/
lemma forward (hg : 0 < G) (hb : 0 ≤ B) (hh : stepFee G B a f m b g)
    (hm : 0 ≤ m) (hl : 0 ≤ l) (hy : b ≤ t) (hc : carried G B a f m t c)
    (hx : 0 ≤ x) (ht : u - t ≤ price G B x) (he : c + l*x ≤ d) :
    carried G B a f m u d ∨ carried G B b g l u d := by
  by_cases hm' : 0 < m
  · by_cases hl' : 0 < l
    · exact advance hg hb hh hm' hl' hy hc hx ht he
    have el : l = 0 := by linarith
    have gg : g ≤ c := paid hg hb hh hm hy hc
    obtain ⟨y,hy₀,hy₁,hy₂⟩ := hc
    obtain ⟨z,hz₀,hz₁,hz₂⟩ := hh
    have hp : 0 ≤ price G B z := by unfold price; positivity
    right
    refine ⟨y+x,add_nonneg hy₀ hx,?_,?_⟩
    · linarith only [hy₁,hz₂,hp,ht,price_add hg.le hb hy₀ hx]
    · rw [el,zero_mul,add_zero] at he ⊢
      exact gg.trans he
  have em : m = 0 := by linarith
  obtain ⟨y,hy₀,hy₁,hy₂⟩ := hc
  left
  refine ⟨y+x,add_nonneg hy₀ hx,?_,?_⟩
  · linarith only [hy₁,ht,price_add hg.le hb hy₀ hx]
  · rw [em,zero_mul,add_zero] at hy₂ ⊢
    exact hy₂.trans ((le_add_of_nonneg_right (mul_nonneg hl hx)).trans he)

variable {v : ℕ → ℕ} {e : ℕ → ℕ → ℕ} {z seriesX seriesY w : ℕ → ℚ} {n : ℕ}

/-- For any nonnegative system of weights a single partition costs at most
    the weighted increments of the actual nested family. The weights can
    depend on the family. No monotonicity of those weights is needed. -/
theorem select (hg : 0 < G) (hb : 0 ≤ B) (hz : z 0 = 0) (hY : seriesY 0 = 0)
    (hX : ∀ i < n, 0 ≤ seriesX i) (hw : ∀ i, 0 ≤ w i)
    (hf : ∀ j ≤ n, z j ≤ seriesY j)
    (hx : ∀ i < n, seriesY (i+1) - seriesY i ≤ price G B (seriesX i))
    (he : ∀ j ≤ n, ∀ i < j, z i + price G B (norm (e i j)) ≤ z j)
    (v : ℕ → ℕ) :
    ∃ p, Path v e n p ∧ value w p ≤ ∑ i ∈ range n, w (v i) * seriesX i := by
  let cost (j : ℕ) := ∑ i ∈ range j, w (v i) * seriesX i
  have edge (i j : ℕ) (p : List Pulse) (hij : i < j) (hj : j ≤ n) :
      stepFee G B (z i) (value w p) (w (v i)) (z j)
        (value w ((v i,e i j)::p)) :=
    ⟨norm (e i j),by unfold norm; positivity,le_rfl,he j hj i hij⟩
  have step (j : ℕ) (hj : j ≤ n) :
      ∃ i ≤ j, ∃ p, Path v e i p ∧
        carried G B (z i) (value w p) (w (v i)) (seriesY j) (cost j) := by
    induction j with
    | zero =>
      refine ⟨0,le_rfl,[],Path.nil,0,le_rfl,?_,?_⟩
      · simp [price,hz,hY]
      · simp [value,cost]
    | succ j ih =>
      obtain ⟨i,hi,p,hp,hc⟩ := ih (Nat.le_of_succ_le hj)
      have hk : cost j + w (v j) * seriesX j ≤ cost (j+1) := by
        simp only [cost,sum_range_succ,le_refl]
      rcases hi.eq_or_lt with rfl|hlt
      · rcases forward hg hb (stepFee.id ..) (hw _) (hw _)
            (hf _ (Nat.le_of_succ_le hj)) hc (hX _ hj) (hx _ hj) hk with h|h <;>
          exact ⟨_,Nat.le_succ _,p,hp,h⟩
      · rcases forward hg hb (edge i j p hlt (Nat.le_of_succ_le hj)) (hw _) (hw _)
            (hf _ (Nat.le_of_succ_le hj)) hc (hX _ hj) (hx _ hj) hk with h|h
        · exact ⟨i,hi.trans (Nat.le_succ j),p,hp,h⟩
        · exact ⟨j,Nat.le_succ _,_,Path.step hp hlt,h⟩
  obtain ⟨i,hi,p,hp,hc⟩ := step n le_rfl
  rcases hi.eq_or_lt with rfl|hlt
  · exact ⟨p,hp,paid hg hb (stepFee.id ..) (hw _) (hf _ le_rfl) hc⟩
  exact ⟨_,Path.step hp hlt,paid hg hb (edge i n p hlt le_rfl) (hw _) (hf _ le_rfl) hc⟩

end
end Koala7054.Layer.Persistent
