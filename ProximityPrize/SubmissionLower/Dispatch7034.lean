import ProximityPrize.SubmissionLower.RowTest7034

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace Koala7034

noncomputable section
open Finset
open Koala7000.TriNodeRank (triLayerIndex triLayerRank triLayerCount triCount triDegreeSum triIndexSum triRank)
open K1 (I)
open scoped BigOperators


def CompleteAt (d r : ℕ) : Prop := RangeWin d r 0 128 (startAt ⟨d,r,0,0⟩) 4600000

def DegreeBand (r m n : ℕ) : Prop := ∀ d : ℕ, m ≤ d → d ≤ n → CompleteAt d r

lemma one_degree {r d : ℕ} (h : CompleteAt d r) : DegreeBand r d d := by
  intro e hd he
  rwa [show e=d from le_antisymm he hd]

lemma merge_degree {r m n k : ℕ} (ha : DegreeBand r m k) (hb : DegreeBand r (k+1) n) :
    DegreeBand r m n := by
  intro d h1 h2
  by_cases he : d ≤ k
  · exact ha d h1 he
  exact hb d (by omega) h2

lemma full_rows (h₁ : DegreeBand 1 1 31) (h₂ : DegreeBand 2 2 31)
    (h₃ : DegreeBand 3 3 31) (h₄ : DegreeBand 4 4 31) (h₅ : DegreeBand 5 5 31)
    (h₆ : DegreeBand 6 6 31) (h₇ : DegreeBand 7 7 31) : Table := by
  rintro ⟨d,r,a,b⟩ h l v hc
  have hd : d ≤ 31 := hc.small_box.1
  have hb : b ≤ 128 := hc.small_box.2.2.2
  have hr : r ≤ 7 := hc.small_box.2.1
  have hu : 1 ≤ r := hc.pos
  have hm : r ≤ d := hc.rd
  have H : CompleteAt d r := by
    interval_cases r
    · exact h₁ _ hm hd
    · exact h₂ _ hm hd
    · exact h₃ _ hm hd
    · exact h₄ _ hm hd
    · exact h₅ _ hm hd
    · exact h₆ _ hm hd
    · exact h₇ _ hm hd
  exact H hc (by omega) hb hc.lmin hc.lmax


end
end Koala7034
