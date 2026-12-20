import ProximityPrize.SubmissionLower.SliceSums7049
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false

namespace Koala7000.Plucker.Sliced
open Finset
open scoped BigOperators
noncomputable section

/-- Use the interval of column degrees from l through n − 1 with nonnegative
weights. The integer j is a dual price for the greedy fill. -/
def point (A D w u g b l j : ℕ) : ℕ :=
  let B := min (w+1) b
  let v := min (u+1) ((B+1)/2)
  let x := A+1+j
  let n := min (D+1) x
  match Nat.ble (3*g+b) (3*l+2) && Nat.ble j n && Nat.ble l n with
  | false => 0
  | true => (cap B v x n - (cap B v x l + cap B v j j + debit b g x l n)) / 24

theorem point_le (A D w u g b l j k : ℕ) (hk : w ≤ k) (hb : b+k=w+(D+w)) :
    point A D w u g b l j ≤ best A (D+w) D w w u g k := by
  let B := min (w+1) b
  let v := min (u+1) ((B+1)/2)
  let x := A+1+j
  let n := min (D+1) x
  have hn : n ≤ x := min_le_right _ _
  unfold point
  dsimp only
  split
  · exact Nat.zero_le _
  · rename_i h
    simp only [Bool.and_eq_true,Nat.ble_eq] at h
    obtain ⟨⟨hg,hj⟩,hl⟩ := h
    have ce := cap_eq w u (D+w) k b B v x n hb hk rfl rfl hn
    have cl := cap_eq w u (D+w) k b B v x l hb hk rfl rfl (hl.trans hn)
    have cj := cap_eq w u (D+w) k b B v j j hb hk rfl rfl le_rfl
    have dr := debit_eq w (D+w) g k b x l n hb hg hl hn
    have hcr := dual_ineq A (D+w) D w w u g k j l n rfl hj hl
    have hs := mass_add (fun q => cCount w w u (D+w) q k) x 0 l n (Nat.zero_le _) hl
    change (cap B v x n - (cap B v x l + cap B v j j + debit b g x l n)) / 24 ≤ _
    rw [ce, cl, cj, dr]
    unfold x at *
    omega

/-- One pair of ten-bit indices per grade, with the outermost grade first. -/
def scan (A D w u g : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | b+1, z =>
    let y := z % 1048576
    scan A D w u g b (z / 1048576) + point A D w u g (b+1) (y/1024) (y%1024)

theorem scan_le (A D w u g n z : ℕ) (hn : n ≤ D+w) :
    scan A D w u g n z ≤ total A (D+w) D w w u g := by
  let P := w+(D+w)
  let f := best A (D+w) D w w u g
  have h : scan A D w u g n z ≤ ∑ a ∈ range n, f (P-1-a) := by
    induction n generalizing z with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      rw [sum_range_succ, scan]
      apply Nat.add_le_add (ih _ (by omega))
      exact point_le _ _ _ _ _ _ _ _ _ (by unfold P; omega) (by unfold P; omega)
  apply h.trans
  change _ ≤ ∑ a ∈ range P, f a
  rw [← sum_range_reflect f P]
  exact sum_le_sum_of_subset (range_mono (by unfold P; omega))

theorem verified {A D w u g n z r : ℕ} (hn : n ≤ D+w)
    (he : scan A D w u g n z = r) :
    r ≤ total A (D+w) D w w u g := he ▸ scan_le A D w u g n z hn

end
end Koala7000.Plucker.Sliced
