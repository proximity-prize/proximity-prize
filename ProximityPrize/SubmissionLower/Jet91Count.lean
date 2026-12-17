import ProximityPrize.SubmissionLower.Jet91Lattice
import ProximityPrize.SubmissionLower.PolyCycle91
namespace Jet91
noncomputable section
open Finset
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open K1_13_6_2_3_1 (slice slice_count evenSlice oddSlice sum_pair pairedSum paired_sum)
open Contact83Low48BentCount (sliceFour)
set_option autoImplicit false
set_option Elab.async false
private theorem between {x y a b r m : ℕ} (h : x ≤ y) (hm : x + m * a ≤ y + m * b)
    (hr : r ≤ m) : x + r * a ≤ y + r * b := by
  rcases le_total a b with h'|h'
  · exact Nat.add_le_add h (Nat.mul_le_mul_left r h')
  have hd := Nat.mul_le_mul_left (m-r) h'
  rw [Nat.sub_mul,Nat.sub_mul] at hd
  have ha := Nat.mul_le_mul_right a hr
  have hb := Nat.mul_le_mul_right b hr
  omega
private def loB (A : Shape) (W : Wide) (h : ℕ) :=
  2*W.L.b - (h + 2*((h-2*W.u)*A.b))
private def loJ (A : Shape) (W : Wide) (h : ℕ) :=
  W.L.j - (2*h + (h-2*W.u)*A.j)
private def loT (A : Shape) (W : Wide) (h : ℕ) :=
  W.L.t - (h + (h-2*W.u)*A.t)
private theorem slice_bounds {A : Shape} {W : Wide} (hw : Valid A W) {h : ℕ} (hh : h ≤ 2*W.H) :
    3*loT A W h ≤ loJ A W h ∧ 2*loJ A W h ≤ loB A W h ∧
    h + (h-2*W.u)*A.t ≤ W.L.t ∧ 2*h + (h-2*W.u)*A.j ≤ W.L.j ∧
    h + 2*((h-2*W.u)*A.b) ≤ 2*W.L.b := by
  obtain ⟨hb,hj,ht,hb',hj'⟩ := hw
  simp only [Wide.H, Nat.mul_assoc] at hh ht hb' hj'
  unfold loT loJ loB
  rcases le_or_gt h (2*W.u) with h0|h0
  · rw [Nat.sub_eq_zero_of_le h0]
    simp only [zero_mul]
    omega
  have hd : h - 2*W.u ≤ 2*W.v := by omega
  have hdt := Nat.mul_le_mul_right A.t hd
  have hda := between (x:=2*W.L.j) (y:=2*W.L.b+6*W.u)
    (a:=2*A.b) (b:=3+2*A.j) (by omega) (by
      simp only [Nat.mul_add,Nat.mul_assoc]
      ring_nf at hb' ⊢
      omega) hd
  have hdj := between (x:=3*W.L.t) (y:=W.L.j+2*W.u)
    (a:=A.j) (b:=1+3*A.t) (by omega) (by
      simp only [Nat.mul_add,Nat.mul_assoc]
      ring_nf at hj' ⊢
      omega) hd
  simp only [Nat.mul_add,Nat.mul_one] at hda hdj
  ring_nf at hdt hda hdj ht ⊢
  omega
private def Slices (A : Shape) (W : Wide) :=
  Σ h : Fin (2 * W.H + 1), Σ z : Fin (2 * loT A W h.val + 1),
    Σ y : Fin ((2 * loJ A W h.val - 3 * z.val) / 2 + 1),
      Σ x : Fin (2 * loJ A W h.val - 3 * z.val - 2 * y.val + 1),
        Fin (loB A W h.val - (z.val + y.val + x.val) + 1)
private def slicesEquiv (A : Shape) (W : Wide) (ha : Valid A W) : latticePoints A W ≃ Slices A W where
  toFun e := by
    have he := (coords A W e.val).mp e.property
    have hb := he.1
    have hj := he.2.1
    have ht := he.2.2.1
    have hh := he.2.2.2
    simp only [Nat.mul_assoc] at hb hj ht
    let h : Fin (2 * W.H + 1) := ⟨e.val 4, by omega⟩
    let z : Fin (2 * loT A W h.val + 1) := ⟨e.val 3, by dsimp [loT,loJ,loB,h]; omega⟩
    let y : Fin ((2 * loJ A W h.val - 3 * z.val) / 2 + 1) :=
      ⟨e.val 2, by dsimp [loT,loJ,loB,h, z]; omega⟩
    let x : Fin (2 * loJ A W h.val - 3 * z.val - 2 * y.val + 1) :=
      ⟨e.val 1, by dsimp [loT,loJ,loB,h, z, y]; omega⟩
    exact ⟨h, z, y, x, ⟨e.val 0, by dsimp [loT,loJ,loB,h, z, y, x]; omega⟩⟩
  invFun s := by
    rcases s with ⟨h, z, y, x, u⟩
    have hh := h.isLt
    have hz := z.isLt
    have hy := y.isLt
    have hx := x.isLt
    have hu := u.isLt
    obtain ⟨hTW,hBW,hT,hJ,hB⟩ := slice_bounds ha (h := h.val) (by omega)
    simp only [loB,loJ,loT] at hz hy hx hu hBW hTW
    refine ⟨Finsupp.equivFunOnFinite.symm ![u.val, x.val, y.val, z.val, h.val], (coords A W _).mpr ?_⟩
    change u.val + x.val + y.val + z.val + h.val + 2*(h.val-2*W.u)*A.b ≤ 2*W.L.b ∧
      x.val + 2*y.val + 3*z.val + 4*h.val + 2*(h.val-2*W.u)*A.j ≤ 2*W.L.j ∧
      z.val + 2*h.val + 2*(h.val-2*W.u)*A.t ≤ 2*W.L.t ∧ h.val ≤ 2*W.H
    simp only [Nat.mul_assoc]
    omega
  left_inv e := by
    apply Subtype.ext
    ext i
    fin_cases i <;> rfl
  right_inv s := by
    rcases s with ⟨⟨h, hh⟩, ⟨z, hz⟩, ⟨y, hy⟩, ⟨x, hx⟩, ⟨u, hu⟩⟩
    rfl
private theorem slice_even_raw (b j i : ℕ) (hi : 3 * i ≤ j) (hb : 2 * j ≤ b) :
    slice (2 * j - 3 * (2 * i)) (b - 2 * i) =
      evenSlice ((b : ℚ) / 2) j i := by
  have hW : 2 * j - 3 * (2 * i) = 2 * (j - 3 * i) := by omega
  have hC : 2 * i ≤ b := by omega
  rw [hW]
  simp only [slice, evenSlice, Nat.mul_div_cancel_left _ (by decide : 0 < 2),
    Nat.mul_mod_right, Nat.cast_zero, add_zero]
  push_cast [Nat.cast_sub hi, Nat.cast_sub hC]
  ring
private theorem slice_odd_raw (b j i : ℕ) (hi : 3 * i + 3 ≤ j) (hb : 2 * j ≤ b) :
    slice (2 * j - 3 * (2 * i + 1)) (b - (2 * i + 1)) =
      oddSlice ((b : ℚ) / 2) j i := by
  have hW : 3 * (2 * i + 1) ≤ 2 * j := by omega
  have hC : 2 * i + 1 ≤ b := by omega
  have hdiv : (2 * j - 3 * (2 * i + 1)) / 2 = j - (3 * i + 2) := by omega
  have hmod : (2 * j - 3 * (2 * i + 1)) % 2 = 1 := by omega
  simp only [slice, oddSlice, hdiv, hmod]
  push_cast [Nat.cast_sub hW, Nat.cast_sub hC, Nat.cast_sub (show 3 * i + 2 ≤ j by omega)]
  ring
private theorem sum_slice (b j t : ℕ) (hj : 3 * t ≤ j) (hb : 2 * j ≤ b) :
    (∑ z ∈ range (2 * t + 1), slice (2 * j - 3 * z) (b - z)) =
      sliceFour ((b : ℚ) / 2) j t := by
  rw [sliceFour, sum_range_succ, sum_pair, slice_even_raw _ _ _ hj hb, ← paired_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [slice_even_raw _ _ _ (by omega) hb, slice_odd_raw _ _ _ (by omega) hb]
  rfl
def evalRow (A:Shape) (W:Wide) (h:ℕ) : ℚ :=
  sliceFour ((W.L.b:ℚ) - (h:ℚ)/2 - (h-2*W.u:ℕ)*A.b)
    ((W.L.j:ℚ) - 2*h - (h-2*W.u:ℕ)*A.j) ((W.L.t:ℚ)-h-(h-2*W.u:ℕ)*A.t)
theorem card_eq (A : Shape) (W : Wide) (ha : Valid A W) :
    ((latticePoints A W).ncard : ℚ) = ∑ h ∈ range (2 * W.H + 1), evalRow A W h := by
  classical
  let : Fintype (Slices A W) := by unfold Slices; infer_instance
  rw [← Nat.card_coe_set_eq, Nat.card_congr (slicesEquiv A W ha), Nat.card_eq_fintype_card]
  unfold Slices
  simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
  rw [Fin.sum_univ_eq_sum_range (fun h =>
    ∑ z : Fin (2 * loT A W h + 1),
    ∑ y : Fin ((2 * loJ A W h - 3 * z.val) / 2 + 1),
    ∑ x : Fin (2 * loJ A W h - 3 * z.val - 2 * y.val + 1),
      ((loB A W h - (z.val + y.val + x.val) + 1 : ℕ) : ℚ))]
  apply sum_congr rfl
  intro h hh
  obtain ⟨hj,hb,hT,hJ,hB⟩ := slice_bounds ha (h := h) (by exact Nat.le_of_lt_succ (mem_range.mp hh))
  rw [Fin.sum_univ_eq_sum_range (fun z =>
    ∑ y : Fin ((2 * loJ A W h - 3 * z) / 2 + 1),
    ∑ x : Fin (2 * loJ A W h - 3 * z - 2 * y.val + 1),
      ((loB A W h - (z + y.val + x.val) + 1 : ℕ) : ℚ))]
  calc
    _ = ∑ z ∈ range (2 * loT A W h + 1),
        slice (2 * loJ A W h - 3 * z) (loB A W h - z) := by
      apply sum_congr rfl
      intro z hz
      have hz' := mem_range.mp hz
      have hw : 2 * loJ A W h - 3 * z ≤ loB A W h - z := by omega
      rw [← slice_count _ _ hw]
      rw [Fin.sum_univ_eq_sum_range (fun y =>
        ∑ x : Fin (2 * loJ A W h - 3 * z - 2 * y + 1),
          ((loB A W h - (z + y + x.val) + 1 : ℕ) : ℚ))]
      apply sum_congr rfl
      intro y _
      rw [Fin.sum_univ_eq_sum_range (fun x =>
        ((loB A W h - (z + y + x) + 1 : ℕ) : ℚ))]
      simp only [Nat.sub_sub, Nat.add_assoc]
    _ = _ := by
      rw [sum_slice _ _ _ hj hb]
      unfold evalRow loT loJ loB
      push_cast [Nat.cast_sub hT, Nat.cast_sub hJ, Nat.cast_sub hB]
      congr 1 <;> ring
end
end Jet91

