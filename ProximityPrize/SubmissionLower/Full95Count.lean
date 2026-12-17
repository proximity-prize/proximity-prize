import ProximityPrize.SubmissionLower.Split95
namespace Jet91
noncomputable section
open Finset
open K1_13 (Shape)
open K1_13_6_2_4 (Exponent)
open K1_13_6_2_3_1 (slice slice_count evenSlice oddSlice pair sum_pair pairedSum paired_sum)
open Contact83Low48BentCount (sliceFour)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
namespace AllRows95

private def loB (A : Shape) (W : Wide) (h : ℕ) :=
  6*W.L.b - (h + 2*((h-6*W.u)*A.b))
private def loJ (A : Shape) (W : Wide) (h : ℕ) :=
  3*W.L.j - (2*h + (h-6*W.u)*A.j)

private theorem slice_bounds {A : Shape} {W : Wide} (hw : Broad95 A W) {h : ℕ} (hh : h ≤ 6*W.H) :
    2*loJ A W h ≤ loB A W h ∧
    2*h + (h-6*W.u)*A.j ≤ 3*W.L.j ∧
    h + 2*((h-6*W.u)*A.b) ≤ 6*W.L.b := by
  obtain ⟨B,J,hb,hj,hle,_⟩ := broadwindow hw h hh
  simp only [Nat.mul_assoc] at hb hj
  unfold loJ loB
  omega
private def Slices (A : Shape) (W : Wide) :=
  Σ h : Fin (6 * W.H + 1), Σ z : Fin ((2 * loJ A W h.val)/3 + 1),
    Σ y : Fin ((2 * loJ A W h.val - 3 * z.val) / 2 + 1),
      Σ x : Fin (2 * loJ A W h.val - 3 * z.val - 2 * y.val + 1),
        Fin (loB A W h.val - (z.val + y.val + x.val) + 1)
private def slicesEquiv (A : Shape) (W : Wide) (ha : Broad95 A W) : grid95 A W ≃ Slices A W where
  toFun e := by
    have he := (coords95 ha e.val).mp e.property
    have hb := he.1
    have hj := he.2.1
    have hh := he.2.2
    simp only [Nat.mul_assoc] at hb hj
    let h : Fin (6 * W.H + 1) := ⟨e.val 4, by omega⟩
    let z : Fin ((2 * loJ A W h.val)/3 + 1) := ⟨e.val 3, by dsimp [loJ,loB,h]; omega⟩
    let y : Fin ((2 * loJ A W h.val - 3 * z.val) / 2 + 1) :=
      ⟨e.val 2, by dsimp [loJ,loB,h, z]; omega⟩
    let x : Fin (2 * loJ A W h.val - 3 * z.val - 2 * y.val + 1) :=
      ⟨e.val 1, by dsimp [loJ,loB,h, z, y]; omega⟩
    exact ⟨h, z, y, x, ⟨e.val 0, by dsimp [loJ,loB,h, z, y, x]; omega⟩⟩
  invFun s := by
    rcases s with ⟨h, z, y, x, u⟩
    have hh := h.isLt
    have hz := z.isLt
    have hy := y.isLt
    have hx := x.isLt
    have hu := u.isLt
    obtain ⟨hBW,hJ,hB⟩ := slice_bounds ha (h := h.val) (by omega)
    simp only [loB,loJ] at hz hy hx hu hBW
    refine ⟨Finsupp.equivFunOnFinite.symm ![u.val, x.val, y.val, z.val, h.val], (coords95 ha _).mpr ?_⟩
    change u.val + x.val + y.val + z.val + h.val + 2*(h.val-6*W.u)*A.b ≤ 6*W.L.b ∧
      x.val + 2*y.val + 3*z.val + 4*h.val + 2*(h.val-6*W.u)*A.j ≤ 6*W.L.j ∧
      h.val ≤ 6*W.H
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
private theorem slice_odd_raw (b j i : ℕ) (hi : 3 * i + 2 ≤ j) (hb : 2 * j ≤ b) :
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

private theorem upto95 (b j : ℕ) (hb : 2*j ≤ b) :
    (∑ z ∈ range (2*j / 3 + 1), slice (2*j-3*z) (b-z)) =
    sliceFour ((b:ℚ)/2) j (j/3:ℕ) + oddSlice ((b:ℚ)/2) j (j/3:ℕ) := by
  by_cases h : j % 3 = 2
  · rw [show 2*j/3+1 = (2*(j/3)+1)+1 by omega, sum_range_succ, sum_slice _ _ _ (by omega) hb,
        slice_odd_raw _ _ _ (by omega) hb]
  · have hz : oddSlice ((b:ℚ)/2) j (j/3:ℕ) = 0 := by
      unfold oddSlice
      rcases (show j = 3*(j/3) ∨ j = 3*(j/3)+1 by omega) with he|he
      · have ht : (j:ℚ) = 3*(↑(j/3:ℕ):ℚ) := by exact_mod_cast he
        rw [ht]
        ring
      · have ht : (j:ℚ) = 3*(↑(j/3:ℕ):ℚ)+1 := by exact_mod_cast he
        rw [ht]
        ring
    rw [show 2*j/3+1 = 2*(j/3)+1 by omega,sum_slice _ _ _ (by omega) hb,hz,add_zero]

def c (d h : ℕ) : ℚ := ((2 * ((h * d) % 3) : ℕ) : ℚ) / 27

private theorem residue95 (b:ℚ) (j d h : ℕ) (hm : 3 ∣ j+h*d) :
    sliceFour b j (j/3:ℕ) + oddSlice b j (j/3:ℕ) =
    sliceFour b j ((j:ℚ)/3) + c d h * ((j:ℚ)-3*b-2) := by
  unfold c
  have ha := Nat.mod_lt (h*d) (by decide : 0<3)
  have he : (h*d)%3=0 ∨ (h*d)%3=1 ∨ (h*d)%3=2 := by omega
  rcases he with he|he|he
  · have ht : (j:ℚ) = 3*(↑(j/3:ℕ):ℚ)+0 := by
      exact_mod_cast (show j = 3*(j/3)+0 by omega)
    rw [he,ht]
    norm_num only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
    simp only [sliceFour,pairedSum,pair,evenSlice,oddSlice]
    ring
  · have ht : (j:ℚ) = 3*(↑(j/3:ℕ):ℚ)+2 := by
      exact_mod_cast (show j = 3*(j/3)+2 by omega)
    rw [he,ht]
    norm_num only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
    simp only [sliceFour,pairedSum,pair,evenSlice,oddSlice]
    ring
  · have ht : (j:ℚ) = 3*(↑(j/3:ℕ):ℚ)+1 := by
      exact_mod_cast (show j = 3*(j/3)+1 by omega)
    rw [he,ht]
    norm_num only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero]
    simp only [sliceFour,pairedSum,pair,evenSlice,oddSlice]
    ring


def raw (b j : ℚ) (d h : ℕ) :=
   sliceFour b j (j/3) + c d h * (j-3*b-2)

def row (A : Shape) (W : Wide) (h : ℕ) : ℚ :=
  let B : ℚ := 3 * (W.L.b:ℚ) - (h:ℚ)/2 - (h-6*W.u:ℕ)*A.b
  let J : ℚ := 3 * (W.L.j:ℚ) - 2*h - (h-6*W.u:ℕ)*A.j
  if h ≤ 6*W.u then raw B J 2 h else raw B J (2+A.j) (h-6*W.u)

theorem card_eq (A : Shape) (W : Wide) (ha : Broad95 A W) :
    ((grid95 A W).ncard : ℚ) = ∑ h ∈ range (6 * W.H + 1), row A W h := by
  classical
  let : Fintype (Slices A W) := by unfold Slices; infer_instance
  rw [← Nat.card_coe_set_eq, Nat.card_congr (slicesEquiv A W ha), Nat.card_eq_fintype_card]
  unfold Slices
  simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
  rw [Fin.sum_univ_eq_sum_range (fun h =>
    ∑ z : Fin ((2 * loJ A W h)/3 + 1),
    ∑ y : Fin ((2 * loJ A W h - 3 * z.val) / 2 + 1),
    ∑ x : Fin (2 * loJ A W h - 3 * z.val - 2 * y.val + 1),
      ((loB A W h - (z.val + y.val + x.val) + 1 : ℕ) : ℚ))]
  apply sum_congr rfl
  intro h hh
  obtain ⟨hb,hJ,hB⟩ := slice_bounds ha (h := h) (by exact Nat.le_of_lt_succ (mem_range.mp hh))
  rw [Fin.sum_univ_eq_sum_range (fun z =>
    ∑ y : Fin ((2 * loJ A W h - 3 * z) / 2 + 1),
    ∑ x : Fin (2 * loJ A W h - 3 * z - 2 * y.val + 1),
      ((loB A W h - (z + y.val + x.val) + 1 : ℕ) : ℚ))]
  calc
    _ = ∑ z ∈ range ((2 * loJ A W h)/3 + 1),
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
      rw [upto95 _ _ hb]
      have hB' : ((loB A W h:ℕ):ℚ)/2 =
          3 * (W.L.b:ℚ) - (h:ℚ)/2 - (h-6*W.u:ℕ)*A.b := by
        unfold loB
        push_cast [Nat.cast_sub hB]
        ring
      have hJ' : ((loJ A W h:ℕ):ℚ) =
          3 * (W.L.j:ℚ) - 2*h - (h-6*W.u:ℕ)*A.j := by
        unfold loJ
        push_cast [Nat.cast_sub hJ]
        ring
      simp only [row, ← hB', ← hJ',raw]
      split
      · rename_i h0
        apply residue95
        unfold loJ
        rw [Nat.sub_eq_zero_of_le h0,Nat.zero_mul] at hJ ⊢
        omega
      · rename_i h0
        apply residue95
        unfold loJ
        rw [Nat.mul_add]
        omega

theorem lattice_correction (d m : ℕ) (u v : ℚ) :
    (∑ i ∈ range (3*m), c d (i+1) * (u + v*((i:ℚ)+1))) =
      (m:ℚ) * (c d 1 * (u+v) + c d 2 * (u+2*v)) +
      (m:ℚ)*((m:ℚ)-1)/2 * (3*v*(c d 1 + c d 2)) := by
  have hc (n j : ℕ) : c d (3*n + j) = c d j := by
    have hr : ((3*n + j)*d) % 3 = (j*d) % 3 := by
      rw [add_mul, mul_assoc]
      omega
    unfold c
    rw [hr]
  have hzero : c d 3 = 0 := by
    have hr : (3*d) % 3 = 0 := by omega
    unfold c
    rw [hr]
    norm_num
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 3 * m.succ = 3*m + 1 + 1 + 1 by omega,
      sum_range_succ, sum_range_succ, sum_range_succ, ih]
    rw [hc m 1,
      show c d (3*m + 1 + 1) = c d 2 from hc m 2,
      show c d (3*m + 1 + 1 + 1) = c d 3 from hc m 3,
      hzero]
    push_cast
    ring

def curve95 (b j x y : ℚ) : Quartic := terms b j (j/3) x y (y/3)
def quad95 (r s t : ℚ) (d : ℕ) :=
    2*r*(c d 1+c d 2)*s + (2*r)^2/2*(3*t*(c d 1+c d 2))
def lin95 (r t : ℚ) (d : ℕ) :=
    2*r*(c d 1*(-2+t)+c d 2*(-2+2*t))-2*r/2*(3*t*(c d 1+c d 2))
def seg95 (n i : ℕ) (b j x y:ℚ) (d:ℕ) : ℚ :=
  raw (3*(n:ℚ)*b-((i:ℚ)+1)*x) (3*(n:ℚ)*j-((i:ℚ)+1)*y) d (i+1)

theorem segment (n r : ℕ) (b j x y : ℚ) (d:ℕ) :
    (∑i∈range (6*n*r),seg95 n i b j x y d) =
      ((curve95 b j x y).allRows (2*r)).eval (3*(n:ℚ)) +
      quad95 r (3*(j-3*b)) (3*x-y) d * (n:ℚ)^2 + lin95 r (3*x-y) d * n := by
  have he (i:ℕ) : seg95 n i b j x y d =
      (curve95 b j x y).atPair (3*n) ((i:ℚ)+1) +
        c d (i+1) * ((3*(j-3*b)*(n:ℚ)-2)+(3*x-y)*((i:ℚ)+1)) := by
    rw [seg95,raw,curve95,slicePair]
    congr 1
    · congr 1
      ring
    · ring
  simp_rw [he]
  rw [sum_add_distrib,Quartic.full,Quartic.eval_allRows,
    show (3:ℚ)*n*(2*r) = ↑(6*n*r:ℕ) by push_cast; ring]
  have hw : 6*n*r = 3*(2*n*r) := by ring
  rw [hw,lattice_correction]
  simp only [quad95,lin95]
  push_cast
  ring

def left95 (W : Wide) := curve95 W.L.b W.L.j (1/2) 2
def right95 (A : Shape) (W:Wide) :=
    curve95 ((W.L.b:ℚ)-W.u) ((W.L.j:ℚ)-4*W.u) (1/2+A.b) (2+A.j)

theorem head95 (A:Shape) (W:Wide) (n:ℕ) :
    row A (Scale n W) 0 = (left95 W).headRow.eval (3*(n:ℚ)) := by
  rw [row,Quartic.eval_headRow,left95,curve95,slicePair]
  simp only [Nat.zero_le, ite_true, Nat.zero_sub, Scale, Shape.scale,raw,c,
    Nat.cast_zero, zero_mul, zero_div, sub_zero]
  norm_num
  congr 1 <;> ring

theorem begin95 (A:Shape) (W:Wide) (n i:ℕ) (hi:i<6*n*W.u) :
    row A (Scale n W) (i+1) = seg95 n i W.L.b W.L.j (1/2) 2 2 := by
  have hh : i+1 ≤ 6*(Scale n W).u := by
    change i+1 ≤ 6*(n*W.u)
    rw [← Nat.mul_assoc]
    exact hi
  simp only [row, ite_eq_left hh, Nat.sub_eq_zero_of_le hh]
  simp only [Scale, Shape.scale,seg95]
  push_cast
  congr 1 <;> ring

theorem after95 (A:Shape) (W:Wide) (n i:ℕ) :
    row A (Scale n W) (6*n*W.u+1+i) =
      seg95 n i ((W.L.b:ℚ)-W.u) ((W.L.j:ℚ)-4*W.u) (1/2+A.b) (2+A.j) (2+A.j) := by
  have hh : ¬ 6*n*W.u+1+i ≤ 6*(Scale n W).u := by
    change ¬ 6*n*W.u+1+i ≤ 6*(n*W.u)
    rw [← Nat.mul_assoc]
    omega
  have hs : 6*n*W.u+1+i - 6*(Scale n W).u=i+1 := by
    change 6*n*W.u+1+i - 6*(n*W.u)=i+1
    rw [← Nat.mul_assoc]
    omega
  simp only [row, ite_eq_right hh, hs]
  simp only [Scale, Shape.scale, seg95]
  push_cast
  congr 1 <;> ring


open Polynomial
theorem degree_five_scale (p : Polynomial ℚ) (a b : ℚ) :
    ∃ q : Polynomial ℚ, (∀ n : ℕ, q.eval (n:ℚ) =
      p.eval (3*(n:ℚ)) + a*(n:ℚ)^2 + b*(n:ℚ)) ∧ q.coeff 5 = 243 * p.coeff 5 := by
  have aux : ∀ f : Polynomial ℚ, ∃ g : Polynomial ℚ,
      (∀ x : ℚ, g.eval x = f.eval (3*x)) ∧
      g.coeff 5 = 243 * f.coeff 5 := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨s, hs, hsc⟩ := hf
      obtain ⟨t, ht, htc⟩ := hg
      refine ⟨s + t, ?_, ?_⟩
      · intro x
        rw [eval_add, hs, ht, eval_add]
      · rw [coeff_add, hsc, htc, coeff_add, mul_add]
    | monomial n r =>
      refine ⟨monomial n (r * 3 ^ n), ?_, ?_⟩
      · intro x
        simp only [eval_monomial, mul_pow]
        ring
      · by_cases h : n = 5
        · subst n
          simp [coeff_monomial]
          ring
        · simp [coeff_monomial, Ne.symm h]
  obtain ⟨q, hq, hc⟩ := aux p
  refine ⟨q + monomial 2 a + monomial 1 b, ?_, ?_⟩
  · intro n
    simp only [eval_add, hq, eval_monomial, pow_one]
  · simp [coeff_monomial, hc]

end AllRows95
open AllRows95

def coeff95 (b j u v a d:ℚ):ℚ :=
  243*((terms b j (j/3) (1/2) 2 (2/3)).step5 (2*u) +
    (terms (b-u) (j-4*u) ((j-4*u)/3) (1/2+a) (2+d) ((2+d)/3)).step5 (2*v))

theorem count95 (A:Shape) (W:Wide) (h:Broad95 A W) :
    ∃ p:Polynomial ℚ, (∀ n:ℕ,p.eval (n:ℚ)=((grid95 A (Scale n W)).ncard:ℚ)) ∧
       p.coeff 5=coeff95 W.L.b W.L.j W.u W.v A.b A.j := by
  let L := left95 W
  let R := right95 A W
  let p := L.headRow + L.allRows (2*W.u) + R.allRows (2*W.v)
  let aq := quad95 W.u (3*((W.L.j:ℚ)-3*W.L.b)) (3*(1/2)-2) 2 +
    quad95 W.v (3*((W.L.j-4*(W.u:ℚ))-3*((W.L.b:ℚ)-W.u))) (3*(1/2+A.b)-(2+A.j)) (2+A.j)
  let bl := lin95 W.u (3*(1/2)-2) 2 + lin95 W.v (3*(1/2+A.b)-(2+A.j)) (2+A.j)
  obtain ⟨q,hq,hc⟩ := degree_five_scale p aq bl
  refine ⟨q, ?_, ?_⟩
  · intro n
    rw [hq,AllRows95.card_eq _ _ (broad_scale h n),scale_H]
    have hw : 6*(n*W.H)+1 = (6*n*W.u+1) + 6*n*W.v := by unfold Wide.H; ring
    rw [hw,sum_range_add,sum_range_succ']
    rw [sum_congr (s₂:=range (6*n*W.u)) rfl (fun i hi => begin95 A W n i (mem_range.mp hi)),
        sum_congr (s₂:=range (6*n*W.v)) rfl (fun i _ => after95 A W n i),AllRows95.segment,AllRows95.segment,head95]
    simp only [p,Polynomial.eval_add,aq,bl,L,R,left95,right95]
    ring
  · rw [hc]
    simp only [p,Polynomial.coeff_add,Quartic.coeff_headRow,Quartic.coeff_allRows,zero_add]
    rfl

end
end Jet91

