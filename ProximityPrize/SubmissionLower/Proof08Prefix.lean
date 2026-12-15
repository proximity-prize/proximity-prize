import ProximityPrize.SubmissionLower.Proof08Pricing
import ProximityPrize.SubmissionLower.Port79_27

/-!
Closed sums for the 49 prefix tests and four no-retention tests.
Only the last four need the triangular projection debit.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

namespace Koala6979.Proof08
noncomputable section

open Finset
open Part27 (rectangle layerBound prefixBound)
open Part28 (mass supportSize)

private theorem rectangle_raw {x y z «X» «Y» :ℕ} (hx:x ≤ «X») (hy:y ≤ «Y») (hXY: «Y» ≤ «X») :
    864 * (rectangle x y z).card + («Y»+6)^3*(11*«Y») ≤ («Y»+6)^3*(24*«X»+30):=by
  have hsub:rectangle x y z ⊆ rectangle «X» «Y» («Y»/3):=by
    rintro ⟨d,c,b,a⟩ h
    rw [Part27.rectangle_mem] at h ⊢
    omega
  have hcard: (rectangle «X» «Y» («Y»/3)).card = solidCount («X»-«Y») «Y» :=by
    simp only [rectangle,card_sigma,card_range,min_self,solidCount,planeCount,lineCount]
    apply sum_congr rfl
    intro d hd
    apply sum_congr rfl
    intro c hc
    apply sum_congr rfl
    intro b hb
    rw [mem_range] at hd hc hb
    omega
  have h:= (Nat.mul_le_mul_left 864 ((card_le_card hsub).trans_eq hcard)).trans
    (solid_le («X»-«Y») «Y»)
  refine (Nat.add_le_add_right h _).trans ?_
  rw [← mul_add,show 24*(«X»-«Y»)+13*«Y»+30+11*«Y» = 24*«X»+30 by omega]

private theorem plain (b j i:ℕ) :
    layerBound b j i ≤ (rectangle (32160-i*b) (13920-i*j)
      (4320-i*Part27.lastDebit b j)).card:=by
  unfold layerBound
  split
  · exact Nat.zero_le _
  · unfold Part27.perLayer
    refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
    unfold Part27.sharpBox
    split
    · exact Nat.zero_le _
    · split
      · exact Nat.sub_le _ _
      · exact le_rfl

/-- Only the endpoints 0 and n need polynomial evaluation. -/
theorem short_rect {b j n:ℕ}
    (hc:n*b ≤ 32160 ∧ n*j ≤ 13920 ∧
      51840*(10*supportSize) + rectSum 32160 b j 0 n < 51840*mass)
    (hxy: ∀ i ≤ n,13920-i*j ≤ 32160-i*b) :
    prefixBound b j n < Part27.mass:=by
  obtain ⟨hb,hj,hs⟩:=hc
  have h:=rect_segment (b:=b) (j:=j) (d:=layerBound b j)
    (fun i _ _ hx hy h => (Nat.add_le_add_right
      (Nat.mul_le_mul_left 864 (plain b j i)) _).trans (rectangle_raw hx hy h))
    32160 b 0 n (Nat.zero_le _) hb hj (fun i _ hi => ⟨le_rfl,hxy i hi⟩)
  rw [show Part41.prefixMass (layerBound b j) 0 = 0 by simp [Part41.prefixMass]] at h
  change 10*supportSize + Part41.prefixMass (layerBound b j) n < mass
  omega

private def debitAt (b j i:ℕ):=
  (32160-i*b-(13920-i*j)+1)*(13920-i*j-3*(i+6)+1)*(i+8).choose 2

/-- Conditions under which the projection depth i+6 is the active one. -/
def Active (b j i:ℕ):Prop:=
  i*b ≤ 32160 ∧ i*j ≤ 13920 ∧ 13920-i*j ≤ 32160-i*b ∧
    i+6 ≤ 4320-i*Part27.lastDebit b j ∧ 3*(i+6) ≤ 13920-i*j

private theorem subtract_debit {x y z i:ℕ}
    (hy:y ≤ x) (hz:i+6 ≤ z) (hj:3*(i+6) ≤ y) :
    Part27.sharpBox x y z (i+7) + (x-y+1)*(y-3*(i+6)+1)*(i+8).choose 2 ≤
      (rectangle x y z).card:=by
  have hsub:Part27.triRegion x y (i+6) ⊆ rectangle x y z:=by
    rintro ⟨t,c,b,a⟩ h
    simp only [Part27.triRegion,mem_sigma,mem_range] at h
    rw [Part27.rectangle_mem]
    omega
  have h:=card_le_card hsub
  rw [Part27.tri_card] at h
  unfold Part27.sharpBox
  rw [if_neg (by omega: ¬ (x < i+7 ∨ y < 2*(i+7))),
    if_pos (show y ≤ x ∧ 0 < i+7 from ⟨hy,by omega⟩)]
  change (rectangle x y z).card -
    ((x-y+1)*(y-3*min (min z (y/3)) (i+7-1)+1)*
      (min (min z (y/3)) (i+7-1)+2).choose 2) + _ ≤ _
  rw [show min (min z (y/3)) (i+7-1) = i+6 by omega]
  exact (Nat.sub_add_cancel h).le

private def enlarged (b j k i:ℕ):=
  layerBound b j i + if i ≤ k then debitAt b j i else 0

private theorem enlarged_le {b j k:ℕ} (hk: ∀ i ≤ k,Active b j i) (i:ℕ) :
    enlarged b j k i ≤ (rectangle (32160-i*b) (13920-i*j)
      (4320-i*Part27.lastDebit b j)).card:=by
  unfold enlarged
  split
  · rename_i hi
    obtain ⟨_,_,hy,hz,hj⟩:=hk i hi
    refine le_trans (Nat.add_le_add_right ?_ _) (subtract_debit hy hz hj)
    unfold layerBound
    split
    · exact Nat.zero_le _
    · unfold Part27.perLayer
      exact (min_le_right _ _).trans (min_le_right _ _)
  · rw [add_zero]
    exact plain b j i

/-- Sixty times the sum of (a + d i + c i²)(i+7)(i+8) from 1 to n. -/
private def moments (a d c n:ℕ):ℕ:=
  let m₀:=60*n
  let m₁:=30*n*(n+1)
  let m₂:=10*n*(n+1)*(2*n+1)
  let m₃:=15*(n*(n+1))^2
  let m₄:=fourth (n+1)
  a*(m₂+15*m₁+56*m₀) + d*(m₃+15*m₂+56*m₁) + c*(m₄+15*m₃+56*m₂)

private theorem moments_step (a d c n:ℕ) :
    moments a d c (n+1) =
      moments a d c n + 60*((a+d*(n+1)+c*(n+1)^2)*(n+1+7)*(n+1+8)):=by
  dsimp only [moments]
  rw [fourth_step (n+1)]
  ring

private def plusSum (b j n:ℕ):=
  432 * moments (18241*13903) 0 ((b-j)*(j+3)) n
private def minusSum (b j n:ℕ):=
  432 * moments 0 (18241*(j+3)+13903*(b-j)) 0 n

private theorem two_choose (i:ℕ) :
    2*(i+8).choose 2 = (i+7)*(i+8):=by
  have h: (i+8).descFactorial 2 = Nat.factorial 2 * (i+8).choose 2:=by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
  rw [show Nat.factorial 2 = 2 by decide] at h
  rw [← h]
  simp only [Nat.descFactorial_succ,Nat.descFactorial_zero,Nat.sub_zero,mul_one,
    show i+8-1 = i+7 by omega]

private theorem cross (a b u v:ℕ) (hu:a+u = 18241) (hv:b+v = 13903) :
    a*b + (18241*v+13903*u) = 18241*13903+u*v:=by
  rw [← hu,← hv]
  ring

private theorem debit_eq {b j i:ℕ} (hb:j ≤ b) (ha:Active b j i) :
    51840*debitAt b j i +
        432*(60*((0+(18241*(j+3)+13903*(b-j))*i+0*i^2)*(i+7)*(i+8))) =
      432*(60*((18241*13903+0*i+(b-j)*(j+3)*i^2)*(i+7)*(i+8))):=by
  let a:=32160-i*b-(13920-i*j)+1
  let c:=13920-i*j-3*(i+6)+1
  obtain ⟨hx,hy,hxy,_,hj⟩:=ha
  have hu:a+(b-j)*i = 18241:=by
    unfold a
    rw [Nat.sub_mul,Nat.mul_comm b i,Nat.mul_comm j i]
    have:=Nat.mul_le_mul_left i hb
    omega
  have hv:c+(j+3)*i = 13903:=by
    unfold c
    rw [Nat.add_mul,Nat.mul_comm j i]
    omega
  have eq:=cross a c ((b-j)*i) ((j+3)*i) hu hv
  have h:51840*debitAt b j i = 432*(60*(a*c*(i+7)*(i+8))):=by
    change 51840*(a*c*(i+8).choose 2) = _
    rw [Nat.mul_assoc (a*c),← two_choose]
    ring
  rw [h]
  calc
    _ = 432*(60*((a*c+(18241*((j+3)*i)+13903*((b-j)*i)))*(i+7)*(i+8))):=by ring
    _ = _:=by rw [eq]; ring

private theorem debit_sum {b j k:ℕ} (hb:j ≤ b) (ha: ∀ i ≤ k,Active b j i) :
    51840*Part41.prefixMass (debitAt b j) k + minusSum b j k = plusSum b j k:=by
  induction k with
  | zero =>
    simp [Part41.prefixMass,minusSum,plusSum,moments,fourth]
  | succ k ih =>
    have h:=ih (fun i hi => ha i (by omega))
    have hs:=debit_eq hb (ha (k+1) le_rfl)
    rw [pref_step]
    unfold minusSum plusSum at h ⊢
    rw [moments_step,moments_step,mul_add 432,mul_add 432]
    omega

private theorem debit_paid {b j k n:ℕ} (hk:k ≤ n) :
    Part41.prefixMass (layerBound b j) n + Part41.prefixMass (debitAt b j) k ≤
      Part41.prefixMass (enlarged b j k) n:=by
  have h:Part41.prefixMass (debitAt b j) k =
      ∑ i ∈ range k,(if i+1 ≤ k then debitAt b j (i+1) else 0):=by
    unfold Part41.prefixMass
    apply sum_congr rfl
    intro i hi
    exact (if_pos (Nat.succ_le_of_lt (mem_range.mp hi))).symm
  rw [h]
  unfold Part41.prefixMass enlarged
  rw [sum_add_distrib]
  exact Nat.add_le_add_left (sum_le_sum_of_subset (range_mono hk)) _

/-- Uniform savings on the first four hundred layers from the projected
triangle. The artificial pair (33,10) bounds both factors from below. -/
private theorem projected_saving {b j : ℕ} (h : b ≤ 29 ∧ 6 ≤ j ∧ j ≤ 10) :
    1311000000000000 ≤ Part41.prefixMass (debitAt b j) 400 := by
  have ha : ∀ i ≤ 400, Active 33 10 i := by
    intro i hi
    norm_num [Active,Part27.lastDebit] <;> omega
  have hd := debit_sum (by decide : 10 ≤ 33) ha
  have he : 51840*1311000000000000 + minusSum 33 10 400 ≤ plusSum 33 10 400 := by decide
  have hl : 1311000000000000 ≤ Part41.prefixMass (debitAt 33 10) 400 := by omega
  refine hl.trans (sum_le_sum ?_)
  intro i hi
  let t := i+1
  have ht : t ≤ 400 := Nat.succ_le_of_lt (mem_range.mp hi)
  have hb := Nat.mul_le_mul_left t h.1
  have hj := Nat.mul_le_mul_left t h.2.1
  have hj' := Nat.mul_le_mul_left t h.2.2
  change debitAt 33 10 t ≤ debitAt b j t
  unfold debitAt
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))

theorem projected_rect {b j n:ℕ}
    (hc:b ≤ 29 ∧ 6 ≤ j ∧ j ≤ 10 ∧ 400 ≤ n ∧ n*b ≤ 32160 ∧ n*j ≤ 13920 ∧
      51840*(10*supportSize) + rectSum 32160 b j 0 n < 51840*(mass+1311000000000000))
    (hxy: ∀ i ≤ n,13920-i*j ≤ 32160-i*b)
    (ha : ∀ i ≤ 400, Active b j i) :
    prefixBound b j n < Part27.mass:=by
  obtain ⟨hb,hj,hj',hk,hx,hy,hs⟩:=hc
  have h:=rect_segment (b:=b) (j:=j) (d:=enlarged b j 400)
    (fun i _ _ hx hy h => (Nat.add_le_add_right
      (Nat.mul_le_mul_left 864 (enlarged_le ha i)) _).trans (rectangle_raw hx hy h))
    32160 b 0 n (Nat.zero_le _) hx hy (fun i _ hi => ⟨le_rfl,hxy i hi⟩)
  rw [show Part41.prefixMass (enlarged b j 400) 0 = 0 by simp [Part41.prefixMass]] at h
  have hd:=debit_paid (b:=b) (j:=j) hk
  have he:=projected_saving (b:=b) (j:=j) ⟨hb,hj,hj'⟩
  change 10*supportSize + Part41.prefixMass (layerBound b j) n < mass
  omega

private theorem projected_short {b j n:ℕ} (p k:ℕ)
    (hc:j ≤ b ∧ p ≤ n ∧ k ≤ n ∧ p*b ≤ 32160 ∧ n*j ≤ 13920 ∧
      51840*(10*supportSize) + rectSum 32160 b j 0 p + rectSum 13920 j j p n +
        minusSum b j k < 51840*mass + plusSum b j k)
    (h₁: ∀ i ≤ p,13920-i*j ≤ 32160-i*b)
    (h₂: ∀ i,p < i → i ≤ n → 32160-i*b ≤ 13920-i*j)
    (ha: ∀ i ≤ k,Active b j i) :
    prefixBound b j n < Part27.mass:=by
  obtain ⟨hj,hp,hk,hb,hy,hs⟩:=hc
  have hr (i «X» «Y» :ℕ) (hx:32160-i*b ≤ «X») (h' :13920-i*j ≤ «Y») (hxy: «Y» ≤ «X») :
      864*enlarged b j k i + («Y»+6)^3*(11*«Y») ≤ («Y»+6)^3*(24*«X»+30):=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 864 (enlarged_le ha i)) _).trans
      (rectangle_raw hx h' hxy)
  have hL:=rect_segment (b:=b) (j:=j) (d:=enlarged b j k) hr 32160 b 0 p
    (Nat.zero_le _) hb ((Nat.mul_le_mul_right j hp).trans hy)
    (fun i _ hi => ⟨le_rfl,h₁ i hi⟩)
  have hR:=rect_segment (b:=b) (j:=j) (d:=enlarged b j k) hr 13920 j p n hp hy hy
    (fun i hi hi' => ⟨h₂ i hi hi',le_rfl⟩)
  rw [show Part41.prefixMass (enlarged b j k) 0 = 0 by simp [Part41.prefixMass]] at hL
  have he:=debit_sum hj ha
  have hd:=debit_paid (b:=b) (j:=j) hk
  change 10*supportSize + Part41.prefixMass (layerBound b j) n < mass
  omega

theorem exhausted23:prefixBound 23 8 1339 < Part27.mass:=
  projected_short 1216 1216 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

theorem exhausted18:prefixBound 18 9 1264 < Part27.mass:=
  projected_short 1264 1158 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

theorem exhausted11:prefixBound 11 10 1158 < Part27.mass:=
  projected_short 1158 1069 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

theorem exhausted12:prefixBound 12 10 1158 < Part27.mass:=
  projected_short 1158 1069 (by decide) (by intros; omega) (by intros; omega)
    (by intro i hi; norm_num [Active,Part27.lastDebit] <;> omega)

/-- At (4,11) drop the growing part of the triangle's width.
This dispenses with a sharp unprojected count at the last boundary. -/
private theorem rect_inversion {a b c d e f g x y:ℕ}
    (hu:51840 * a ≤ 51840 * 0 + b)
    (he:51840 * c + d = e)
    (hm:c ≤ f)
    (hd:g + f ≤ a)
    (hs:51840*x + b + d < 51840*y + e):x + g < y:=by omega

private theorem convert_prefix (b j n:ℕ)
    (h:10*supportSize + Part41.prefixMass (layerBound b j) n < mass) :
    prefixBound b j n < Part27.mass:=h

theorem exhausted04:prefixBound 4 11 1069 < Part27.mass:=by
  have ha: ∀ i ≤ 993,Active 4 11 i:=by
    intro i hi
    norm_num [Active,Part27.lastDebit] <;> omega
  have ha' : ∀ i ≤ 993,Active 11 11 i:=by
    intro i hi
    norm_num [Active,Part27.lastDebit] <;> omega
  have hr (i «X» «Y» :ℕ) (hx:32160-i*4 ≤ «X») (hy:13920-i*11 ≤ «Y») (hxy: «Y» ≤ «X») :
      864*enlarged 4 11 993 i + («Y»+6)^3*(11*«Y») ≤ («Y»+6)^3*(24*«X»+30):=
    (Nat.add_le_add_right (Nat.mul_le_mul_left 864 (enlarged_le ha i)) _).trans
      (rectangle_raw hx hy hxy)
  have hu:=rect_segment (b:=4) (j:=11) (d:=enlarged 4 11 993) hr 32160 4 0 1069
    (by decide) (by decide) (by decide) (by intros; omega)
  rw [show Part41.prefixMass (enlarged 4 11 993) 0 = 0 by simp [Part41.prefixMass]] at hu
  have he:=debit_sum (b:=11) (j:=11) le_rfl ha'
  have hm:Part41.prefixMass (debitAt 11 11) 993 ≤ Part41.prefixMass (debitAt 4 11) 993:=by
    unfold Part41.prefixMass
    apply sum_le_sum
    intro i hi
    unfold debitAt
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have hd:=debit_paid (b:=4) (j:=11) (k:=993) (n:=1069) (by decide)
  have hs:51840*(10*supportSize) + rectSum 32160 4 11 0 1069 + minusSum 11 11 993 <
      51840*mass + plusSum 11 11 993:=by decide
  exact convert_prefix 4 11 1069 (rect_inversion hu he hm hd hs)

end
end Koala6979.Proof08
