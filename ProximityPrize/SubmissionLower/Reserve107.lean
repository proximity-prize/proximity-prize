import ProximityPrize.SubmissionLower.GapRoll
import ProximityPrize.SubmissionLower.RowBounds
import ProximityPrize.SubmissionLower.Odd107
import ProximityPrize.SubmissionLower.Slateord7_10
import ProximityPrize.SubmissionLower.Band107
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Contact.Triple.LineEight
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Aster71.Bevel
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] [CharP k 2130706433]
  {H : Form k} {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ} {h : ℕ}

private theorem deg_ge_three {v : Shape} (hq : ord v = 6) (ht : v 3 ≤ 1) : 3 ≤ v.degree := by
  rw [ord_eq] at hq; rw [deg_eq]; omega

private theorem budget7_h (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16) (hh0 : h≤1007)
    (drop : ∀ (x : Shape), ord x=6 → x 3 ≤ 1 → x.degree≤9 →
      ∀ i, lineX (pin i)^(min (μ i) 7-(7-(11-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H)) :
    1314738 ≤ (∑ i,(7-μ i)) + altitude (131071+h) H + 4*(1007-h) := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty := ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hn := cut_ne hv ((le_totalDegree hv).trans hb)
  have hcost := cut_cost hn (131071+h)
  have hs := cut_flat hq (fun y hy hy' => hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
  have ht' : v 3≤1 := by rw [←Clipped.tag_eq]; exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  have hv3 := deg_ge_three hq ht'
  by_cases hl : 10≤v.degree
  · have := Nat.mul_le_mul_right (131071+h) hl; omega
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (11-v.degree)/2
  let val := fun i => min (μ i) 7-(7-R)
  have hr := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
  have hv' : R*262144 ≤ (∑ i,(7-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]; exact sum_le_sum (fun i _ => by unfold val R;omega)
  have he := Raw.ceiling (131071+h) _ y hy
  unfold R at hv'
  interval_cases v.degree <;> omega

private theorem budget8_h (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16) (hh0 : h≤1007)
    (drop : ∀ (x : Shape), ord x=6 → x 3 ≤ 1 → x.degree≤10 →
      ∀ i, lineX (pin i)^(min (μ i) 8-(8-(12-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H)) :
    1444802 ≤ (∑ i,(8-μ i)) + altitude (131071+h) H + 3*(1007-h) := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty := ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hn := cut_ne hv ((le_totalDegree hv).trans hb)
  have hcost := cut_cost hn (131071+h)
  have hs := cut_flat hq (fun y hy hy' => hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
  have ht' : v 3≤1 := by rw [←Clipped.tag_eq]; exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  have hv3 := deg_ge_three hq ht'
  by_cases hl : 11≤v.degree
  · have := Nat.mul_le_mul_right (131071+h) hl; omega
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (12-v.degree)/2
  let val := fun i => min (μ i) 8-(8-R)
  have hr := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
  have hv' : R*262144 ≤ (∑ i,(8-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]; exact sum_le_sum (fun i _ => by unfold val R;omega)
  have he := Raw.ceiling (131071+h) _ y hy
  unfold R at hv'
  interval_cases v.degree <;> omega

private theorem budget9_h (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16) (hh0 : h≤1007)
    (drop : ∀ (x : Shape), ord x=6 → x 3 ≤ 1 → x.degree≤11 →
      ∀ i, lineX (pin i)^(min (μ i) 9-(9-(13-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H)) :
    1576880 ≤ (∑ i,(9-μ i)) + altitude (131071+h) H + 4*(1007-h) := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty := ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hn := cut_ne hv ((le_totalDegree hv).trans hb)
  have hcost := cut_cost hn (131071+h)
  have hs := cut_flat hq (fun y hy hy' => hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
  have ht' : v 3≤1 := by rw [←Clipped.tag_eq]; exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  have hv3 := deg_ge_three hq ht'
  by_cases hl : 12≤v.degree
  · have := Nat.mul_le_mul_right (131071+h) hl; omega
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (13-v.degree)/2
  let val := fun i => min (μ i) 9-(9-R)
  have hr := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
  have hv' : R*262144 ≤ (∑ i,(9-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]; exact sum_le_sum (fun i _ => by unfold val R;omega)
  have he := Raw.ceiling (131071+h) _ y hy
  unfold R at hv'
  interval_cases v.degree <;> omega

private theorem plusBudget8_h (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hpv : summit H%2=0) (hh0 : h≤1007)
    (drop : ∀ (x : Shape), ord x=6 → x 3 ≤ 1 → x.degree≤10 →
      ∀ i, lineX (pin i)^(min (μ i) 8-(8-(12-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H)) :
    1576880 ≤ (∑ i,(8-μ i)) + altitude (131071+h) H + 4*(1007-h) := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty := ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : summit H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at hpv
  have hn := cut_ne hv ((le_totalDegree hv).trans hb)
  have hcost := cut_cost hn (131071+h)
  have hs := cut_flat hq (fun y hy hy' => hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
  have ht' : v 3≤1 := by rw [←Clipped.tag_eq]; exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  have hv3 := deg_ge_three hq ht'
  by_cases hl : 11≤v.degree
  · have hl12 : 12≤v.degree := by omega
    have := Nat.mul_le_mul_right (131071+h) hl12; omega
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (12-v.degree)/2
  let val := fun i => min (μ i) 8-(8-R)
  have hr := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
  have hv' : R*262144 ≤ (∑ i,(8-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]; exact sum_le_sum (fun i _ => by unfold val R;omega)
  have he := Raw.ceiling (131071+h) _ y hy
  unfold R at hv'
  interval_cases v.degree <;> omega

private theorem plusBudget9_h (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hpv : summit H%2=1) (hh0 : h≤1007)
    (drop : ∀ (x : Shape), ord x=6 → x 3 ≤ 1 → x.degree≤11 →
      ∀ i, lineX (pin i)^(min (μ i) 9-(9-(13-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H)) :
    1706944 ≤ (∑ i,(9-μ i)) + altitude (131071+h) H + 3*(1007-h) := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty := ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : summit H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at hpv
  have hn := cut_ne hv ((le_totalDegree hv).trans hb)
  have hcost := cut_cost hn (131071+h)
  have hs := cut_flat hq (fun y hy hy' => hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
  have ht' : v 3≤1 := by rw [←Clipped.tag_eq]; exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  have hv3 := deg_ge_three hq ht'
  by_cases hl : 12≤v.degree
  · have hl13 : 13≤v.degree := by omega
    have := Nat.mul_le_mul_right (131071+h) hl13; omega
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (13-v.degree)/2
  let val := fun i => min (μ i) 9-(9-R)
  have hr := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
  have hv' : R*262144 ≤ (∑ i,(9-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]; exact sum_le_sum (fun i _ => by unfold val R;omega)
  have he := Raw.ceiling (131071+h) _ y hy
  unfold R at hv'
  interval_cases v.degree <;> omega

private theorem plusBudget10_h (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤13)
    (hpv : summit H%2=0) (hh0 : h≤1007)
    (drop : ∀ (x : Shape), ord x=6 → x 3 ≤ 1 → x.degree≤12 → x.degree%2=0 →
      ∀ i, lineX (pin i)^(min (μ i) 10-(10-(14-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H)) :
    1839024 ≤ (∑ i,(10-μ i)) + altitude (131071+h) H + 4*(1007-h) := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty := ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : summit H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at hpv
  have hn := cut_ne hv ((le_totalDegree hv).trans (show H.totalDegree≤16 by omega))
  have hcost := cut_cost hn (131071+h)
  have hs := cut_flat hq (fun y hy hy' => hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
  have hvd : v.degree≤13 := (le_totalDegree hv).trans hb
  have hl : v.degree≤12 := by omega
  have ht' : v 3≤1 := by rw [←Clipped.tag_eq]; exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  have hv3 := deg_ge_three hq ht'
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (14-v.degree)/2
  let val := fun i => min (μ i) 10-(10-R)
  have hr := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (drop v hq ht' hl hpv i)) y)
  have hv' : R*262144 ≤ (∑ i,(10-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]; exact sum_le_sum (fun i _ => by unfold val R;omega)
  have he := Raw.ceiling (131071+h) _ y hy
  unfold R at hv'
  interval_cases v.degree <;> omega

theorem reserve7_h (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16) (hh0 : h≤1007) :
    1314738 ≤ (∑ i,(7-μ i)) + altitude (131071+h) H + 4*(1007-h) := by
  apply budget7_h hi hc hp hu ht hb hh0
  intro x hx h₃ hn i
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn ⊢
  unfold cut
  have cases : (x 1=0 ∧ x 2=3 ∧ x 3=0) ∨
      (x 1=1 ∧ x 2=1 ∧ x 3=1) ∨
      (x 1=2 ∧ x 2=2 ∧ x 3=0) ∨
      (x 1=3 ∧ x 2=0 ∧ x 3=1) ∨
      (x 1=4 ∧ x 2=1 ∧ x 3=0) ∨
      (x 1=6 ∧ x 2=0 ∧ x 3=0) := by omega
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact force7_222 _ _ hu.le hz hh
    · exact force7_0222 _ _ hu.le hz hh
    · exact force7_00222 _ _ hu.le hz hh
    · exact force7_000222 _ _ hu.le hz hh
    · exact force7_0000222 _ _ hu.le hz hh
    · exact force7_00000222 _ _ hu.le hz hh
    · exact force7_000000222 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact force7_123 _ _ hu.le hz hh
    · exact force7_0123 _ _ hu.le hz hh
    · exact force7_00123 _ _ hu.le hz hh
    · exact force7_000123 _ _ hu.le hz hh
    · exact force7_0000123 _ _ hu.le hz hh
    · exact force7_00000123 _ _ hu.le hz hh
    · exact force7_000000123 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤5 := by omega
    interval_cases x 0
    · exact force7_1122 _ _ hu.le hz hh
    · exact force7_01122 _ _ hu.le hz hh
    · exact force7_001122 _ _ hu.le hz hh
    · exact force7_0001122 _ _ hu.le hz hh
    · exact force7_00001122 _ _ hu.le hz hh
    · exact force7_000001122 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤5 := by omega
    interval_cases x 0
    · exact force7_1113 _ _ hu.le hz hh
    · exact force7_01113 _ _ hu.le hz hh
    · exact force7_001113 _ _ hu.le hz hh
    · exact force7_0001113 _ _ hu.le hz hh
    · exact force7_00001113 _ _ hu.le hz hh
    · exact force7_000001113 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤4 := by omega
    interval_cases x 0
    · exact force7_11112 _ _ hu.le hz hh
    · exact force7_011112 _ _ hu.le hz hh
    · exact force7_0011112 _ _ hu.le hz hh
    · exact force7_00011112 _ _ hu.le hz hh
    · exact force7_000011112 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤3 := by omega
    interval_cases x 0
    · exact force7_111111 _ _ hu.le hz hh
    · exact force7_0111111 _ _ hu.le hz hh
    · exact force7_00111111 _ _ hu.le hz hh
    · exact force7_000111111 _ _ hu.le hz hh

theorem reserve8_h (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16) (hh0 : h≤1007) :
    1444802 ≤ (∑ i,(8-μ i)) + altitude (131071+h) H + 3*(1007-h) := by
  apply budget8_h hi hc hp hu ht hb hh0
  intro x hx h₃ hn i
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn ⊢
  unfold cut
  have cases : (x 1=0 ∧ x 2=3 ∧ x 3=0) ∨
      (x 1=1 ∧ x 2=1 ∧ x 3=1) ∨
      (x 1=2 ∧ x 2=2 ∧ x 3=0) ∨
      (x 1=3 ∧ x 2=0 ∧ x 3=1) ∨
      (x 1=4 ∧ x 2=1 ∧ x 3=0) ∨
      (x 1=6 ∧ x 2=0 ∧ x 3=0) := by omega
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact force8_222 _ _ hu.le hz hh
    · exact force8_0222 _ _ hu.le hz hh
    · exact force8_00222 _ _ hu.le hz hh
    · exact force8_000222 _ _ hu.le hz hh
    · exact force8_0000222 _ _ hu.le hz hh
    · exact force8_00000222 _ _ hu.le hz hh
    · exact force8_000000222 _ _ hu.le hz hh
    · exact force8_0000000222 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact force8_123 _ _ hu.le hz hh
    · exact force8_0123 _ _ hu.le hz hh
    · exact force8_00123 _ _ hu.le hz hh
    · exact force8_000123 _ _ hu.le hz hh
    · exact force8_0000123 _ _ hu.le hz hh
    · exact force8_00000123 _ _ hu.le hz hh
    · exact force8_000000123 _ _ hu.le hz hh
    · exact force8_0000000123 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact force8_1122 _ _ hu.le hz hh
    · exact force8_01122 _ _ hu.le hz hh
    · exact force8_001122 _ _ hu.le hz hh
    · exact force8_0001122 _ _ hu.le hz hh
    · exact force8_00001122 _ _ hu.le hz hh
    · exact force8_000001122 _ _ hu.le hz hh
    · exact force8_0000001122 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact force8_1113 _ _ hu.le hz hh
    · exact force8_01113 _ _ hu.le hz hh
    · exact force8_001113 _ _ hu.le hz hh
    · exact force8_0001113 _ _ hu.le hz hh
    · exact force8_00001113 _ _ hu.le hz hh
    · exact force8_000001113 _ _ hu.le hz hh
    · exact force8_0000001113 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤5 := by omega
    interval_cases x 0
    · exact force8_11112 _ _ hu.le hz hh
    · exact force8_011112 _ _ hu.le hz hh
    · exact force8_0011112 _ _ hu.le hz hh
    · exact force8_00011112 _ _ hu.le hz hh
    · exact force8_000011112 _ _ hu.le hz hh
    · exact force8_0000011112 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤4 := by omega
    interval_cases x 0
    · exact force8_111111 _ _ hu.le hz hh
    · exact force8_0111111 _ _ hu.le hz hh
    · exact force8_00111111 _ _ hu.le hz hh
    · exact force8_000111111 _ _ hu.le hz hh
    · exact force8_0000111111 _ _ hu.le hz hh

theorem reserve9_h (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16) (hh0 : h≤1007) :
    1576880 ≤ (∑ i,(9-μ i)) + altitude (131071+h) H + 4*(1007-h) := by
  apply budget9_h hi hc hp hu ht hb hh0
  intro x hx h₃ hn i
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn ⊢
  unfold cut
  have cases : (x 1=0 ∧ x 2=3 ∧ x 3=0) ∨
      (x 1=1 ∧ x 2=1 ∧ x 3=1) ∨
      (x 1=2 ∧ x 2=2 ∧ x 3=0) ∨
      (x 1=3 ∧ x 2=0 ∧ x 3=1) ∨
      (x 1=4 ∧ x 2=1 ∧ x 3=0) ∨
      (x 1=6 ∧ x 2=0 ∧ x 3=0) := by omega
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤8 := by omega
    interval_cases x 0
    · exact force9_222 _ _ hu.le hz hh
    · exact force9_0222 _ _ hu.le hz hh
    · exact force9_00222 _ _ hu.le hz hh
    · exact force9_000222 _ _ hu.le hz hh
    · exact force9_0000222 _ _ hu.le hz hh
    · exact force9_00000222 _ _ hu.le hz hh
    · exact force9_000000222 _ _ hu.le hz hh
    · exact force9_0000000222 _ _ hu.le hz hh
    · exact force9_00000000222 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤8 := by omega
    interval_cases x 0
    · exact force9_123 _ _ hu.le hz hh
    · exact force9_0123 _ _ hu.le hz hh
    · exact force9_00123 _ _ hu.le hz hh
    · exact force9_000123 _ _ hu.le hz hh
    · exact force9_0000123 _ _ hu.le hz hh
    · exact force9_00000123 _ _ hu.le hz hh
    · exact force9_000000123 _ _ hu.le hz hh
    · exact force9_0000000123 _ _ hu.le hz hh
    · exact force9_00000000123 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact force9_1122 _ _ hu.le hz hh
    · exact force9_01122 _ _ hu.le hz hh
    · exact force9_001122 _ _ hu.le hz hh
    · exact force9_0001122 _ _ hu.le hz hh
    · exact force9_00001122 _ _ hu.le hz hh
    · exact force9_000001122 _ _ hu.le hz hh
    · exact force9_0000001122 _ _ hu.le hz hh
    · exact force9_00000001122 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact force9_1113 _ _ hu.le hz hh
    · exact force9_01113 _ _ hu.le hz hh
    · exact force9_001113 _ _ hu.le hz hh
    · exact force9_0001113 _ _ hu.le hz hh
    · exact force9_00001113 _ _ hu.le hz hh
    · exact force9_000001113 _ _ hu.le hz hh
    · exact force9_0000001113 _ _ hu.le hz hh
    · exact force9_00000001113 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact force9_11112 _ _ hu.le hz hh
    · exact force9_011112 _ _ hu.le hz hh
    · exact force9_0011112 _ _ hu.le hz hh
    · exact force9_00011112 _ _ hu.le hz hh
    · exact force9_000011112 _ _ hu.le hz hh
    · exact force9_0000011112 _ _ hu.le hz hh
    · exact force9_00000011112 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤5 := by omega
    interval_cases x 0
    · exact force9_111111 _ _ hu.le hz hh
    · exact force9_0111111 _ _ hu.le hz hh
    · exact force9_00111111 _ _ hu.le hz hh
    · exact force9_000111111 _ _ hu.le hz hh
    · exact force9_0000111111 _ _ hu.le hz hh
    · exact force9_00000111111 _ _ hu.le hz hh

theorem plusReserve8_h (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hpv : summit H%2=0) (hh0 : h≤1007) :
    1576880 ≤ (∑ i,(8-μ i)) + altitude (131071+h) H + 4*(1007-h) := by
  apply plusBudget8_h hi hc hp hu ht hb hpv hh0
  intro x hx h₃ hn i
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn ⊢
  unfold cut
  have cases : (x 1=0 ∧ x 2=3 ∧ x 3=0) ∨
      (x 1=1 ∧ x 2=1 ∧ x 3=1) ∨
      (x 1=2 ∧ x 2=2 ∧ x 3=0) ∨
      (x 1=3 ∧ x 2=0 ∧ x 3=1) ∨
      (x 1=4 ∧ x 2=1 ∧ x 3=0) ∨
      (x 1=6 ∧ x 2=0 ∧ x 3=0) := by omega
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact force8_222 _ _ hu.le hz hh
    · exact force8_0222 _ _ hu.le hz hh
    · exact force8_00222 _ _ hu.le hz hh
    · exact force8_000222 _ _ hu.le hz hh
    · exact force8_0000222 _ _ hu.le hz hh
    · exact force8_00000222 _ _ hu.le hz hh
    · exact force8_000000222 _ _ hu.le hz hh
    · exact force8_0000000222 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact force8_123 _ _ hu.le hz hh
    · exact force8_0123 _ _ hu.le hz hh
    · exact force8_00123 _ _ hu.le hz hh
    · exact force8_000123 _ _ hu.le hz hh
    · exact force8_0000123 _ _ hu.le hz hh
    · exact force8_00000123 _ _ hu.le hz hh
    · exact force8_000000123 _ _ hu.le hz hh
    · exact force8_0000000123 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact force8_1122 _ _ hu.le hz hh
    · exact force8_01122 _ _ hu.le hz hh
    · exact force8_001122 _ _ hu.le hz hh
    · exact force8_0001122 _ _ hu.le hz hh
    · exact force8_00001122 _ _ hu.le hz hh
    · exact force8_000001122 _ _ hu.le hz hh
    · exact force8_0000001122 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact force8_1113 _ _ hu.le hz hh
    · exact force8_01113 _ _ hu.le hz hh
    · exact force8_001113 _ _ hu.le hz hh
    · exact force8_0001113 _ _ hu.le hz hh
    · exact force8_00001113 _ _ hu.le hz hh
    · exact force8_000001113 _ _ hu.le hz hh
    · exact force8_0000001113 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤5 := by omega
    interval_cases x 0
    · exact force8_11112 _ _ hu.le hz hh
    · exact force8_011112 _ _ hu.le hz hh
    · exact force8_0011112 _ _ hu.le hz hh
    · exact force8_00011112 _ _ hu.le hz hh
    · exact force8_000011112 _ _ hu.le hz hh
    · exact force8_0000011112 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤4 := by omega
    interval_cases x 0
    · exact force8_111111 _ _ hu.le hz hh
    · exact force8_0111111 _ _ hu.le hz hh
    · exact force8_00111111 _ _ hu.le hz hh
    · exact force8_000111111 _ _ hu.le hz hh
    · exact force8_0000111111 _ _ hu.le hz hh

theorem plusReserve9_h (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hpv : summit H%2=1) (hh0 : h≤1007) :
    1706944 ≤ (∑ i,(9-μ i)) + altitude (131071+h) H + 3*(1007-h) := by
  apply plusBudget9_h hi hc hp hu ht hb hpv hh0
  intro x hx h₃ hn i
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn ⊢
  unfold cut
  have cases : (x 1=0 ∧ x 2=3 ∧ x 3=0) ∨
      (x 1=1 ∧ x 2=1 ∧ x 3=1) ∨
      (x 1=2 ∧ x 2=2 ∧ x 3=0) ∨
      (x 1=3 ∧ x 2=0 ∧ x 3=1) ∨
      (x 1=4 ∧ x 2=1 ∧ x 3=0) ∨
      (x 1=6 ∧ x 2=0 ∧ x 3=0) := by omega
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤8 := by omega
    interval_cases x 0
    · exact force9_222 _ _ hu.le hz hh
    · exact force9_0222 _ _ hu.le hz hh
    · exact force9_00222 _ _ hu.le hz hh
    · exact force9_000222 _ _ hu.le hz hh
    · exact force9_0000222 _ _ hu.le hz hh
    · exact force9_00000222 _ _ hu.le hz hh
    · exact force9_000000222 _ _ hu.le hz hh
    · exact force9_0000000222 _ _ hu.le hz hh
    · exact force9_00000000222 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤8 := by omega
    interval_cases x 0
    · exact force9_123 _ _ hu.le hz hh
    · exact force9_0123 _ _ hu.le hz hh
    · exact force9_00123 _ _ hu.le hz hh
    · exact force9_000123 _ _ hu.le hz hh
    · exact force9_0000123 _ _ hu.le hz hh
    · exact force9_00000123 _ _ hu.le hz hh
    · exact force9_000000123 _ _ hu.le hz hh
    · exact force9_0000000123 _ _ hu.le hz hh
    · exact force9_00000000123 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact force9_1122 _ _ hu.le hz hh
    · exact force9_01122 _ _ hu.le hz hh
    · exact force9_001122 _ _ hu.le hz hh
    · exact force9_0001122 _ _ hu.le hz hh
    · exact force9_00001122 _ _ hu.le hz hh
    · exact force9_000001122 _ _ hu.le hz hh
    · exact force9_0000001122 _ _ hu.le hz hh
    · exact force9_00000001122 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · exact force9_1113 _ _ hu.le hz hh
    · exact force9_01113 _ _ hu.le hz hh
    · exact force9_001113 _ _ hu.le hz hh
    · exact force9_0001113 _ _ hu.le hz hh
    · exact force9_00001113 _ _ hu.le hz hh
    · exact force9_000001113 _ _ hu.le hz hh
    · exact force9_0000001113 _ _ hu.le hz hh
    · exact force9_00000001113 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact force9_11112 _ _ hu.le hz hh
    · exact force9_011112 _ _ hu.le hz hh
    · exact force9_0011112 _ _ hu.le hz hh
    · exact force9_00011112 _ _ hu.le hz hh
    · exact force9_000011112 _ _ hu.le hz hh
    · exact force9_0000011112 _ _ hu.le hz hh
    · exact force9_00000011112 _ _ hu.le hz hh
  · rw [a,b,c] at hn ⊢
    have hv : x 0≤5 := by omega
    interval_cases x 0
    · exact force9_111111 _ _ hu.le hz hh
    · exact force9_0111111 _ _ hu.le hz hh
    · exact force9_00111111 _ _ hu.le hz hh
    · exact force9_000111111 _ _ hu.le hz hh
    · exact force9_0000111111 _ _ hu.le hz hh
    · exact force9_00000111111 _ _ hu.le hz hh

theorem plusReserve10_h (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤13)
    (hpv : summit H%2=0) (hh0 : h≤1007) :
    1839024 ≤ (∑ i,(10-μ i)) + altitude (131071+h) H + 4*(1007-h) := by
  apply plusBudget10_h hi hc hp hu ht hb hpv hh0
  intro x hx h₃ hn he i
  have hz := two_zero ht
  have hh := (hp i).divides
  rw [ord_eq] at hx
  rw [deg_eq] at hn he ⊢
  unfold cut
  have cases : (x 1=0 ∧ x 2=3 ∧ x 3=0) ∨
      (x 1=1 ∧ x 2=1 ∧ x 3=1) ∨
      (x 1=2 ∧ x 2=2 ∧ x 3=0) ∨
      (x 1=3 ∧ x 2=0 ∧ x 3=1) ∨
      (x 1=4 ∧ x 2=1 ∧ x 3=0) ∨
      (x 1=6 ∧ x 2=0 ∧ x 3=0) := by omega
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤9 := by omega
    interval_cases x 0
    · omega
    · exact force10_0222 _ _ hu.le hz hh
    · omega
    · exact force10_000222 _ _ hu.le hz hh
    · omega
    · exact force10_00000222 _ _ hu.le hz hh
    · omega
    · exact force10_0000000222 _ _ hu.le hz hh
    · omega
    · exact force10_000000000222 _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤9 := by omega
    interval_cases x 0
    · omega
    · exact force10_0123 _ _ hu.le hz hh
    · omega
    · exact force10_000123 _ _ hu.le hz hh
    · omega
    · exact force10_00000123 _ _ hu.le hz hh
    · omega
    · exact force10_0000000123 _ _ hu.le hz hh
    · omega
    · exact force10_000000000123 _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤8 := by omega
    interval_cases x 0
    · exact force10_1122 _ _ hu.le hz hh
    · omega
    · exact force10_001122 _ _ hu.le hz hh
    · omega
    · exact force10_00001122 _ _ hu.le hz hh
    · omega
    · exact force10_0000001122 _ _ hu.le hz hh
    · omega
    · exact force10_000000001122 _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤8 := by omega
    interval_cases x 0
    · exact force10_1113 _ _ hu.le hz hh
    · omega
    · exact force10_001113 _ _ hu.le hz hh
    · omega
    · exact force10_00001113 _ _ hu.le hz hh
    · omega
    · exact force10_0000001113 _ _ hu.le hz hh
    · omega
    · exact force10_000000001113 _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤7 := by omega
    interval_cases x 0
    · omega
    · exact force10_011112 _ _ hu.le hz hh
    · omega
    · exact force10_00011112 _ _ hu.le hz hh
    · omega
    · exact force10_0000011112 _ _ hu.le hz hh
    · omega
    · exact force10_000000011112 _ _ hu.le hz hh
  · rw [a,b,c] at hn he ⊢
    have hv : x 0≤6 := by omega
    interval_cases x 0
    · exact force10_111111 _ _ hu.le hz hh
    · omega
    · exact force10_00111111 _ _ hu.le hz hh
    · omega
    · exact force10_0000111111 _ _ hu.le hz hh
    · omega
    · exact force10_000000111111 _ _ hu.le hz hh

end Aster71.Contact.Triple.LineEight
end

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
local notation "pd" => MvPolynomial.pderiv
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

open Clipped Bevel
open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable {f : Info} {x : Bevel.Window} {sheet : Aster71.Step14.Sheet}

structure Means (ρ : K →+* k) (fam : Family) (E : Type) [Field E]
    [Algebra (Polynomial k) E] (H : Form k) (f : Info) : Prop where
  money : Affine.budget (Affine.lane f.lane) H.totalDegree (Raw.index H)<(hits fam (fieldJet E ρ fam) H).card
  spare : f.gap=1 → ∃ z ∈ fam.labels, eval (fieldJet E ρ fam z) (MvPolynomial.map (algebraMap (Polynomial k) E) H) ≠ 0

theorem Trace.first_reserve (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : 0 < Raw.index H)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (M : ℕ) :
    (M-1)*178324+(131071+D.natDegree) ≤
      (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H := by
  have ho : Raw.index (1 : Form k) = 0 := by simp [Raw.index, weightedTotalDegree]
  have hd : ¬ H ∣ (1 : Form k) := by
    intro h
    have := Raw.index_factor one_ne_zero h
    omega
  obtain ⟨table⟩ := g.table
  obtain ⟨z,hz,hne⟩ : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) (pd 3 H) ≠ 0 := by
    by_contra! he
    have hb : (1 : Form k) ∈ box k 256 111 111 := full_box.mpr ⟨by simp, by omega⟩
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup hb hd
      (fun z hz _ h => (h (he z hz)).elim)).le
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz
  have hn : pd 3 H ≠ 0 := fun he => hne (by rw [he,map_zero])
  have hdeg := read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz)) (pd 3 H)
  have hr := roots_bound (J:=J) (μ:=fun i => μ i-1) (grid_inj ρ) hne
    (fun i hi => read_order (hs i hi) (partial_drop (hp i).divides))
  have hsum : (M-1)*178324 ≤ (∑ i∈J,(M-μ i)) + ∑ i∈J,(μ i-1) := by
    rw [←hc,mul_comm (M-1),←smul_eq_mul,←sum_const,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by omega)
  have hfull := sum_le_univ_sum_of_nonneg (s:=J) (f:=fun i => M-μ i) (fun _ => Nat.zero_le _)
  refine (Nat.add_le_add_right hsum _).trans ?_
  rw [Nat.add_assoc]
  exact Nat.add_le_add hfull ((Nat.add_le_add_right (hr.trans hdeg) _).trans (partial_height 3 hn _))


theorem Trace.floor_reserve_eight (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H=2)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hb : H.totalDegree ≤ 10) :
    1450846 ≤ (∑ i,(8-μ i)) + altitude (131071+D.natDegree) H + 9*(1007-D.natDegree) := by
  have short := τ.short
  by_cases hz : crest H = 0
  case neg =>
    have := τ.crest_reserve g hh hu hz hp 8 (by decide)
    omega
  let F := pd 3 (pd 3 H)
  have hd : F.totalDegree ≤ 8 := (degree_step 3 (degree_step 3 hb)).trans (by omega)
  by_cases hhigh : 7≤F.totalDegree
  · have hh' := high_floor (grid_inj ρ) IRSProfile.card_index hp hu ht hz
      (show (pd 3 (pd 3 H)).totalDegree=F.totalDegree by rfl) (by omega) (by omega)
      (131071+D.natDegree)
    have ha := sum_le_sum (s:=univ) (fun i _ => Nat.sub_le_sub_right hd (μ i))
    have hv := Nat.mul_le_mul (le_refl (131071+D.natDegree))
      (show 9≤F.totalDegree+2 by omega)
    have hfin := hh'.trans (Nat.add_le_add_right ha _)
    omega
  have hl : F.totalDegree ≤ 6 := by omega
  have hn : F ≠ 0 := twice_ne ht
  have hw : Raw.index F ≤ 0 := index_lo 3 (index_lo 3 hu.le)
  have hd' : ¬ H ∣ F := by
    intro h
    have := Raw.index_factor hn h
    omega
  obtain ⟨table⟩ := g.table
  have hex : ∃ z∈fam.labels, eval (state ((fam.g z).map ρ)) F ≠ 0 := by
    by_contra! he
    exact hh.high.not_ge (regular_section hh.toRich table.toSetup
      (full_box.mpr ⟨hl.trans (by decide : 6≤256),hw.trans (by decide : 0≤111)⟩)
      hd' (fun z hz _ _ => he z hz)).le
  obtain ⟨z,hz',hne⟩ := hex
  obtain ⟨J,hc,hs⟩ := chosen ρ fam hz'
  have hdeg := read_degree (P:=(fam.g z).map ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz')) F
  let v := fun i => if i ∈ J then μ i-2 else min (μ i-6) 2
  have hroot (i : I) : localX (grid ρ i)^v i ∣ eval (state ((fam.g z).map ρ)) F := by
    unfold v
    split
    next hi =>
      apply read_order (hs i hi)
      simpa only [Nat.sub_sub] using partial_drop (partial_drop (hp i).divides)
    have hdiv : lineX (grid ρ i)^min (μ i-6) 2 ∣ F := by
      by_cases h9 : 8 ≤ μ i
      · rw [min_eq_right (by omega : 2≤μ i-6)]
        exact crest_twice8 (hp i).divides h9 hu.le hz hl
      by_cases h8 : 7 ≤ μ i
      · rw [show min (μ i-6) 2 = 1 by omega,pow_one]
        exact crest_flat (hp i).divides (by omega : 6≤μ i) (by omega) (by omega) hu.le hz hl
      rw [show min (μ i-6) 2 = 0 by omega,pow_zero]
      exact one_dvd _
    obtain ⟨G,hG⟩ := hdiv
    rw [hG,map_mul,map_pow,lineX,eval_C]
    exact dvd_mul_right _ _
  have hr := (roots_bound (J:=univ) (μ:=v) (grid_inj ρ) hne (fun i _ => hroot i)).trans hdeg
  have hsum : 2*262144+4*178324 ≤ (∑ i,(8-μ i)) + ∑ i,v i := by
    have hu' : (∑ _ : I,(2:ℕ)) = 2*262144 := by simp [IRSProfile.card_index]
    have hj : (∑ i : I, if i∈J then 4 else (0:ℕ)) = 4*178324 := by
      rw [←sum_filter,filter_mem_eq_inter,univ_inter,sum_const,hc,smul_eq_mul,mul_comm]
    rw [←hu',←hj,←sum_add_distrib,←sum_add_distrib]
    exact sum_le_sum (fun i _ => by unfold v;split <;> omega)
  have he : altitude (131071+D.natDegree) F + 2*(131071+D.natDegree) ≤
      altitude (131071+D.natDegree) H := twice_height hn _
  omega

theorem Trace.grant (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hf : Means ρ fam E H f)
    (hb : f.b=H.totalDegree) (hu : f.u=Raw.index H)
    (hs : topSlope H=f.b+j)
    (hD : f.family=2 → Clipped.endWeight H=2)
    (hL : f.family=1 → Raw.index H=6 ∧ Clipped.endWeight H≤1)
    (hP : f.family=0 → Clipped.endWeight H≤1)
    (hR : f.family=2 → Bevel.topPair H=f.r)
    (hE : f.parity=1 → f.b≤13 ∧ summit H%2=0)
    (hO : f.parity=2 → f.b≤13 ∧ summit H%2=1)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (x : Bevel.Window) :
    (f.fundFor j x).met (altitude (131071+D.natDegree) H) D.natDegree μ := by
  have hshort := τ.short
  have h₀ : 131071 ≤ 131071 + D.natDegree := Nat.le_add_right ..
  unfold Info.fundFor
  split_ifs
  · intro M
    change (f.baseBest0 j M).1 ≤ (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H + (f.baseBest0 j M).2 * (1007-D.natDegree)
    have h_common : f.common M ≤ (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H + 0*(1007-D.natDegree) := by
      rw [zero_mul,add_zero]
      unfold Info.common
      split
      next hv =>
        obtain ⟨z,hz,hz'⟩ := hf.spare hv
        obtain ⟨J,hc,hs'⟩ := chosen ρ fam hz
        exact Bevel.unmarked (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
          hs' hc hp (fun he => hz' (read_zero.mpr he)) M
      exact Nat.zero_le _
    let p0 : ℕ × ℕ := (f.common M, 0)
    unfold Info.baseBest0
    dsimp only
    by_cases h₂ : f.family = 2
    · rw [if_pos h₂]
      refine pickBest_le (p:=p0) (q:=(f.double M, _)) h_common ?_
      unfold Info.double
      split_ifs with h1 h2
      · have hsr := τ.second_reserve g hh (by omega) (hD h₂) hp M h1.2.2
        omega
      · have : M=8 := h2.2.2
        subst M
        exact τ.floor_reserve_eight g hh (by omega) (hD h₂) hp (by omega)
      · exact Nat.zero_le _
    · rw [if_neg h₂]
      by_cases h₁ : f.family = 1
      · rw [if_pos h₁]
        obtain ⟨hi,ht⟩ := hL h₁
        refine pickBest_le (q:=(f.slope0 j M, 0))
          (pickBest_le (q:=(f.summit0 M, _))
            (pickBest_le (p:=p0) (q:=(f.linear0 M, 0)) h_common ?_) ?_) ?_
        · dsimp only; rw [zero_mul,add_zero]
          unfold Info.linear0
          split_ifs with hl he he' he''
          · subst M; exact reserve7 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
          · subst M; exact reserve8 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
          · subst M; exact reserve9 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) h₀
          · exact Nat.zero_le _
          · exact Nat.zero_le _
        · dsimp only
          unfold Info.summit0
          by_cases he : f.parity = 1
          · rw [if_pos he, if_neg (by omega : ¬(f.parity = 2 ∧ M = 10 ∧ f.b ≤ 13)), zero_mul, add_zero]
            obtain ⟨hl,hv⟩ := hE he
            split_ifs with ha ha'
            · rcases ha with ⟨rfl,_⟩
              exact plusReserve8 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv h₀
            · rcases ha' with ⟨rfl,_⟩
              exact plusReserve10 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv h₀
            · exact Nat.zero_le _
          · rw [if_neg he]
            by_cases ho : f.parity = 2
            · rw [if_pos ho]
              obtain ⟨hl,hv⟩ := hO ho
              by_cases h9 : M = 9 ∧ f.b ≤ 13
              · rw [if_pos h9, if_neg (by omega : ¬(f.parity = 2 ∧ M = 10 ∧ f.b ≤ 13)), zero_mul, add_zero]
                rcases h9 with ⟨rfl,_⟩
                exact plusReserve9 (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv h₀
              · rw [if_neg h9]
                by_cases h10 : M = 10 ∧ f.b ≤ 13
                · rw [if_pos h10, if_pos ⟨ho, h10.1, h10.2⟩]
                  rcases h10 with ⟨rfl,_⟩
                  exact τ.oddTen g hh hi ht (by omega) hp hv
                · rw [if_neg h10]
                  exact Nat.zero_le _
            · rw [if_neg ho]
              exact Nat.zero_le _
        · dsimp only; rw [zero_mul,add_zero]
          unfold Info.slope0
          split_ifs with hv
          · have hx := slope_seven (m:=M) (grid_inj ρ) IRSProfile.card_index hp hb.symm hi
              (by omega) hv.1 hv.2.1 (by omega) (131071+D.natDegree) (by omega)
            rw [Nat.mul_comm (131071+D.natDegree)] at hx
            convert le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ h₀) _) hx using 2
          · exact Nat.zero_le _
      · rw [if_neg h₁]; exact h_common
  · intro M
    change (f.baseBest j M).1 ≤ (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H + (f.baseBest j M).2 * (1007-D.natDegree)
    have h_common : f.common M ≤ (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H + 0*(1007-D.natDegree) := by
      rw [zero_mul,add_zero]
      unfold Info.common
      split
      next hv =>
        obtain ⟨z,hz,hz'⟩ := hf.spare hv
        obtain ⟨J,hc,hs'⟩ := chosen ρ fam hz
        exact Bevel.unmarked (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
          hs' hc hp (fun he => hz' (read_zero.mpr he)) M
      exact Nat.zero_le _
    have h_first : f.first M ≤ (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H +
        (if 0<f.u ∧ 0<M then 1 else 0)*(1007-D.natDegree) := by
      unfold Info.first
      split
      next h =>
        have h1 := τ.first_reserve g hh (by omega) hp M
        rw [one_mul]; omega
      exact Nat.zero_le _
    have hp1 := pickBest_le (p:=(f.common M, 0)) (q:=(f.first M, if 0<f.u ∧ 0<M then 1 else 0)) h_common h_first
    let p1 : ℕ × ℕ := pickBest (f.common M, 0) (f.first M, if 0<f.u ∧ 0<M then 1 else 0)
    unfold Info.baseBest
    dsimp only
    by_cases h₂ : f.family = 2
    · rw [if_pos h₂]
      refine pickBest_le (p:=p1) (q:=(f.double M, _)) hp1 ?_
      unfold Info.double
      split_ifs with h1 h2
      · have hsr := τ.second_reserve g hh (by omega) (hD h₂) hp M h1.2.2
        omega
      · have : M=8 := h2.2.2
        subst M
        exact τ.floor_reserve_eight g hh (by omega) (hD h₂) hp (by omega)
      · exact Nat.zero_le _
    · rw [if_neg h₂]
      by_cases h₁ : f.family = 1
      · rw [if_pos h₁]
        obtain ⟨hi,ht⟩ := hL h₁
        refine pickBest_le (q:=(f.slope j M, _))
          (pickBest_le (q:=(f.summit M, _))
            (pickBest_le (p:=p1) (q:=(f.linear M, _)) hp1 ?_) ?_) ?_
        · unfold Info.linear
          split_ifs with hl he he' he''
          · subst M; exact reserve7_h (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hshort
          · subst M; exact reserve8_h (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hshort
          · subst M; exact reserve9_h (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hshort
          · exact Nat.zero_le _
          · exact Nat.zero_le _
        · unfold Info.summit
          split_ifs with he ha ha' ho hb1 hb2
          · obtain ⟨hl,hv⟩ := hE he
            rcases ha with ⟨rfl,_⟩
            exact plusReserve8_h (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv hshort
          · obtain ⟨hl,hv⟩ := hE he
            rcases ha' with ⟨rfl,_⟩
            exact plusReserve10_h (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv hshort
          · exact Nat.zero_le _
          · obtain ⟨hl,hv⟩ := hO ho
            rcases hb1 with ⟨rfl,_⟩
            exact plusReserve9_h (grid_inj ρ) IRSProfile.card_index hp hi ht (by omega) hv hshort
          · obtain ⟨hl,hv⟩ := hO ho
            rcases hb2 with ⟨rfl,_⟩
            exact τ.oddTen g hh hi ht (by omega) hp hv
          · exact Nat.zero_le _
          · exact Nat.zero_le _
        · unfold Info.slope
          split_ifs with hv
          · have hx := slope_seven (m:=M) (grid_inj ρ) IRSProfile.card_index hp hb.symm hi
              (by omega) hv.1 hv.2.1 (by omega) (131071+D.natDegree) (by omega)
            have hm : 262144 + (f.b-1)*132078 =
                (262144 + (131071+D.natDegree)*(f.b-1)) + (f.b-1)*(1007-D.natDegree) := by
              have : 132078 = (131071+D.natDegree) + (1007-D.natDegree) := by omega
              rw [this, Nat.mul_add, Nat.mul_comm (f.b-1) (131071+D.natDegree), Nat.add_assoc]
            dsimp only
            rw [hm]
            convert Nat.add_le_add_right hx ((f.b-1)*(1007-D.natDegree)) using 2
          · exact Nat.zero_le _
      · rw [if_neg h₁]; exact hp1
  · intro M
    change f.crest j M ≤ (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H +
      (if 1≤f.b ∧ f.b<M+j then f.b+j-f.u else 0)*(1007-D.natDegree)
    unfold Info.crest
    split_ifs with h
    · have hsc := spill_crest (m:=M) (j:=j) (grid_inj ρ) IRSProfile.card_index hp hb.symm hu.symm
        hs.ge h.1 h.2 (131071+D.natDegree)
      have hm : 262144 + (f.b+j-f.u)*132078 =
          (262144 + (f.b+j-f.u)*(131071+D.natDegree)) + (f.b+j-f.u)*(1007-D.natDegree) := by
        have : 132078 = (131071+D.natDegree) + (1007-D.natDegree) := by omega
        rw [this, Nat.mul_add, Nat.add_assoc]
      rw [hm]
      convert Nat.add_le_add_right hsc ((f.b+j-f.u)*(1007-D.natDegree)) using 2
    · exact Nat.zero_le _
  · intro M
    exact τ.tensor_reserve g hh hb hu hs hD hL hP hE hO hp M
  · intro M
    change (if f.family=2 ∧ f.r=3 ∧ f.u=6 then
      (if f.b=11 ∧ M=8 then 1495080 else if f.b=13 ∧ M=10 then 1759236 else 0) else 0) ≤
      (∑ i,(M-μ i)) + altitude (131071+D.natDegree) H + 15*(1007-D.natDegree)
    split_ifs with h1 h2 h3
    · rcases h1 with ⟨hf2, hr3, hu6⟩; rcases h2 with ⟨hb11, rfl⟩
      have hcr := τ.cube_reserve g hh hp (by omega) (by rw [hR hf2, hr3]) (Or.inl (by omega))
      simpa [show H.totalDegree = 11 by omega] using hcr
    · rcases h1 with ⟨hf2, hr3, hu6⟩; rcases h3 with ⟨hb13, rfl⟩
      have hcr := τ.cube_reserve g hh hp (by omega) (by rw [hR hf2, hr3]) (Or.inr (by omega))
      simpa [show H.totalDegree = 13 by omega] using hcr
    · exact Nat.zero_le _
    · exact Nat.zero_le _
end Aster71.Swell
end
