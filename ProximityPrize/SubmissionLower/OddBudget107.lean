import ProximityPrize.SubmissionLower.OddOrders107
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {H : Form k}
namespace Triple
local notation "pd" => MvPolynomial.pderiv
variable [CharP k 2130706433]
open Aster71.Bevel
namespace LineEight

variable {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}

/-- A derivative at maximal weight with a positive zeroth coordinate has no
support when all top terms of that degree omit the zeroth coordinate. -/
theorem pure_vanish {a b c d n : ℕ} (hu : Raw.index H=6)
    (hm : ∀ y∈H.support, ord y=6 → n≤y.degree → y 0=0)
    (h0 : 0<a) (hw : b+2*c+3*d=6) (hd : n≤a+b+c+d) :
    iter 0 a (iter 1 b (iter 2 c (iter 3 d H)))=0 := by
  by_contra hn
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let v : Shape := y + Finsupp.single 0 a + Finsupp.single 1 b +
    Finsupp.single 2 c + Finsupp.single 3 d
  have hx : v∈H.support := step_mem 3 _ (step_mem 2 _ (step_mem 1 _ (step_mem 0 _ hy)))
  have hl : ord v ≤ 6 := (Finset.le_sup (f:=ord) hx).trans hu.le
  have he : ord v=6 := by
    rw [ord_eq] at hl ⊢
    simp [v,Finsupp.single_apply] at hl ⊢
    omega
  have hd' : n≤v.degree := by
    rw [deg_eq]
    simp [v,Finsupp.single_apply]
    omega
  have hv := hm v hx he hd'
  simp [v,Finsupp.single_apply] at hv
  omega

theorem pure_drop (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1)
    (x : Shape) (hx : ord x=6) (h₃ : x 3≤1) (hs : x.degree≤6)
    (he : x.degree%2=0) (h0 : x 0=0)
    (hm : ∀ y∈H.support, ord y=6 → x.degree≤y.degree → y 0=0) (i : ι) :
    lineX (pin i)^(min (μ i) 10-(10-(16-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H) := by
  have hz := two_zero ht
  have hd := deg_eq x
  rw [ord_eq] at hx
  have cases : (x 1=2 ∧ x 2=2 ∧ x 3=0) ∨ (x 1=3 ∧ x 2=0 ∧ x 3=1) ∨
      (x 1=6 ∧ x 2=0 ∧ x 3=0) := by
    have hx₂ : x 2 ≤ 3 := by omega
    interval_cases x 3 <;> interval_cases x 2 <;> simp <;> omega
  rcases cases with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩
  · have h0222 := pure_vanish (a:=1) (b:=0) (c:=3) (d:=0) hu hm (by decide) (by decide) (by omega)
    have h0123 := pure_vanish (a:=1) (b:=1) (c:=1) (d:=1) hu hm (by decide) (by decide) (by omega)
    rw [deg_eq,cut,h0,a,b,c]
    simp only [iter_more, iter_zero] at h0222 h0123 ⊢
    exact pure10_1122 _ _ hu.le hz h0222 h0123 (hp i).divides
  · have h0123 := pure_vanish (a:=1) (b:=1) (c:=1) (d:=1) hu hm (by decide) (by decide) (by omega)
    rw [deg_eq,cut,h0,a,b,c]
    simp only [iter_more, iter_zero] at h0123 ⊢
    exact pure10_1113 _ _ hu.le hz h0123 (hp i).divides
  · have h000222 := pure_vanish (a:=3) (b:=0) (c:=3) (d:=0) hu hm (by decide) (by decide) (by omega)
    have h000123 := pure_vanish (a:=3) (b:=1) (c:=1) (d:=1) hu hm (by decide) (by decide) (by omega)
    have h011112 := pure_vanish (a:=1) (b:=4) (c:=1) (d:=0) hu hm (by decide) (by decide) (by omega)
    rw [deg_eq,cut,h0,a,b,c]
    simp only [iter_more, iter_zero] at h000222 h000123 h011112 ⊢
    exact pure10_111111 _ _ hu.le hz h000222 h000123 h011112 (hp i).divides

/- At positive height each even summit has degree at least four.
Keeping the measured cost of these four derivatives strengthens the bound. -/
theorem plusBudget8' {h : ℕ} (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hpv : summit H%2=0) (hd : 0<h)
    (drop : ∀ (x : Shape), ord x=6 → x 3 ≤ 1 → x.degree≤10 →
      ∀ i, lineX (pin i)^(min (μ i) 8-(8-(12-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H)) :
    1572860+4*h ≤ (∑ i,(8-μ i)) + altitude (131071+h) H := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : summit H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at hpv
  have hn := cut_ne hv ((le_totalDegree hv).trans hb)
  have hcost := cut_cost hn (131071+h)
  have hs := cut_flat hq (fun y hy hy' => hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
  by_cases hl : 11≤v.degree
  · have hbase := Nat.mul_le_mul_right (131071+h) (show 12≤v.degree by omega)
    omega
  have ht' : v 3≤1 := by
    rw [←Clipped.tag_eq]
    exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (12-v.degree)/2
  let val := fun i => min (μ i) 8-(8-R)
  have hr := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
  have hv : R*262144 ≤ (∑ i,(8-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold val R;omega)
  have he := Raw.ceiling (131071+h) _ y hy
  unfold R at hv
  have hlow : 4≤v.degree := by
    have hdeg := deg_eq v
    rw [ord_eq] at hq
    omega
  have hup : v.degree≤10 := by omega
  interval_cases v.degree <;> omega

set_option maxHeartbeats 8000000 in
theorem plusReserve8' {h : ℕ} (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hpv : summit H%2=0) (hd : 0<h) :
    1572860+4*h ≤ (∑ i,(8-μ i)) + altitude (131071+h) H := by
  apply plusBudget8' hi hc hp hu ht hb hpv hd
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
      (x 1=6 ∧ x 2=0 ∧ x 3=0) := by
    have hx₂ : x 2 ≤ 3 := by omega
    interval_cases x 3 <;> interval_cases x 2 <;> simp <;> omega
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

/- An odd summit of weight six has degree at least three.
The actual height contributes once for each derivative. -/
theorem plusBudget9' {h : ℕ} (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hpv : summit H%2=1) (hd : 0<h)
    (drop : ∀ (x : Shape), ord x=6 → x 3 ≤ 1 → x.degree≤11 →
      ∀ i, lineX (pin i)^(min (μ i) 9-(9-(13-x.degree)/2)) ∣ tube (pin i) (msg i) (cut x H)) :
    1703933+3*h ≤ (∑ i,(9-μ i)) + altitude (131071+h) H := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : summit H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at hpv
  have hn := cut_ne hv ((le_totalDegree hv).trans hb)
  have hcost := cut_cost hn (131071+h)
  have hs := cut_flat hq (fun y hy hy' => hmax y (mem_filter.mpr ⟨hy,hy'⟩)) hu
  by_cases hl : 12≤v.degree
  · have hbase := Nat.mul_le_mul_right (131071+h) (show 13≤v.degree by omega)
    omega
  have ht' : v 3≤1 := by
    rw [←Clipped.tag_eq]
    exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let R := (13-v.degree)/2
  let val := fun i => min (μ i) 9-(9-R)
  have hr := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (drop v hq ht' (by omega) i)) y)
  have hv : R*262144 ≤ (∑ i,(9-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold val R;omega)
  have he := Raw.ceiling (131071+h) _ y hy
  unfold R at hv
  have hlow : 3≤v.degree := by
    have hdeg := deg_eq v
    rw [ord_eq] at hq
    omega
  have hup : v.degree≤11 := by omega
  interval_cases v.degree <;> omega

set_option maxHeartbeats 8000000 in
theorem plusReserve9' {h : ℕ} (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hu : Raw.index H=6) (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤16)
    (hpv : summit H%2=1) (hd : 0<h) :
    1703933+3*h ≤ (∑ i,(9-μ i)) + altitude (131071+h) H := by
  apply plusBudget9' hi hc hp hu ht hb hpv hd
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
      (x 1=6 ∧ x 2=0 ∧ x 3=0) := by
    have hx₂ : x 2 ≤ 3 := by omega
    interval_cases x 3 <;> interval_cases x 2 <;> simp <;> omega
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

theorem even_cost (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hu : Raw.index H=6) (v : Shape) (hq : ord v=6) (hv : v∈H.support)
    (hl : v.degree≤12) (hmax : ∀ y∈H.support, ord y=6 → y.degree≤v.degree)
    (d R : ℕ) (hr : R≤10)
    (drop : ∀ i, lineX (pin i)^(min (μ i) 10-(10-R)) ∣ tube (pin i) (msg i) (cut v H)) :
    R*262144+v.degree*d ≤ (∑ i,(10-μ i)) + altitude d H := by
  have hn := cut_ne hv (by omega)
  have hcost := cut_cost hn d
  have hs := cut_flat hq hmax hu
  obtain ⟨y,hy⟩ := support_nonempty.mpr hn
  let val := fun i => min (μ i) 10-(10-R)
  have hroots := roots_bound (J:=univ) (μ:=val) hi (mem_support_iff.mp hy) (fun i _ =>
    line_coeff.mp (to_flat_dvd hs (drop i)) y)
  have hv : R*262144 ≤ (∑ i,(10-μ i)) + ∑ i,val i := by
    have he : R*262144 = ∑ _i : ι,R := by simp [hc,Nat.mul_comm]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold val;omega)
  have he := Raw.ceiling d _ y hy
  have haux := hroots.trans ((Nat.le_add_right _ _).trans he)
  apply (Nat.add_le_add_right hv _).trans
  rw [Nat.add_assoc]
  exact add_le_add le_rfl ((Nat.add_le_add_right haux _).trans hcost)

end LineEight
end Triple
end Aster71.Contact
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

open Aster71.Contact.Triple

local notation "pd" => MvPolynomial.pderiv

open Bevel
variable {F G : Form k}

open Contact.Triple.LineEight

theorem Trace.evenTen (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H=6)
    (ht : Clipped.endWeight H≤1) (hb : H.totalDegree≤13)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (ho : summit H%2=0) :
    1843056 ≤ (∑ i,(10-μ i)) + altitude (131071+D.natDegree) H + 8*(1007-D.natDegree) := by
  have hn : H ≠ 0 := by intro hz;rw [hz] at hu; simp [Raw.index,weightedTotalDegree] at hu
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn) (fun y => ord y)
  have hs : (H.support.filter fun x => ord x=6).Nonempty :=
    ⟨x,mem_filter.mpr ⟨hx,he.symm.trans hu⟩⟩
  obtain ⟨v,hv,hmax⟩ := exists_max_image _ (fun x => x.degree) hs
  obtain ⟨hv,hq⟩ := mem_filter.mp hv
  have hs₁ : summit H=v.degree :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f:=fun x : Shape => x.degree) (mem_filter.mpr ⟨hv,hq⟩))
  rw [hs₁] at ho

  have hm (y : Shape) (hy : y∈H.support) (he : ord y=6) : y.degree ≤ v.degree :=
    hmax y (mem_filter.mpr ⟨hy,he⟩)
  have short := τ.short
  have pos := τ.positive
  have hd : v.degree≤13 := (le_totalDegree hv).trans hb
  have hl : v.degree≤12 := by omega
  have h₃ : v 3≤1 := by
    rw [←Clipped.tag_eq]
    exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hv).trans ht
  by_cases hlarge : 8≤v.degree
  · have hr := even_cost (μ:=μ) (msg:=word ρ fam) (grid_inj ρ) IRSProfile.card_index hu v hq hv hl hm
      (131071+D.natDegree) ((14-v.degree)/2) (by omega) (even10 hp hu ht v hq h₃ hl ho)
    interval_cases v.degree <;> omega
  by_cases hex : ∃ w∈H.support, ord w=6 ∧ w.degree=v.degree ∧ 0<w 0
  · obtain ⟨w,hw,hwq,hwdeg,hw₀⟩ := hex
    have hn := cut_ne hw (by omega)
    have hw₃ : w 3≤1 := by
      rw [←Clipped.tag_eq]
      exact (Finset.le_sup (f:=Finsupp.weight Clipped.tag) hw).trans ht
    let x := w-Finsupp.single (0:Fin 4) 1
    have hx : x 0+1=w 0 ∧ x 1=w 1 ∧ x 2=w 2 ∧ x 3=w 3 := by
      simp [x,Finsupp.single_apply];omega
    have hd' : x.degree+1=w.degree := by rw [deg_eq,deg_eq];omega
    have hi : ord x=6 := by rw [ord_eq] at hwq ⊢;omega
    have hdiff : pd 0 (cut x H)=cut w H := by
      unfold cut
      rw [←iter_more,hx.1,hx.2.1,hx.2.2.1,hx.2.2.2]
    have hn' : cut x H≠0 := fun hz => hn (by rw [←hdiff,hz,map_zero])
    have hs := cut_affine hi (fun y hy he => (hm y hy he).trans (by omega)) hu
    have drop := low10 hp hu ht x hi (by omega) (by omega) (by omega)
    have hr := τ.collectWide g hh hu (affineCost hn' hs) hn' 10 (10-(15-x.degree)/2) 1
      (by omega) drop (fun i j _ => beyond hs (drop i) j)
    have up : x.degree≤5 := by omega
    interval_cases x.degree <;> omega
  have hpure : ∀ y∈H.support, ord y=6 → v.degree≤y.degree → y 0=0 := by
    intro y hy he hy'
    by_contra hne
    exact hex ⟨y,hy,he,le_antisymm (hm y hy he) hy',Nat.pos_of_ne_zero hne⟩
  have hv0 := hpure v hv hq le_rfl
  have hr := even_cost (μ:=μ) (msg:=word ρ fam) (grid_inj ρ) IRSProfile.card_index hu v hq hv hl hm
    (131071+D.natDegree) ((16-v.degree)/2) (by omega) (pure_drop hp hu ht v hq h₃ (by omega) ho hv0 hpure)
  interval_cases v.degree <;> omega
end Aster71.Swell
end

