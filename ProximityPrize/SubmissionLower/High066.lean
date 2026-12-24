-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.High065

set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzAxisPlate -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
structure Plate where
  B : ℕ
  w : ℕ
  m : ℕ
  u : ℕ
  s : ℕ
  μ : ℕ
  lo : ℕ
  hi : ℕ
  C : ℕ
  H : ℕ
  c : ℕ
  t : ℕ
  f : ℕ
  e : ℕ
  F : ℕ
  v : ℕ
  y : ℕ
  p : ℕ
namespace Plate
variable (d : Plate)
def plan (q : I → ℕ) := boost q d.B d.w d.m d.u
def depth (k : ℕ) := d.m*target + d.u*(k-d.μ)
def jet := d.B + 3*d.w
def dropped := (d.hi + d.μ)/(d.μ+1)
def total (k : ℕ) := sites*d.f + k*d.e
def small (k : ℕ) := sites*d.F + k*d.p
def Safe : Prop :=
  4 ≤ d.B ∧ d.B ≤ 200 ∧ 1 ≤ d.w ∧ 1 ≤ d.s ∧ 5 ≤ d.u ∧ d.jet ≤ 451 ∧
  d.f+d.e+d.F+d.p ≤ 10000000 ∧
  (10000+89000*(d.jet-1))*(d.s+d.w)+10000*d.dropped ≤ 10000*299970
def Match : Prop :=
  cols d.B d.w = d.C ∧ weights d.B d.w = d.H ∧
  cols (d.B-4) (d.w-1) = d.c ∧ weights (d.B-4) (d.w-1) = d.t ∧
  area d.B d.w d.m = d.f ∧ area d.B d.w (d.m+d.u) = d.f+d.e ∧
  area (d.B-4) (d.w-1) (d.m-2) = d.F ∧
  area (d.B-4) (d.w-1) (d.m-3) + d.v = d.F ∧
  area (d.B-4) (d.w-1) (d.m-4) + d.v + d.y = d.F ∧
  area (d.B-4) (d.w-1) (d.m+d.u-5) + d.v + d.y = d.F+d.p
def Budget (r a b k x δ h : ℕ) : Prop :=
  d.s*(d.total k + d₀*d.H) + r*(d.c*h + d.w*δ + a*d.v + b*d.y) + 1000000 ≤
  d.s*(d.C*h) + r*(d.small k + d₀*d.t + d.c*(4*d₀+x+δ))
def Valid : Prop :=
  ∀ (a b k x δ h : ℕ),
    d.lo ≤ k → k ≤ d.hi → a ≤ sites → a+k ≤ 214746+d.μ+x →
    b ≤ x+δ → a+k+2*b ≤ d₀+3*x+2*δ → x ≤ 131073+k →
    (δ = 0 ∨ x = 131073+k) → d.m*target+d.u*k ≤ h+d.u*d.μ →
    d₀*d.B+x ≤ h ∧ d.Budget d.s a b k x δ h ∧ d.Budget (d.s-1) a b k x δ h
theorem fee_at (hm : d.Match) (i : ℕ) :
    area d.B d.w (d.m + if 5 ≤ i then d.u else 0) = d.f + if 5 ≤ i then d.e else 0 := by
  split
  · exact hm.2.2.2.2.2.1
  · simp only [Nat.add_zero,hm.2.2.2.2.1]
theorem sub_at (hm : d.Match) {i : ℕ} (hi : i ≤ 5) :
    d.F + (if 5 ≤ i then d.p else 0) ≤
      area (d.B-4) (d.w-1) (d.m + (if 5 ≤ i then d.u else 0) - i) +
      (if 3 ≤ i then d.v else 0) + (if 4 ≤ i then d.y else 0) := by
  obtain ⟨_,_,_,_,_,_,h₂,h₃,h₄,h₅⟩ := hm
  by_cases h : i ≤ 2
  · simp only [ite_eq_right (show ¬5 ≤ i by omega),
      ite_eq_right (show ¬3 ≤ i by omega),ite_eq_right (show ¬4 ≤ i by omega),
      Nat.add_zero,← h₂]
    exact Plan.area_mono (Nat.sub_le_sub_left h _)
  rcases show i = 3 ∨ i = 4 ∨ i = 5 by omega with rfl|rfl|rfl
  · simpa using h₃.ge
  · simpa using h₄.ge
  · simpa using h₅.ge
theorem max_at (hs : d.Safe) (hm : d.Match) {i : ℕ} (hi : i ≤ 5) :
    area d.B d.w (d.m + if 5 ≤ i then d.u else 0) +
      area (d.B-4) (d.w-1) (d.m + (if 5 ≤ i then d.u else 0) - i) ≤ 10000000 := by
  have hu := hs.2.2.2.2.1
  have hb := hs.2.2.2.2.2.2.1
  have hh := hm.2.2.2.2.2.2.2.2.2
  rw [d.fee_at hm]
  have hd : d.m + (if 5 ≤ i then d.u else 0) - i ≤ d.m + d.u - 5 := by
    split <;> omega
  have ht := Plan.area_mono (B := d.B-4) (w := d.w-1) hd
  exact (Nat.add_le_add (show d.f + (if 5 ≤ i then d.e else 0) ≤ d.f+d.e by split <;> omega) ht).trans (by omega)
end Plate
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisFee -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Plate
variable (d : Plate)
theorem fee (hm : d.Match) (q : I → ℕ) :
    (d.plan q).fullFee = d.total (cnt q 5) := by
  simp only [Scheme.fullFee,plan,boost,d.fee_at hm,sum_add_distrib,
    ← sum_filter,sum_const,smul_eq_mul,card_univ,IRSProfile.card_index]
  rfl
theorem sum_abstract {ι : Type} [Fintype ι] (f g : ι → ℕ) {M : ℕ}
    (h : ∀ i, f i + g i ≤ M) : (∑ i, f i) + (∑ i, g i) ≤ Fintype.card ι*M := by
  rw [← sum_add_distrib]
  refine (sum_le_sum (s := univ) (fun i _ => h i)).trans ?_
  rw [sum_const,smul_eq_mul,card_univ]
theorem sum_generic {ι : Type} [Fintype ι] (hi : Fintype.card ι = 262144) (hs : d.Safe) (hm : d.Match) {q : ι → ℕ} (hq : ∀ i, q i ≤ 5) :
    (∑ i, area d.B d.w (d.m + if 5 ≤ q i then d.u else 0)) +
    (∑ i, area (d.B-4) (d.w-1) (d.m + (if 5 ≤ q i then d.u else 0) - q i)) ≤
      262144 * 10000000 := by
  rw [← hi]
  exact sum_abstract _ _ (fun i => d.max_at hs hm (hq i))
theorem sum_bound (hs : d.Safe) (hm : d.Match) {q : I → ℕ} (hq : ∀ i, q i ≤ 5) :
    (d.plan q).fullFee + (d.plan q).subFee q ≤ 262144*10000000 := by
  simp only [Scheme.fullFee,Scheme.subFee,plan,boost]
  exact d.sum_generic (by rw [IRSProfile.card_index]) hs hm hq
theorem fee_generic {ι : Type} [Fintype ι] (hi : Fintype.card ι = sites) (hm : d.Match) {q : ι → ℕ}
    (hq : ∀ i, q i ≤ 5) :
    sites*d.F + (univ.filter fun i => 5 ≤ q i).card * d.p ≤
      (∑ i, area (d.B-4) (d.w-1) (d.m + (if 5 ≤ q i then d.u else 0) - q i)) +
      (univ.filter fun i => 3 ≤ q i).card * d.v +
      (univ.filter fun i => 4 ≤ q i).card * d.y := by
  have hh := sum_le_sum (s := univ) fun i _ => d.sub_at hm (hq i)
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,card_univ] at hh
  rw [hi] at hh
  exact hh
theorem fee_small (hm : d.Match) {q : I → ℕ} (hq : ∀ i, q i ≤ 5) :
    d.small (cnt q 5) ≤ (d.plan q).subFee q + cnt q 3*d.v + cnt q 4*d.y := by
  simp only [small,cnt,Scheme.subFee,plan,boost]
  exact d.fee_generic (by rw [IRSProfile.card_index]) hm hq
theorem trim {a b k H μ : ℕ} (ha : a ≤ sites) (hb : b ≤ sites)
    (hc : a+k ≤ 214746+μ+H) (hd : a+k+b+b ≤ d₀+3*H) (hf : b ≤ H) :
    ∃ x δ : ℕ, x+δ ≤ H ∧ δ ≤ d₀ ∧
      a+k ≤ 214746+μ+x ∧ b ≤ x+δ ∧ a+k+2*b ≤ d₀+3*x+2*δ ∧ x ≤ 131073+k ∧
      (δ = 0 ∨ x = 131073+k) := by
  unfold sites d₀ at *
  by_cases he : H ≤ 131073+k
  · exact ⟨H,0,by omega⟩
  · exact ⟨131073+k,b-(131073+k),by omega⟩
end Plate
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisCheck -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Plate
variable (d : Plate)
theorem interior (hs : d.Safe) (hm : d.Match)
    {q : I → ℕ} (hq : ∀ i, q i ≤ 5) {H x δ h r : ℕ}
    (hd : d₀*d.B+x ≤ h) (hy : δ ≤ d₀) (hh : 4*d₀+x+δ ≤ H)
    (hb : d.Budget r (cnt q 3) (cnt q 4) (cnt q 5) x δ h) :
    d.s*(d.plan q).fullFee + r*layers (d.B-4) (d.w-1) (h-H) + 1000000 ≤
    d.s*layers d.B d.w h + r*(d.plan q).subFee q := by
  have hc := cut hs.1 hs.2.2.1 hd hy hh
  rw [hm.2.2.1,hm.2.2.2.1] at hc
  have hl := linear (w := d.w) ((Nat.le_add_right _ _).trans hd)
  rw [hm.1,hm.2.1] at hl
  have hm' := d.fee_small hm hq
  rw [d.fee hm]
  unfold Budget at hb
  linarith only [hb,Nat.mul_le_mul_left r hc,Nat.mul_le_mul_left r hm',
    congrArg (d.s * ·) hl]
theorem combine {s E e L M F G B : ℕ} (hs : 1 ≤ s) (hE : 2130706434 ≤ E)
    (he : e ≤ E) (hb : B ≤ 200) (hf : F+G ≤ 262144*10000000)
    (h₀ : s*F + s*M + 1000000 ≤ s*L + s*G)
    (h₁ : s*F + (s-1)*M + 1000000 ≤ s*L + (s-1)*G) :
    (s*E-e)*M + (s*E+B)*F < s*E*L + (s*E-e-B)*G := by
  have h₂ : e ≤ s*E := he.trans (Nat.le_mul_of_pos_left E hs)
  have h₃ : (s*E-e)*G ≤ (s*E-e-B)*G + B*G := by
    rw [Nat.sub_mul (s*E-e) B G]
    omega
  have h₄ : B*(F+G) < 1000000*E :=
    (Nat.mul_le_mul hb hf).trans_lt (by omega)
  have h₅ := Nat.mul_le_mul_left (E-e) h₀
  have h₆ := Nat.mul_le_mul_left e h₁
  zify [hs,h₂,he] at h₅ h₆ h₃ h₄ ⊢
  linarith only [h₃,h₄,h₅,h₆]
theorem rate {E n s w m D R : ℕ} (hE : 2130706434 ≤ E) (hn : n ≤ 451)
    (hc : (10000+89000*(n-1))*(s+w)+10000*m ≤ 10000*299970)
    (hd : D ≤ m*E)
    (hr : 10000*R ≤ 10000*n + 10000*(s*E+w*E+n) + 89000*(n-1)*(s*E+w*E+n)) :
    D+R ≤ 299972*E := by
  have hl := Nat.mul_le_mul_right E hc
  have hx := Nat.mul_le_mul
    (show 10000+89000*(n-1) ≤ 10000+89000*450 by omega) hn
  linarith only [hl,hr,hx,hn,hd,hE]
theorem rebate (a b : ℕ) : a ≤ a-b+b := by omega
theorem budget {q : I → ℕ} {E e H : ℕ} (hs : d.Safe) (hm : d.Match) (hv : d.Valid)
    (hq : ∀ i, q i ≤ 5) (hl : d.lo ≤ cnt q 5) (hh : cnt q 5 ≤ d.hi)
    (hE : 2130706434 ≤ E) (he : e ≤ E) (hH : 4*d₀ ≤ H)
    (hc : cnt q 3+cnt q 5 ≤ 214746+d.μ+(H-4*d₀))
    (ha : cnt q 3+cnt q 5+cnt q 4+cnt q 4 ≤ d₀+3*(H-4*d₀))
    (hb : cnt q 4 ≤ H-4*d₀) :
    let h := d.depth (cnt q 5)
    (d.s*E-e)*layers (d.B-4) (d.w-1) (h-H) + (d.s*E+d.B)*(d.plan q).fullFee <
      d.s*E*layers d.B d.w h + (d.s*E-e-d.B)*(d.plan q).subFee q := by
  obtain ⟨x,δ,hx,hδ,hh₁,hh₂,hh₃,hh₄,hh₅⟩ := trim (cnt_le ..) (cnt_le ..) hc ha hb
  have hh' : 4*d₀+x+δ ≤ H := by omega
  have he' : d.m*target+d.u*cnt q 5 ≤ d.depth (cnt q 5)+d.u*d.μ := by
    unfold depth
    rw [Nat.mul_sub,Nat.add_assoc]
    exact Nat.add_le_add_left (rebate _ _) _
  obtain ⟨hd,h₁,h₂⟩ := hv _ _ _ _ _ _ hl hh (cnt_le ..) hh₁ hh₂ hh₃ hh₄ hh₅ he'
  exact combine hs.2.2.2.1 hE he hs.2.1 (d.sum_bound hs hm hq)
    (d.interior hs hm hq hd hδ hh' h₁) (d.interior hs hm hq hd hδ hh' h₂)
end Plate
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisPrice -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
namespace Plate
variable (d : Plate) {A : I → Frame} {P : Panel} {q : I → ℕ}
  {f : K → Polynomial L} {Γ : Finset K} {E : ℕ}
theorem gap {k : ℕ} (hk : k ≤ d.hi) : k ≤ (d.μ+1)*d.dropped := by
  have hh := Nat.div_add_mod (d.hi + d.μ) (d.μ+1)
  have ht : (d.hi+d.μ) % (d.μ+1) < d.μ+1 := Nat.mod_lt (d.hi+d.μ) (Nat.succ_pos d.μ)
  unfold dropped
  omega
theorem discard (hh : Exact A P q) (hi : Irreducible P) (hu : jdeg P ≤ 4)
    (hv : degreeOf 1 P = 1) (he : degreeOf 3 P + 4 ≤ E)
    (hf : Solves f Γ P) (hk : cnt q 5 ≤ d.hi) :
    (bad₄ d.μ A q f Γ).card ≤ d.dropped*E := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos d.μ)
  rw [← Nat.mul_assoc]
  exact (bad₄_price hh hi hu hv he hf).trans (Nat.mul_le_mul_right E (d.gap hk))
theorem simple (hs : d.Safe) {D : ℕ} (hd : D ≤ d.dropped*E) (hE : 2130706434 ≤ E)
    (hg : GridData A f Γ) (hn : P ≠ 0) (hv : degreeOf 1 P = 0)
    (hu : jdeg P ≤ 2) (he : degreeOf 3 P ≤ E) (hf : Solves f Γ P) :
    D + Γ.card ≤ 299972*E := by
  refine rate hE hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2 hd ?_
  have hn' : 2 ≤ d.jet := by
    have := hs.1
    unfold jet
    omega
  have hw : E ≤ d.s*E + d.w*E :=
    (Nat.le_mul_of_pos_left _ hs.2.2.2.1).trans (Nat.le_add_right ..)
  have hc := hg.values (Subset.refl _) hn hv ((degree0 _).trans hu) he
    (by decide) (by decide) hf
  exact hc.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hn')
    (Nat.mul_le_mul_left _ (Nat.add_le_add hw hn'))) (Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hn' _)) (Nat.add_le_add hw hn')))
theorem retained (hs : d.Safe) (hm : d.Match) (hv' : d.Valid)
    (hq : ∀ i, q i ≤ 5) (hl : d.lo ≤ cnt q 5) (hk : cnt q 5 ≤ d.hi)
    (hE : 2130706434 ≤ E) (he : degreeOf 3 P + 4 ≤ E)
    (hg : GridData A f Γ) (hh : Exact A P q) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) = 3)
    (hf : Solves f Γ P) (ha : cnt q 3+cnt q 5+cnt q 4+cnt q 4 ≤ d₀+3*(ht P-4*d₀))
    (ht : ∀ z ∈ Γ, lost₄ A (f z) (label z) q ≤ d.μ)
    {D : ℕ} (hd : D ≤ d.dropped*E) :
    D + Γ.card ≤ 299972*E := by
  have hs' : degreeOf 3 (tip P) ≤ E :=
    (degreeOf_pderiv_le ..).trans ((degreeOf_pderiv_le ..).trans ((slope_seed P).trans (by omega)))
  by_cases h₁ : Solves f Γ (crown P)
  · exact d.simple hs hd hE hg (crown_ne hb)
      (Nat.eq_zero_of_le_zero ((degree1 _).trans (crown_fixed hu.le).le))
      ((crown_fixed hu.le).le.trans (by decide)) ((degreeOf_pderiv_le ..).trans hs') h₁
  by_cases h₂ : Solves f Γ (tip P)
  · have hn : tip P ≠ 0 := fun hz => crown_ne hb (by rw [crown,hz,map_zero])
    exact d.simple hs hd hE hg hn (tip_low hv.le)
      ((tip_deg P).trans (by omega)) hs' h₂
  unfold Solves at h₁ h₂
  push Not at h₁ h₂
  obtain ⟨z,hz,h₁⟩ := h₁
  obtain ⟨y,hy,h₂⟩ := h₂
  have hc := tip_cap₅ hh hg.injective (hg.degree y hy) h₂ hv.le (hg.hits y hy) (ht y hy)
  have hl' := crown_cap hh hg.injective (hg.degree z hz) h₁ hu.le hv.le
  have hm' := d.budget hs hm hv' hq hl hk hE (show degreeOf 3 P ≤ E by omega)
    (quartic_ht hu) hc ha hl'
  apply rate hE hs.2.2.2.2.2.1 hs.2.2.2.2.2.2.2 hd
  exact hg.reach hi hu hv hh hf (by omega : degreeOf 3 P ≤ E)
    (p := d.plan q) ⟨hs.1,hs.2.2.1⟩ hs.2.2.2.2.2.1
    (fun z hz => gain_floor (hg.hits z hz) (ht z hz) d.B d.w d.m d.u) hm'
theorem price (hs : d.Safe) (hm : d.Match) (hv' : d.Valid)
    (hq : ∀ i, q i ≤ 5) (hl : d.lo ≤ cnt q 5) (hk : cnt q 5 ≤ d.hi)
    (hE : 2130706434 ≤ E) (he : degreeOf 3 P + 4 ≤ E)
    (hg : GridData A f Γ) (hh : Exact A P q) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) = 3)
    (hf : Solves f Γ P) (ha : cnt q 3+cnt q 5+cnt q 4+cnt q 4 ≤ d₀+3*(ht P-4*d₀)) :
    Γ.card ≤ 299972*E := by
  let Δ := Γ.filter fun z => ¬d.μ < lost₄ A (f z) (label z) q
  have hΔ : Δ ⊆ Γ := filter_subset ..
  have ht : ∀ z ∈ Δ, lost₄ A (f z) (label z) q ≤ d.μ :=
    fun _ hz => le_of_not_gt (mem_filter.mp hz).2
  have hc := d.retained hs hm hv' hq hl hk hE he (hg.mono hΔ) hh hi hu hv hb
    (fun z hz => hf z (hΔ hz)) ha ht (d.discard hh hi hu.le hv he hf hk)
  have hsize : (bad₄ d.μ A q f Γ).card + Δ.card = Γ.card := card_filter_add_card_filter_not _
  exact hsize ▸ hc
end Plate
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisNumOne -/
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
def panelOne : Plate := ⟨112,31,83,60,133,8,0,1552,3120,197536,2914,177971,80799,167825,74738,2044,2014,153481⟩
theorem panelOne_safe : panelOne.Safe := by unfold Plate.Safe; decide +kernel
theorem panelOne_match : panelOne.Match := by unfold Plate.Match; decide +kernel
theorem panelOne_valid : panelOne.Valid := by
  simp only [Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelOne]
  intro a b k x δ h hlo hhi ha hc hb hr hx hδ hh
  omega
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisNumTwo -/
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
def panelTwo : Plate := ⟨110,33,81,62,128,8,1552,4593,3213,201586,3003,181687,79995,177878,73995,2073,2042,162847⟩
theorem panelTwo_safe : panelTwo.Safe := by unfold Plate.Safe; decide +kernel
theorem panelTwo_match : panelTwo.Match := by unfold Plate.Match; decide +kernel
theorem panelTwo_valid : panelTwo.Valid := by
  simp only [Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelTwo]
  intro a b k x δ h hlo hhi ha hc hb hr hx hδ hh
  omega
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisNumThree -/
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
def panelThree : Plate := ⟨117,34,85,66,120,24,4593,11571,3535,235060,3315,213010,91034,207691,84487,2259,2226,190978⟩
theorem panelThree_safe : panelThree.Safe := by unfold Plate.Safe; decide +kernel
theorem panelThree_match : panelThree.Match := by unfold Plate.Match; decide +kernel
theorem panelThree_valid : panelThree.Valid := by
  simp only [Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelThree]
  intro a b k x δ h hlo hhi ha hc hb hr hx hδ hh
  omega
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisNumFour -/
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
def panelFour : Plate := ⟨152,39,107,84,86,24,11571,24874,5340,455240,5070,420875,168200,396500,158249,3354,3315,370565⟩
theorem panelFour_safe : panelFour.Safe := by unfold Plate.Safe; decide +kernel
theorem panelFour_match : panelFour.Match := by unfold Plate.Match; decide +kernel
theorem panelFour_valid : panelFour.Valid := by
  simp only [Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelFour]
  intro a b k x δ h hlo hhi ha hc hb hr hx hδ hh
  omega
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisNumFive -/
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
def panelFive : Plate := ⟨164,46,107,103,65,64,24874,48070,6674,619695,6371,577300,189410,592435,178710,3795,3749,557589⟩
theorem panelFive_safe : panelFive.Safe := by unfold Plate.Safe; decide +kernel
theorem panelFive_match : panelFive.Match := by unfold Plate.Match; decide +kernel
theorem panelFive_valid : panelFive.Valid := by
  simp only [Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelFive]
  intro a b k x δ h hlo hhi ha hc hb hr hx hδ hh
  omega
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisNumSix -/
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
def panelSix : Plate := ⟨70,15,41,44,276,64,48070,262144,1016,39200,900,32710,10096,37064,8620,480,465,31615⟩
theorem panelSix_safe : panelSix.Safe := by unfold Plate.Safe; decide +kernel
theorem panelSix_match : panelSix.Match := by unfold Plate.Match; decide +kernel
theorem panelSix_valid : panelSix.Valid := by
  simp only [Plate.Valid,Plate.Budget,Plate.total,Plate.small,sites,d₀,target,panelSix]
  intro a b k x δ h hlo hhi ha hc hb hr hx hδ hh
  omega
end Axis
end Pressure
end Quartz71
end
end

/- QuartzAxisFinish -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
theorem choose {k : ℕ} (hk : k ≤ sites) :
    ∃ d : Plate, d.Safe ∧ d.Match ∧ d.Valid ∧ d.lo ≤ k ∧ k ≤ d.hi := by
  by_cases h0 : k ≤ 1552
  · exact ⟨panelOne,panelOne_safe,panelOne_match,panelOne_valid,
    (show 0 ≤ k by omega),h0⟩
  by_cases h1 : k ≤ 4593
  · exact ⟨panelTwo,panelTwo_safe,panelTwo_match,panelTwo_valid,
    (show 1552 ≤ k by omega),h1⟩
  by_cases h2 : k ≤ 11571
  · exact ⟨panelThree,panelThree_safe,panelThree_match,panelThree_valid,
    (show 4593 ≤ k by omega),h2⟩
  by_cases h3 : k ≤ 24874
  · exact ⟨panelFour,panelFour_safe,panelFour_match,panelFour_valid,
    (show 11571 ≤ k by omega),h3⟩
  by_cases h4 : k ≤ 48070
  · exact ⟨panelFive,panelFive_safe,panelFive_match,panelFive_valid,
    (show 24874 ≤ k by omega),h4⟩
  exact ⟨panelSix,panelSix_safe,panelSix_match,panelSix_valid,
    (show 48070 ≤ k by omega),hk⟩
end Axis
variable {A : I → Frame} {P : Panel} {q : I → ℕ} {f : K → Polynomial L}
  {Γ : Finset K} {E : ℕ}
theorem GridData.ordered (hg : GridData A f Γ) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) = 3)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E)
    (hf : Solves f Γ P) (hq : ∀ i, q i ≤ 5) (hh : Exact A P q)
    (ha : cnt q 3+cnt q 5+cnt q 4+cnt q 4 ≤ d₀+3*(ht P-4*d₀)) :
    Γ.card ≤ 299972*E := by
  obtain ⟨d,hs,hm,hy,hl,hk⟩ := Axis.choose (cnt_le q 5)
  exact d.price hs hm hy hq hl hk hE he hg hh hi hu hv hb hf ha
theorem GridData.nonaffine (hg : GridData A f Γ) (hi : Irreducible P)
    (hu : jdeg P = 4) (hv : degreeOf 1 P = 1) (hb : degreeOf 0 (slope P) = 3)
    (he : degreeOf 3 P + 4 ≤ E) (hE : 2130706434 ≤ E)
    (hf : Solves f Γ P) {a b c : L} (hn : triangle P a b c ≠ 0) :
    Γ.card ≤ 299972*E := by
  obtain ⟨q,hq,hh⟩ := exists_profile₄ A hi hu.le hv
  exact hg.ordered hi hu hv hb he hE hf hq hh (triangle_bound hh hg.injective hu.le hv.le hn)
end Pressure
end Quartz71
end
end

/- QuartzAxisSeven -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
namespace Seven
abbrev Spot (e : ℕ) := Fin 7 × Fin (e+1)
variable {e : ℕ}
section Algebra
variable {R : Type} [CommRing R]
def jets (u v : R) : Fin 7 → R := ![1,u,u^2,v,u*v,u^3,u^4]
def entry (e : ℕ) (u v z : R) (i : Spot e) := z^(i.2 : ℕ) * jets u v i.1
def coef (P : Spot e → R) (z : R) (i : Fin 7) := ∑ k : Fin (e+1), P (i,k) * z^(k:ℕ)
def value7 (P : Spot e → R) (u v z : R) :=
  coef P z 0 + coef P z 1 * u + coef P z 2 * u^2 + coef P z 3 * v + coef P z 4 * (u*v) + coef P z 5 * u^3 + coef P z 6 * u^4
theorem entry_eq (P : Spot e → R) (u v z : R) :
    ∑ i, P i * entry e u v z i = value7 P u v z := by
  rw [Fintype.sum_prod_type]
  have h (i : Fin 7) :
      (∑ k, P (i,k) * entry e u v z (i,k)) = coef P z i * jets u v i := by
    simp only [entry,coef,sum_mul,mul_assoc]
  simp_rw [h]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_six]
  change coef P z 0 * 1 + _ + _ + _ + _ + _ + _ = _
  rw [mul_one]
  rfl
theorem entry_map {S : Type} [CommRing S] (j : R →+* S) (u v z : R) (i : Spot e) :
    j (entry e u v z i) = entry e (j u) (j v) (j z) i := by
  have h (a : Fin 7) : j (jets u v a) = jets (j u) (j v) a := by
    fin_cases a <;> simp [jets]
  rw [entry,entry,map_mul,map_pow,h]
def center (P : Spot e → R) (y : R) (i : Spot e) :=
  ![P (0,i.2) + P (1,i.2)*y + P (2,i.2)*y^2 + P (5,i.2)*y^3 + P (6,i.2)*y^4,
    P (1,i.2) + 2*P (2,i.2)*y + 3*P (5,i.2)*y^2 + 4*P (6,i.2)*y^3, P (2,i.2) + 3*P (5,i.2)*y + 6*P (6,i.2)*y^2,
    P (3,i.2) + P (4,i.2)*y,P (4,i.2),P (5,i.2)+4*P (6,i.2)*y,P (6,i.2)] i.1
theorem center_ne {P : Spot e → R} (hn : P ≠ 0) (y : R) : center P y ≠ 0 := by
  intro hz
  apply hn
  funext i
  obtain ⟨a,k⟩ := i
  have h₆ : P (6,k) = 0 := congrFun hz (6,k)
  have h₅ : P (5,k) + 4*P (6,k)*y = 0 := congrFun hz (5,k)
  simp only [h₆,mul_zero,zero_mul,add_zero] at h₅
  have h₂ : P (2,k) + 3*P (5,k)*y + 6*P (6,k)*y^2 = 0 := congrFun hz (2,k)
  simp only [h₅,h₆,mul_zero,zero_mul,add_zero] at h₂
  have h₄ : P (4,k) = 0 := congrFun hz (4,k)
  have h₁ : P (1,k) + 2*P (2,k)*y + 3*P (5,k)*y^2 + 4*P (6,k)*y^3 = 0 := congrFun hz (1,k)
  have h₃ : P (3,k) + P (4,k)*y = 0 := congrFun hz (3,k)
  simp only [h₂,h₄,h₅,h₆,mul_zero,zero_mul,add_zero] at h₁ h₃
  have h₀ : P (0,k) + P (1,k)*y + P (2,k)*y^2 + P (5,k)*y^3 + P (6,k)*y^4 = 0 := congrFun hz (0,k)
  simp only [h₁,h₂,h₅,h₆,zero_mul,add_zero] at h₀
  fin_cases a
  · exact h₀
  · exact h₁
  · exact h₂
  · exact h₃
  · exact h₄
  · exact h₅
  · exact h₆
theorem center_eq (P : Spot e → R) (y u v z : R) :
    value7 (center P y) (u-y) v z = value7 P u v z := by
  have h₀ : coef (center P y) z 0 = coef P z 0 + coef P z 1*y + coef P z 2*y^2 + coef P z 5*y^3 + coef P z 6*y^4 := by
    simp only [coef,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (0,i) + P (1,i)*y + P (2,i)*y^2 + P (5,i)*y^3 + P (6,i)*y^4) * z^(i:ℕ) = _
    ring
  have h₁ : coef (center P y) z 1 = coef P z 1 + 2*coef P z 2*y + 3*coef P z 5*y^2 + 4*coef P z 6*y^3 := by
    simp only [coef,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (1,i) + 2*P (2,i)*y + 3*P (5,i)*y^2 + 4*P (6,i)*y^3) * z^(i:ℕ) = _
    ring
  have h₃ : coef (center P y) z 3 = coef P z 3 + coef P z 4*y := by
    simp only [coef,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (3,i) + P (4,i)*y) * z^(i:ℕ) = _
    ring
  have h₂ : coef (center P y) z 2 = coef P z 2 + 3*coef P z 5*y + 6*coef P z 6*y^2 := by
    simp only [coef,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (2,i) + 3*P (5,i)*y + 6*P (6,i)*y^2) * z^(i:ℕ) = _
    ring
  have h₅ : coef (center P y) z 5 = coef P z 5 + 4*coef P z 6*y := by
    simp only [coef,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    change (P (5,i) + 4*P (6,i)*y) * z^(i:ℕ) = _
    ring
  have h₆ : coef (center P y) z 6 = coef P z 6 := rfl
  have h₄ : coef (center P y) z 4 = coef P z 4 := rfl
  rw [value7,value7,h₀,h₁,h₂,h₃,h₄,h₅,h₆]
  ring
end Algebra
theorem produce_primitive {κ : Type} (x y : L)
    (f : κ → Polynomial L) (a : κ → L) (P : Spot e → XField)
    (hn : P ≠ 0) (h : ∀ z, value7 P
      (algebraMap (Polynomial L) XField (f z))
      (algebraMap (Polynomial L) XField (f z).derivative) (RatFunc.C (a z)) = 0) :
    ∃ Q : Spot e → Polynomial L, (∃ i, (Q i).eval x ≠ 0) ∧
    ∀ z, value7 Q (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z)) = 0 := by
  let M (z : κ) := entry e (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z))
  let P' := center P (RatFunc.C y)
  have hv (z : κ) : ∑ j, P' j * algebraMap (Polynomial L) XField (M z j) = 0 := by
    simp only [M,P',entry_map,map_sub,RatFunc.algebraMap_C]
    rw [entry_eq,center_eq]
    exact h z
  obtain ⟨Q,hQ,hw⟩ := normalize M x P' (center_ne hn _) hv
  refine ⟨Q,hQ,fun z => ?_⟩
  rw [← entry_eq]
  exact hw z
end Seven
end Sheet
end Quartz71
end
end

/- QuartzCastSeven -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
namespace Seven
def jetsPair : Fin 7 → ℕ × ℕ := ![(0,0),(1,0),(2,0),(0,1),(1,1),(3,0),(4,0)]
def jetsSmall : Finset (ℕ × ℕ) := {(0,0),(1,0),(2,0),(0,1),(1,1),(3,0),(4,0)}
variable {e : ℕ} {H : Law}
theorem jetsSmall_index (hx : jetDegree H ≤ 4) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1) :
    ∀ d ∈ H.support, jetIndex d ∈ jetsSmall := by
  intro d hd
  have h₀ := (jet_index hd).trans hx
  have h₁ := (le_degreeOf_of_mem_support 1 hd).trans hv
  have ht : d 1 = 1 → d 0 ≤ 1 := by
    intro he
    let m := d - Finsupp.single 1 1
    have hh : m + Finsupp.single 1 1 = d := by
      ext j
      by_cases hj : j = 1
      · subst j
        simp [m,he]
      · simp [m,hj]
    have hₘ : m ∈ (pderiv 1 H).support := by
      rw [MvPolynomial.mem_support_iff,coeff_pderiv,hh]
      simpa [m,he] using MvPolynomial.mem_support_iff.mp hd
    have hk := (le_degreeOf_of_mem_support 0 hₘ).trans hl
    simpa [m] using hk
  simp only [jetsSmall,jetIndex,mem_insert,mem_singleton,Prod.mk.injEq]
  omega
theorem jetsSmall_exists (d : ℕ × ℕ) (hd : d ∈ jetsSmall) : ∃ i : Fin 7, jetsPair i = d := by
  simp only [jetsSmall,mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩
  · exact ⟨5,rfl⟩
  · exact ⟨6,rfl⟩
def entries (e : ℕ) (H : Law) (j : Spot e) :=
  (slice H (jetsPair j.1).1 (jetsPair j.1).2).coeff j.2
theorem entries_ne (hn : H ≠ 0) (hm : degreeOf 2 H < p) (he : seedDegree H ≤ e)
    (hx : jetDegree H ≤ 4) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1) : entries e H ≠ 0 := by
  intro hz
  obtain ⟨d,hd⟩ := support_nonempty.mpr hn
  obtain ⟨i,hi⟩ := jetsSmall_exists _ (jetsSmall_index hx hl hv d hd)
  have hh := slice_ne hm hd
  let P := slice H (d 0) (d 1)
  have ht : P.natDegree < e+1 := Nat.lt_succ_of_le ((slice_degree ..).trans he)
  apply Polynomial.leadingCoeff_ne_zero.mpr hh
  have hv' : entries e H (i,⟨P.natDegree,ht⟩) = 0 := congrFun hz _
  simp only [entries,hi,jetIndex] at hv'
  exact hv'
theorem entries_coef (he : seedDegree H ≤ e) (i : Fin 7) (z : K) :
    coef (entries e H) (seed z) i = atom H (jetsPair i).1 (jetsPair i).2 z := by
  rw [atom,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ((slice_degree ..).trans he)),
    ← Fin.sum_univ_eq_sum_range]
  rfl
theorem entries_eval (he : seedDegree H ≤ e) (hx : jetDegree H ≤ 4) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1)
    (u v : XField) (z : K) : value7 (entries e H) u v (seed z) =
    eval ![u,v,seed z,seed (σ z)] H := by
  rw [value7,eval_slices _ (jetsSmall_index hx hl hv)]
  simp only [entries_coef he,jetsSmall,sum_insert (by decide : (0,0) ∉
    ({(1,0),(2,0),(0,1),(1,1),(3,0),(4,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (1,0) ∉ ({(2,0),(0,1),(1,1),(3,0),(4,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (2,0) ∉ ({(0,1),(1,1),(3,0),(4,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (0,1) ∉ ({(1,1),(3,0),(4,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (1,1) ∉ ({(3,0),(4,0)} : Finset (ℕ × ℕ))),
    sum_insert (by decide : (3,0) ∉ ({(4,0)} : Finset (ℕ × ℕ))),sum_singleton]
  change atom H 0 0 z + atom H 1 0 z * u + atom H 2 0 z * u^2 +
    atom H 0 1 z * v + atom H 1 1 z * (u*v) + atom H 3 0 z * u^3 + atom H 4 0 z * u^4 = _
  unfold atom
  ring
theorem entries_apply (he : seedDegree H ≤ e) (hx : jetDegree H ≤ 4) (hl : degreeOf 0 (pderiv 1 H) ≤ 1) (hv : degreeOf 1 H ≤ 1)
    {g : Decoders} {z : K} (hz : eval (point g z) H = 0) :
    value7 (entries e H) (algebraMap (Polynomial L) XField (liftPoly (g z)))
      (algebraMap (Polynomial L) XField (liftPoly (g z)).derivative)
      (RatFunc.C (algebraMap K L z)) = 0 := by
  change value7 (entries e H) _ _ (seed z) = 0
  have hh : (liftPoly (g z)).derivative = liftPoly (g z).derivative := Polynomial.derivative_map ..
  rw [entries_eval he hx hl hv,hh]
  exact hz
end Seven
end Sheet
end Quartz71
end
end

/- QuartzRelay -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
structure Relay (e : ℕ) where
  base : Station 2 3 e
  pair : Wall
  nz : pair.coeff 0 ≠ 0
  band : Band 0 5 (2*e) pair
namespace Relay
variable (A : Relay e)
def covers (f : Polynomial L) (z : L) : Prop :=
  A.base.covers f z ∧ (A.base.slope = false → f.eval A.base.x ≠ A.base.y →
    Polynomial.X^2 ∣ pour (Polynomial.taylor A.base.x f) z A.pair)
def charge (m v j : ℕ) := if A.base.slope then 2*(m-j)
  else m+v-j + 3*((v-j)%2) + 5*((v-j)/2)
def block (m v j : ℕ) : Wall :=
  if A.base.slope then Polynomial.C (A.base.G ^ (m-j))
  else Polynomial.C (offset A.base.y) ^ (m+v-j) *
    Polynomial.C A.base.G ^ ((v-j)%2) * A.pair ^ ((v-j)/2)
theorem block_ne (m v j : ℕ) : (A.block m v j).coeff 0 ≠ 0 := by
  unfold block
  split
  · rw [Polynomial.coeff_C_zero]; exact pow_ne_zero _ A.base.nz
  · simp only [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_mul,
      Polynomial.eval_pow,Polynomial.eval_C]
    have hb : A.pair.eval 0 ≠ 0 := by rw [← Polynomial.coeff_zero_eq_eval_zero]; exact A.nz
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (offset_ne A.base.y))
      (pow_ne_zero _ A.base.nz)) (pow_ne_zero _ hb)
theorem block_band (m v j : ℕ) :
    Band 0 (A.charge m v j) (A.base.power m v j * e) (A.block m v j) := by
  have hd := A.base.dx
  unfold charge block Station.power
  split
  · rename_i ht
    rw [ite_eq_left ht] at hd
    exact Band.C ((degreeOf_pow_le ..).trans
      ((Nat.mul_le_mul_left _ hd).trans_eq (Nat.mul_comm _ _)))
      ((degreeOf_pow_le ..).trans (Nat.mul_le_mul_left _ A.base.dz))
  · rename_i ht
    rw [ite_eq_right ht] at hd
    have hb := (((Band.C (s := 0) (offset_deg₀ A.base.y) (offset_deg₁ A.base.y)).pow
      (m+v-j)).mul ((Band.C hd A.base.dz).pow ((v-j)%2))).mul (A.band.pow ((v-j)/2))
    refine hb.mono (by omega) ?_
    have he := Nat.mod_add_div (v-j) 2
    rw [zero_mul,zero_add, Nat.mul_comm 2 e, Nat.mul_assoc, ← Nat.left_distrib, he, Nat.mul_comm]
def clause (B C D h m v j : ℕ) : Clause (Series B C D h) where
  width := A.base.width B j
  height := C+1
  cols := A.base.width B j - A.charge m v j
  rows := C+1 - A.base.power m v j*e
  factor := (A.block m v j).coeff 0
  ne := A.block_ne m v j
  horizontal := by have := (A.block_band m v j 0).1; omega
  vertical := by have := (A.block_band m v j 0).2; omega
  lhs := row A.base.x A.base.base j
  shape := (A.base.clause B C D h m v j).shape
def bill (B C D h m v : ℕ) :=
  ∑ j : Fin (A.base.orders m v), (A.clause B C D h m v j).cost
end Relay
end Sheet
end Quartz71
end
end

/- QuartzTranslated -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Seven
variable {b : ℕ}
def translated (P : Mat b e) (y : L) : Row :=
  ∑ ij : Fin (b+1) × Fin (e+1),
    MvPolynomial.C (P ij.1 ij.2) * offset y ^ (ij.1:ℕ) * MvPolynomial.X 1 ^ (ij.2:ℕ)
theorem translated_degree (P : Mat b e) (y : L) :
    degreeOf 0 (translated P y) ≤ b ∧ degreeOf 1 (translated P y) ≤ e := by
  have ht (j : Fin 2) (i : Fin (b+1)) (k : Fin (e+1)) :
      degreeOf j (MvPolynomial.C (P i k) * offset y ^ (i:ℕ) * MvPolynomial.X 1 ^ (k:ℕ)) ≤
        (i:ℕ)*degreeOf j (offset y) + (k:ℕ)*degreeOf j (MvPolynomial.X 1 : Row) := by
    refine (degreeOf_mul_le ..).trans (Nat.add_le_add ?_ (degreeOf_pow_le ..))
    refine (degreeOf_mul_le ..).trans ?_
    rw [degreeOf_C,zero_add]
    exact degreeOf_pow_le ..
  constructor
  · refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr ?_)
    rintro ⟨i,k⟩ _
    refine (ht 0 i k).trans ?_
    rw [degreeOf_X_of_ne (by decide),mul_zero,add_zero]
    exact (Nat.mul_le_mul_left _ (offset_deg₀ y)).trans
      (by rw [mul_one]; exact Nat.le_of_lt_succ i.isLt)
  · refine (degreeOf_sum_le ..).trans (Finset.sup_le_iff.mpr ?_)
    rintro ⟨i,k⟩ _
    refine (ht 1 i k).trans ?_
    rw [Nat.eq_zero_of_le_zero (offset_deg₁ y),mul_zero,zero_add,degreeOf_X_self,mul_one]
    exact Nat.le_of_lt_succ k.isLt
theorem translated_ne {P : Mat b e} (hp : P ≠ 0) (y : L) : translated P y ≠ 0 := by
  let T : Row →ₐ[L] Row := bind₁ ![MvPolynomial.X 0 + MvPolynomial.C y, MvPolynomial.X 1]
  have he : T (translated P y) = poly P := by
    have ho : T (offset y) = MvPolynomial.X 0 := by
      simp [T,offset]
    have hx : T (MvPolynomial.X 1) = MvPolynomial.X 1 := by simp [T]
    have hc (a : L) : T (MvPolynomial.C a) = MvPolynomial.C a := bind₁_C_right ..
    rw [translated,poly,map_sum]
    refine sum_congr rfl fun ij _ => ?_
    rw [map_mul,map_mul,hc,map_pow,ho,map_pow,hx,C_mul_X_pow_eq_monomial,
      X_pow_eq_monomial,monomial_mul_monomial,mul_one]
    have eq : Finsupp.single (0 : Fin 2) (ij.1:ℕ) + Finsupp.single 1 (ij.2:ℕ) =
        powers ((ij.1:ℕ),(ij.2:ℕ)) := by
      ext i
      fin_cases i <;> simp
    rw [eq]
  intro hz
  rw [hz,map_zero] at he
  exact poly_ne hp he.symm
theorem translated_fall (P : Mat b e) (y z : L) (u : Polynomial L) :
    fall u z (translated P y) = ∑ i : Fin (b+1),
      Polynomial.C (atZ (P i) z) * (u - Polynomial.C y)^(i:ℕ) := by
  have ho : fall u z (offset y) = u - Polynomial.C y := by
    rw [offset,map_sub,fall,eval₂Hom_X',eval₂Hom_C]
    rfl
  have hx : fall u z (MvPolynomial.X 1) = Polynomial.C z := by
    rw [fall,eval₂Hom_X']
    rfl
  have hc (a : L) : fall u z (MvPolynomial.C a) = Polynomial.C a := eval₂Hom_C ..
  rw [translated,map_sum,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [atZ,map_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul,map_mul,hc,map_pow,ho,map_pow,hx,map_mul,map_pow,mul_right_comm]
theorem translated_eval (P : Mat b e) (y z u : L) :
    eval ![u,z] (translated P y) = form P (u-y) z := by
  rw [translated,map_sum,Fintype.sum_prod_type,form]
  refine sum_congr rfl fun i _ => ?_
  rw [atZ,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  simp only [map_mul,map_pow,offset,map_sub,eval_X,eval_C]
  exact mul_right_comm _ _ _
end Seven
end Sheet
end Quartz71
end
end

/- QuartzLocalSeven -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
namespace Seven
variable {e : ℕ}
def sp (Q : Spot e → Polynomial L) (x : L) (i : Fin 7) : Vec e :=
  fun k => (Q (i,k)).eval x
def spD (Q : Spot e → Polynomial L) (x : L) (i : Fin 7) : Vec e :=
  fun k => (Q (i,k)).derivative.eval x
theorem coef_sp (Q : Spot e → Polynomial L) (x z : L) (i : Fin 7) :
    (coef Q (Polynomial.C z) i).eval x = atZ (sp Q x i) z := by
  rw [coef,Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,atZ,sp]
theorem coef_spD (Q : Spot e → Polynomial L) (x z : L) (i : Fin 7) :
    (coef Q (Polynomial.C z) i).derivative.eval x = atZ (spD Q x i) z := by
  rw [coef,Polynomial.derivative_sum,Polynomial.eval_finsetSum]
  refine sum_congr rfl fun j _ => ?_
  rw [← map_pow,Polynomial.derivative_mul,Polynomial.derivative_C,mul_zero,add_zero,
    Polynomial.eval_mul,Polynomial.eval_C]
  rfl
variable {Q : Spot e → Polynomial L} {f : Polynomial L} {x y z : L}
theorem hit₀ (hh : f.eval x = y)
    (he : value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    form (b := 2) ![sp Q x 0,sp Q x 3,0] (f.derivative.eval x) z = 0 := by
  have ha : (value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).eval x = 0 := by
    rw [he,Polynomial.eval_zero]
  rw [form2,atZ_zero,zero_mul,add_zero]
  simpa only [value7,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_C,hh,sub_self,mul_zero,zero_mul,add_zero,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 4 ≠ 0),
    coef_sp] using ha
theorem hit₁ (hh : f.eval x = y) (hd : sp Q x 3 = 0)
    (he : value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    form (b := 2) ![spD Q x 0,sp Q x 1 + spD Q x 3,sp Q x 4] (f.derivative.eval x) z = 0 := by
  have ha : (value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).derivative.eval x = 0 := by
    rw [he,map_zero,Polynomial.eval_zero]
  rw [form2,atZ_add]
  simp only [value7,show ∀ a : Polynomial L, a^4 = a^3 * a from fun a => pow_succ a 3,
    show ∀ a : Polynomial L, a^3 = a^2 * a from fun a => pow_succ a 2,pow_two,map_add,Polynomial.derivative_mul,map_sub,Polynomial.derivative_C,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,
    hh,sub_self,sub_zero,mul_zero,zero_mul,add_zero,zero_add,coef_spD,coef_sp,hd,atZ_zero] at ha
  linear_combination ha
def core (Q : Spot e → Polynomial L) (x z u : L) : L :=
  atZ (sp Q x 1) z + atZ (sp Q x 2) z*u + atZ (sp Q x 5) z*u^2 + atZ (sp Q x 6) z*u^3
def tangentCore (Q : Spot e → Polynomial L) (x z u : L) : L :=
  atZ (sp Q x 2) z + 2*atZ (sp Q x 5) z*u + 3*atZ (sp Q x 6) z*u^2
def drift (Q : Spot e → Polynomial L) (x z u : L) : L :=
  atZ (spD Q x 1) z + atZ (spD Q x 2) z*u + atZ (spD Q x 5) z*u^2 + atZ (spD Q x 6) z*u^3
def incl (Q : Spot e → Polynomial L) (x z u : L) : L :=
  atZ (spD Q x 3) z + atZ (spD Q x 4) z*u
theorem miss₀ (hh : f.eval x ≠ y) (ha : sp Q x 0 = 0) (hd : sp Q x 3 = 0)
    (hr : sp Q x 4 = 0)
    (he : value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    core Q x z (f.eval x-y) = 0 := by
  have hv : (value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).eval x = 0 := by
    rw [he,Polynomial.eval_zero]
  simp only [value7,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_pow,
    Polynomial.eval_C,coef_sp,ha,hd,hr,atZ_zero,zero_mul,zero_add,add_zero] at hv
  apply mul_left_cancel₀ (sub_ne_zero.mpr hh)
  rw [mul_zero]
  unfold core
  linear_combination hv
theorem miss₁ (hh : f.eval x ≠ y) (ha : sp Q x 0 = 0) (hd : sp Q x 3 = 0)
    (hr : sp Q x 4 = 0) (ha' : spD Q x 0 = 0)
    (he : value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    (incl Q x z (f.eval x-y) + (f.eval x-y) * tangentCore Q x z (f.eval x-y)) *
      f.derivative.eval x + (f.eval x-y)*drift Q x z (f.eval x-y) = 0 := by
  have h₀ := miss₀ hh ha hd hr he
  have h₁ : (value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z)).derivative.eval x = 0 := by
    rw [he,map_zero,Polynomial.eval_zero]
  simp only [value7,show ∀ a : Polynomial L, a^4 = a^3 * a from fun a => pow_succ a 3,
    show ∀ a : Polynomial L, a^3 = a^2 * a from fun a => pow_succ a 2,pow_two,map_add,
    Polynomial.derivative_mul,map_sub,Polynomial.derivative_C,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,sub_zero,mul_zero,
    zero_mul,add_zero,zero_add,coef_spD,coef_sp,ha',hd,hr,atZ_zero] at h₁
  unfold core at h₀
  unfold incl tangentCore drift
  linear_combination h₁ - f.derivative.eval x * h₀
end Seven
end Sheet
end Quartz71
end
end

/- QuartzDim -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Seven
variable (Q : Spot e → Polynomial L) (x y z : L)
def residual : Mat 3 e := ![sp Q x 1,sp Q x 2,sp Q x 5,sp Q x 6]
def reduced : Mat 2 e := ![sp Q x 2,sp Q x 5,sp Q x 6]
def trim : Mat 2 e :=
  ![0 - (3:L) • sp Q x 1,0 - (2:L) • sp Q x 2,0 - sp Q x 5]
def direction : Mat 2 e :=
  ![spD Q x 3 - (3:L) • sp Q x 1,spD Q x 4 - (2:L) • sp Q x 2,0 - sp Q x 5]
def increment : Mat 3 e := ![spD Q x 1,spD Q x 2,spD Q x 5,spD Q x 6]
theorem form3 (a b c d : Vec e) (u : L) :
    form (b := 3) ![a,b,c,d] u z = atZ a z + atZ b z*u + atZ c z*u^2 + atZ d z*u^3 := by
  rw [form,Fin.sum_univ_four]
  change atZ a z * u^0 + atZ b z*u^1 + atZ c z*u^2 + atZ d z*u^3 = _
  rw [pow_zero,mul_one,pow_one]
theorem residual_form (u : L) : form (residual Q x) u z = core Q x z u :=
  form3 z _ _ _ _ _
theorem increment_form (u : L) : form (increment Q x) u z = drift Q x z u :=
  form3 z _ _ _ _ _
theorem direction_form (u : L) :
    form (direction Q x) u z = incl Q x z u + u*tangentCore Q x z u - 3*core Q x z u := by
  rw [direction,form2,atZ_sub,atZ_sub,atZ_sub,atZ_zero,atZ_smul,atZ_smul]
  unfold incl tangentCore core
  ring
theorem trim_form (u : L) :
    form (trim Q x) u z = u*tangentCore Q x z u - 3*core Q x z u := by
  rw [trim,form2,atZ_sub,atZ_sub,atZ_sub,atZ_zero,atZ_smul,atZ_smul]
  unfold tangentCore core
  ring
theorem direction_ne (hne : sp Q x 1 ≠ 0) (he : sp Q x 1 + spD Q x 3 = 0) :
    direction Q x ≠ 0 := by
  have hc : (4 : L) ≠ 0 := by
    change ((4 : ℕ) : L) ≠ 0
    rw [Ne,CharP.cast_eq_zero_iff L K1.p]
    decide
  intro hz
  have hh : spD Q x 3 - (3:L) • sp Q x 1 = 0 := congrFun hz 0
  apply hne
  funext i
  have h₀ : sp Q x 1 i + spD Q x 3 i = 0 := congrFun he i
  have h₁ : spD Q x 3 i - 3 * sp Q x 1 i = 0 := congrFun hh i
  exact (mul_eq_zero.mp (show (4:L) * sp Q x 1 i = 0 by linear_combination h₀ - h₁)).resolve_left hc
theorem derivative_form (u : Polynomial L) :
    (fall u z (translated (residual Q x) y)).derivative.eval 0 =
      u.derivative.eval 0 * tangentCore Q x z (u.eval 0-y) := by
  rw [translated_fall,Fin.sum_univ_four]
  change (Polynomial.C (atZ (sp Q x 1) z) * (u - Polynomial.C y)^0 +
    Polynomial.C (atZ (sp Q x 2) z) * (u - Polynomial.C y)^1 +
    Polynomial.C (atZ (sp Q x 5) z) * (u - Polynomial.C y)^2 +
    Polynomial.C (atZ (sp Q x 6) z) * (u - Polynomial.C y)^3).derivative.eval 0 = _
  simp only [pow_zero,pow_one,pow_succ _ 2,pow_two,mul_one,map_add,Polynomial.derivative_mul,
    map_sub,Polynomial.derivative_C,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_sub,
    Polynomial.eval_C,sub_zero,mul_zero,zero_mul,add_zero,zero_add]
  unfold tangentCore
  ring
end Seven
end Sheet
end Quartz71
end
end

/- QuartzRemainder -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
variable {B C D h m v e : ℕ}
namespace Seven
variable (Q : Spot e → Polynomial L) (x y z : L)
def second : Wall :=
  Polynomial.C (translated (direction Q x) y * translated (residual Q x) y)
  + Polynomial.X * Polynomial.C (translated (increment Q x) y * translated (trim Q x) y)
theorem second_band : Band 0 5 (2*e) (second Q x y) := by
  have h₁ := translated_degree (direction Q x) y
  have h₂ := translated_degree (residual Q x) y
  have h₃ := translated_degree (increment Q x) y
  have h₄ := translated_degree (trim Q x) y
  have hx : Band 0 0 0 Polynomial.X := by
    intro j
    rw [Polynomial.coeff_X]
    split <;> simp
  have hh (R S : Row) (a b : ℕ) (hr : degreeOf 0 R ≤ a ∧ degreeOf 1 R ≤ e)
      (hs : degreeOf 0 S ≤ b ∧ degreeOf 1 S ≤ e) (hab : a+b = 5) :
      Band 0 5 (2*e) (Polynomial.C (R*S)) :=
    Band.C ((degreeOf_mul_le ..).trans ((Nat.add_le_add hr.1 hs.1).trans_eq hab))
      ((degreeOf_mul_le ..).trans ((Nat.add_le_add hr.2 hs.2).trans_eq (two_mul e).symm))
  exact (hh _ _ _ _ h₁ h₂ rfl).add ((hx.mul (hh _ _ _ _ h₃ h₄ rfl)).mono
    (by omega) (by omega))
theorem second_ne (hne : sp Q x 1 ≠ 0) (he : sp Q x 1 + spD Q x 3 = 0) :
    (second Q x y).coeff 0 ≠ 0 := by
  have hr : residual Q x ≠ 0 := fun hz => hne (congrFun hz 0)
  rw [second,Polynomial.coeff_add,Polynomial.coeff_C_zero,Polynomial.coeff_X_mul_zero,add_zero]
  exact mul_ne_zero (translated_ne (direction_ne Q x hne he) y) (translated_ne hr y)
theorem double_root {p : Polynomial L} (h₀ : p.eval 0 = 0)
    (h₁ : p.derivative.eval 0 = 0) : Polynomial.X^2 ∣ p := by
  rw [Polynomial.X_pow_dvd_iff]
  intro j hj
  interval_cases j
  · exact (Polynomial.coeff_zero_eq_eval_zero _).trans h₀
  · simpa using (Polynomial.taylor_coeff_one 0 p).trans h₁
theorem second_equations (u : Polynomial L)
    (hc : core Q x z (u.eval 0-y) = 0)
    (hd : (incl Q x z (u.eval 0-y) + (u.eval 0-y) * tangentCore Q x z (u.eval 0-y)) *
      u.derivative.eval 0 + (u.eval 0-y)*drift Q x z (u.eval 0-y) = 0) :
    Polynomial.X^2 ∣ pour u z (second Q x y) := by
  rw [second,map_add,map_mul (pour u z),pour_X,pour_C,pour_C,map_mul (fall u z),map_mul (fall u z)]
  apply double_root
  · rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X,
      fall_base _ _ (translated (residual Q x) y),translated_eval,residual_form,hc,
      mul_zero,zero_mul,zero_add]
  · simp only [map_add,Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,
      Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,zero_mul,add_zero,
      fall_base,translated_eval,residual_form,hc,mul_zero,zero_add,derivative_form,
      direction_form,increment_form,trim_form,sub_zero]
    linear_combination tangentCore Q x z (u.eval 0-y) * hd
theorem second_miss {f : Polynomial L} (hh : f.eval x ≠ y) (ha : sp Q x 0 = 0)
    (hd : sp Q x 3 = 0) (hr : sp Q x 4 = 0) (ha' : spD Q x 0 = 0)
    (he : value7 Q (f - Polynomial.C y) f.derivative (Polynomial.C z) = 0) :
    Polynomial.X^2 ∣ pour (Polynomial.taylor x f) z (second Q x y) := by
  apply second_equations
  · rw [taylor_0]
    exact miss₀ hh ha hd hr he
  · have he' : (Polynomial.taylor x f).derivative.eval 0 = f.derivative.eval x := by
      rw [←Polynomial.taylor_coeff_one,←Polynomial.taylor_coeff_one]
      simp
    rw [taylor_0,he']
    exact miss₁ hh ha hd hr ha' he
end Seven
end Sheet
end Quartz71
end
end

/- QuartzChooseSeven -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial Finset Module
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Sheet
namespace Seven
variable {e : ℕ} {κ : Type}
def Allowed (f : κ → Polynomial L) (a : κ → L) (x y : L) (e : ℕ) : Prop :=
  ∃ A : Relay e, A.base.x = x ∧ A.base.y = y ∧ ∀ z, A.covers (f z) (a z)
variable {f : κ → Polynomial L} {a : κ → L} {x y : L}
theorem of_slope {P : Mat 2 e} (hn : P ≠ 0)
    (hh : ∀ z, (f z).eval x = y → form P ((f z).derivative.eval x) (a z) = 0) :
    Allowed f a x y e := by
  refine ⟨⟨⟨x,y,true,poly P,poly_ne hn,(poly_deg P).1,(poly_deg P).2⟩,1,
    by simp,?_⟩,rfl,rfl,?_⟩
  · intro j
    rw [Polynomial.coeff_one]
    split <;> simp
  · intro z
    refine ⟨?_,fun he => by contradiction⟩
    intro hz
    change eval ![(f z).derivative.eval x,a z] (poly P) = 0
    rw [poly_eval]
    exact hh z hz
theorem of_value {P : Mat 2 e} (hn : P ≠ 0)
    (hh : ∀ z, (f z).eval x ≠ y → form P ((f z).eval x-y) (a z) = 0) :
    Allowed f a x y e := by
  let G := translated P y
  have hb : Band 0 2 e (Polynomial.C G) :=
    Band.C (translated_degree P y).1 (translated_degree P y).2
  have hn' : G ≠ 0 := translated_ne hn y
  have hd₀ : degreeOf 0 G ≤ 3 := (translated_degree P y).1.trans (by decide)
  refine ⟨⟨⟨x,y,false,G,hn',hd₀,(translated_degree P y).2⟩,(Polynomial.C G)^2,?_,
    (hb.pow 2).mono (by decide) (by omega)⟩,rfl,rfl,?_⟩
  · rw [←map_pow,Polynomial.coeff_C_zero]
    exact pow_ne_zero _ hn'
  · intro z
    have he (hz : (f z).eval x ≠ y) : eval ![(f z).eval x,a z] G = 0 := by
      unfold G
      rw [translated_eval]
      exact hh z hz
    refine ⟨he,?_⟩
    intro _ hz
    change Polynomial.X^2 ∣ pour (Polynomial.taylor x (f z)) (a z) ((Polynomial.C G)^2)
    rw [map_pow,pour_C]
    exact pow_dvd_pow_of_dvd (fall_dvd (by rw [taylor_0]; exact he hz)) _
theorem allowed_of_primitive {Q : Spot e → Polynomial L}
    (hn : ∃ i, (Q i).eval x ≠ 0)
    (hq : ∀ z, value7 Q (f z - Polynomial.C y) (f z).derivative (Polynomial.C (a z)) = 0) :
    Allowed f a x y e := by
  by_contra hall
  have h₀ : (![sp Q x 0,sp Q x 3,0] : Mat 2 e) = 0 := by
    by_contra hn'
    exact hall (of_slope hn' fun z hz => hit₀ hz (hq z))
  have ha : sp Q x 0 = 0 := congrFun h₀ 0
  have hd : sp Q x 3 = 0 := congrFun h₀ 1
  have h₁ : (![spD Q x 0,sp Q x 1 + spD Q x 3,sp Q x 4] : Mat 2 e) = 0 := by
    by_contra hn'
    exact hall (of_slope hn' fun z hz => hit₁ hz hd (hq z))
  have hr : sp Q x 4 = 0 := congrFun h₁ 2
  have ha' : spD Q x 0 = 0 := congrFun h₁ 0
  have hb : sp Q x 1 + spD Q x 3 = 0 := congrFun h₁ 1
  by_cases hne : sp Q x 1 = 0
  · have hn' : reduced Q x ≠ 0 := by
      intro he
      have h₂ : sp Q x 2 = 0 := congrFun he 0
      have h₅ : sp Q x 5 = 0 := congrFun he 1
      have h₆ : sp Q x 6 = 0 := congrFun he 2
      obtain ⟨⟨i,j⟩,hh⟩ := hn
      apply hh
      fin_cases i
      · exact congrFun ha j
      · exact congrFun hne j
      · exact congrFun h₂ j
      · exact congrFun hd j
      · exact congrFun hr j
      · exact congrFun h₅ j
      · exact congrFun h₆ j
    apply hall
    apply of_value hn'
    intro z hz
    have h₀ := miss₀ hz ha hd hr (hq z)
    rw [core,hne,atZ_zero] at h₀
    rw [reduced,form2]
    apply mul_left_cancel₀ (sub_ne_zero.mpr hz)
    rw [mul_zero]
    linear_combination h₀
  · apply hall
    have hn' : residual Q x ≠ 0 := fun he => hne (congrFun he 0)
    refine ⟨⟨⟨x,y,false,translated (residual Q x) y,translated_ne hn' y,
      (translated_degree _ _).1,(translated_degree _ _).2⟩,second Q x y,
      second_ne Q x y hne hb,second_band Q x y⟩,rfl,rfl,?_⟩
    intro z
    refine ⟨?_,fun _ hz => second_miss Q x y (a z) hz ha hd hr ha' (hq z)⟩
    intro hz
    change eval ![(f z).eval x,a z] (translated (residual Q x) y) = 0
    rw [translated_eval,residual_form]
    exact miss₀ hz ha hd hr (hq z)
theorem allowed_of_value7 {P : Spot e → XField} (hn : P ≠ 0)
    (hp : ∀ z, value7 P (algebraMap (Polynomial L) XField (f z))
      (algebraMap (Polynomial L) XField (f z).derivative) (RatFunc.C (a z)) = 0)
    (x y : L) : Allowed f a x y e := by
  obtain ⟨Q,hu,hw⟩ := produce_primitive x y f a P hn hp
  exact allowed_of_primitive hu hw
end Seven
end Sheet
end Quartz71
end
end
