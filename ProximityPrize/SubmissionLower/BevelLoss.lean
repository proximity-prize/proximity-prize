import ProximityPrize.SubmissionLower.BevelGridThree
set_option linter.all false
set_option Elab.async false
section
-- ListGraph02
-- Scalar list estimates adapted from the Koala 71.00, 71.01 and 71.08 proofs.
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

section

namespace Aster71

structure ListRate where
  lo : ℕ
  hi : ℕ
  x : ℕ
  c : ℕ
  surface : ℕ
  graph : ℕ
  alpha : ℕ
  beta : ℕ
  cross : ℕ

namespace ListRate

def wt (r : ListRate) (d : ℕ) := r.x*r.x + 2*r.x - d*d

def Good (r : ListRate) : Prop :=
    r.lo ≤ r.hi ∧ r.hi ≤ 18286 ∧
    31008 ≤ r.x ∧ r.x ≤ 36798 ∧
    95000 ≤ r.c ∧ r.c+2 ≤ 116000 ∧
    49584 ≤ r.surface ∧ 64000 ≤ r.graph ∧ r.c ≤ r.cross ∧
    18286 < r.alpha ∧ r.alpha < r.beta ∧ 2*r.beta < 262144 ∧ r.alpha+10 < 65534 ∧
    r.alpha + r.beta + 2 = r.c ∧
    r.alpha*r.alpha+2*r.alpha+10 ≤ r.c*(r.alpha-18286)+r.lo*r.lo ∧
    r.beta*r.beta+2*r.beta+10 ≤ r.c*(r.beta-18286)+r.lo*r.lo ∧
    65532+r.hi ≤ r.cross ∧ r.cross ≤ 262144 ∧
    (r.cross=262144 ∨ (r.hi ≤ 13500 ∧ r.cross=178324+(65532+r.hi))) ∧
    (r.alpha+r.hi+2)*r.cross ≤ r.c*(65532+r.hi) ∧
    r.wt r.lo < r.surface*(r.x-18286) ∧
    r.wt r.lo + 1600010 ≤ r.graph*(r.x-18286) ∧
    (r.c+1)*r.surface+116000 < 7500000000 ∧
    (r.c+1)*r.graph*(max 64000 r.surface) ≤ 521100000000000 ∧
    (r.x+r.hi+2)*1000000 + r.wt r.lo ≤ 51000000000 ∧
    r.wt r.lo + 21000000 ≤ (r.x-18286)*(r.surface+1190) ∧
    (r.c+1)*(r.surface+1190) ≤ 89000^2 ∧ r.surface ≤ 74786

instance (r : ListRate) : Decidable r.Good := by unfold Good; infer_instance

def chain : ℕ → List ListRate → Bool
  | l, [] => decide (18286 < l)
  | l, r :: rs => decide (r.lo = l ∧ r.Good) && chain (r.hi+1) rs

theorem from_chain {d l : ℕ} {rs : List ListRate}
    (h : chain l rs = true) (h₁ : l ≤ d) (h₂ : d ≤ 18286) :
    ∃ r : ListRate, r.Good ∧ r.lo ≤ d ∧ d ≤ r.hi := by
  induction rs generalizing l with
  | nil =>
    simp [chain] at h
    omega
  | cons r rs ih =>
    rw [chain, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hl,hr⟩,ht⟩
    by_cases h' : d ≤ r.hi
    · exact ⟨r,hr,hl.symm ▸ h₁,h'⟩
    · exact ih ht (by omega)

private def table : List ListRate := [
  ⟨0,2422,36573,97270,73148,73236,24415,72853,246278⟩,
  ⟨2423,3072,36410,98132,72826,72914,24190,73940,246928⟩,
  ⟨3073,3469,36352,98667,72628,72717,24056,74609,247325⟩,
  ⟨3470,3756,36239,99059,72484,72573,23961,75096,247612⟩,
  ⟨3757,3986,36224,99375,72368,72458,23886,75487,247842⟩,
  ⟨3987,4184,36132,99649,72269,72358,23822,75825,248040⟩,
  ⟨4185,4363,36096,99899,72178,72268,23765,76132,248219⟩,
  ⟨4364,4533,36043,100136,72092,72182,23711,76423,248389⟩,
  ⟨4534,4702,36001,100374,72007,72097,23658,76714,248558⟩,
  ⟨4703,4876,35968,100620,71918,72009,23604,77014,248732⟩,
  ⟨4877,5062,35924,100884,71824,71915,23547,77335,248918⟩,
  ⟨5063,5268,35895,101177,71721,71810,23484,77691,249124⟩,
  ⟨5269,5503,35840,101513,71604,71689,23413,78098,249359⟩,
  ⟨5504,5783,35760,101918,71464,71544,23330,78586,249639⟩,
  ⟨5784,6135,35678,102429,71288,71363,23227,79200,249991⟩,
  ⟨6136,6604,35553,103117,71054,71121,23093,80022,250460⟩,
  ⟨6605,7274,35375,104114,70718,70773,22908,81204,251130⟩,
  ⟨7275,8333,35105,105721,70188,70225,22630,83089,252189⟩,
  ⟨8334,10059,34606,108337,69226,69228,22191,86144,253915⟩,
  ⟨10060,12323,33611,111442,67297,67222,21543,89897,256179⟩,
  ⟨12324,14960,31795,115997,63960,64000,20655,95340,262144⟩,
  ⟨14961,16666,31008,115997,58449,64000,19704,96291,262144⟩,
  ⟨16667,17918,31008,115997,54208,64000,19006,96989,262144⟩,
  ⟨17919,18286,31008,114922,50804,64000,18457,96463,262144⟩]

private theorem table_ok : chain 0 table = true := by decide +kernel

theorem exists_good {d : ℕ} (hd : d ≤ 18286) :
    ∃ r : ListRate, r.Good ∧ r.lo ≤ d ∧ d ≤ r.hi :=
  from_chain table_ok (Nat.zero_le d) hd

structure Valid (r : ListRate) (d : ℕ) : Prop where
  good : r.Good
  left : r.lo ≤ d
  right : d ≤ r.hi

theorem valid {d : ℕ} (hd : d ≤ 18286) : ∃ r : ListRate, r.Valid d := by
  obtain ⟨r,hr,h₁,h₂⟩ := exists_good hd
  exact ⟨r,hr,h₁,h₂⟩

namespace Valid

variable {r : ListRate} {d : ℕ} (h : r.Valid d)

include h in
theorem bounds :
    d ≤ 18286 ∧ 31008 ≤ r.x ∧ r.x ≤ 36798 ∧
    95000 ≤ r.c ∧ r.c+1 ≤ 116000 ∧ 49584 ≤ r.surface ∧ 64000 ≤ r.graph ∧
    18286 < r.alpha ∧ r.alpha < r.beta ∧ 2*r.beta < 262144 ∧ r.alpha+10 < 65534 ∧
    r.alpha + r.beta + 2 = r.c := by
  obtain ⟨_,hd,hx,hx',hc,hc',hs,hg,_,ha,hb,hb',ha',he,_⟩ := h.good
  exact ⟨h.right.trans hd,hx,hx',hc,by omega,hs,hg,ha,hb,hb',ha',he⟩

include h in
theorem charges :
    r.wt d < r.surface*(r.x-18286) ∧
    r.wt d + 1600010 ≤ r.graph*(r.x-18286) ∧
    (r.c+1)*r.surface+116000 < 7500000000 ∧
    (r.c+1)*r.graph*(max 64000 r.surface) ≤ 521100000000000 ∧
    (r.x+d+2)*1000000 + r.wt d ≤ 51000000000 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h1,h2,h3,h4,h5,_⟩ := h.good
  have hw : r.wt d ≤ r.wt r.lo :=
    Nat.sub_le_sub_left (Nat.mul_le_mul h.left h.left) _
  have hr : r.x + d + 2 ≤ r.x + r.hi + 2 :=
    Nat.add_le_add_right (Nat.add_le_add_left h.right _) _
  exact ⟨lt_of_le_of_lt hw h1,(Nat.add_le_add_right hw _).trans h2,h3,h4,
    (Nat.add_le_add (Nat.mul_le_mul_right 1000000 hr) hw).trans h5⟩

include h in
theorem determinant {y : ℕ} (ha : r.alpha ≤ y) (hb : y ≤ r.beta) :
    y*y + 2*y + 10 ≤ r.c*(y-18286) + d*d := by
  obtain ⟨_,_,_,_,_,_,_,_,_,ha',_,_,_,he,h1,_⟩ := h.good
  have h2 := Nat.mul_le_mul h.left h.left
  have h4 : r.c*18286 + r.c*(y-18286) = r.c*y := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
  have h5 : r.c*18286 + r.c*(r.alpha-18286) = r.c*r.alpha := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
  have h6 : y*y + r.alpha*r.beta ≤ y*r.alpha + y*r.beta := by
    have hm := Nat.mul_le_mul_left (r.beta-y) ha
    rw [Nat.sub_mul,Nat.sub_mul] at hm
    have h₁ := Nat.mul_le_mul_right r.alpha hb
    have h₂ := Nat.mul_le_mul_right y hb
    rw [mul_comm r.beta r.alpha] at h₁ hm
    rw [mul_comm r.beta y] at h₂ hm
    omega
  have h7 : r.c*y = y*r.alpha+y*r.beta+2*y := by rw [← he]; ring
  have h8 : r.c*r.alpha = r.alpha*r.alpha + r.alpha*r.beta + 2*r.alpha := by rw [← he]; ring
  omega

end Valid
end ListRate
end Aster71
end

section

noncomputable section

namespace Aster71.ListRate

private theorem interpolate_price {m c H h u t μ : ℝ}
    (hm : 0 < m) (hc : 0 ≤ c) (hcm : c ≤ m) (hh : h ≤ H)
    (hμ : h ≤ m*μ) (hprice : (u+H-t)*m ≤ c*H) :
    u+h-t ≤ c*μ := by
  apply le_of_mul_le_mul_right _ hm
  have h1 := mul_le_mul_of_nonneg_left hμ hc
  have h2 := mul_nonneg (sub_nonneg.mpr hcm) (sub_nonneg.mpr hh)
  linarith only [h1,h2,hprice]

namespace Valid

variable {r : ListRate} {d : ℕ} (h : r.Valid d)

include h in

theorem adjusted_cross {n μ u δ : ℝ}
    (hu : u ≤ 65534+d) (hn : n ≤ 262144) (hμ : 0 ≤ μ) (hle : μ ≤ 1)
    (hδ : 0 ≤ δ) (hfloor : u-2 ≤ n*μ)
    (hbulk : d ≤ 13500 → μ ≤ 1/3 → n*(1-μ) ≤ 178324+4*δ) :
    u-2 ≤ (r.cross:ℝ)*(μ+δ/120000) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hcr,_⟩ := h.good
  rcases hcr with hfull | ⟨hsmall,hcross⟩
  · rw [hfull,Nat.cast_ofNat]
    linarith only [hfloor,mul_le_mul_of_nonneg_right hn hμ,hδ]
  have hc : (r.cross:ℝ) = 178324+(65532+r.hi:ℝ) := by exact_mod_cast hcross
  have hl : (243438:ℝ) ≤ r.cross := by
    linarith only [hc,Nat.cast_nonneg (α:=ℝ) r.hi]
  have ha : u-2 ≤ 65532+(r.hi:ℝ) := by
    have hd : (d:ℝ) ≤ r.hi := by exact_mod_cast h.right
    linarith only [hu,hd]
  have hx := mul_le_mul_of_nonneg_right hl hδ
  rcases le_or_gt μ (1/3) with hm|hm
  · have hb := hbulk (h.right.trans hsmall) hm
    have h₁ := mul_le_mul_of_nonneg_right hfloor (sub_nonneg.mpr hle)
    have h₂ := mul_le_mul_of_nonneg_right hb hμ
    have h₃ := mul_le_mul_of_nonneg_right ha hμ
    have h₄ := mul_le_mul_of_nonneg_right hm hδ
    have h₅ := congrArg (fun v : ℝ => v*μ) hc
    linarith only [h₁,h₂,h₃,h₄,h₅,hx,hδ]
  · have hh : (r.hi:ℝ) ≤ 13500 := by exact_mod_cast hsmall
    linarith only [ha,hh,hm,hx,hδ,mul_le_mul_of_nonneg_right hl hμ]

include h in
theorem miss {μ h' : ℝ}
    (hmax : h' ≤ 65534 + d) (hbound : h'-2 ≤ r.cross*μ) :
    (r.alpha : ℝ) + h' - 65532 ≤ r.c*μ := by
  obtain ⟨_,_,_,_,_,_,_,_,hcm,_,_,_,_,_,_,_,hh,_,hcr,hp,_⟩ := h.good
  have hm : (0 : ℝ) < r.cross := by exact_mod_cast (show 0 < r.cross by omega)
  have hm' : (65532 : ℝ)+r.hi ≤ r.cross := by exact_mod_cast hh
  have hh' : h'-2 ≤ (65532 : ℝ)+r.hi := by
    have h' : (d : ℝ) ≤ r.hi := by exact_mod_cast h.right
    linarith only [h',hmax]
  have hp' : ((r.alpha : ℝ)+r.hi+2)*r.cross ≤ (r.c : ℝ)*(65532+r.hi) := by
    exact_mod_cast hp
  have hfinal := interpolate_price (u := (r.alpha : ℝ)) (t := 65530) (c := (r.c : ℝ))
    hm (by positivity) (by exact_mod_cast hcm) hh' hbound (by linarith only [hp'])
  linarith only [hfinal]

include h in
theorem impossible {μ u s : ℝ}
    (hs : s ≤ r.alpha) (hu : u ≤ 65534+d) (hcross : u-2 ≤ (r.cross:ℝ)*μ)
    (hminor : (r.c : ℝ)*(s-18286+(r.beta-s)*μ) ≤
      s*s - (d:ℝ)*d + 2*s + (r.beta-s)*(s+u-65533)) : False := by
  obtain ⟨_,_,_,_,_,_,_,ha,hb,_,_,he⟩ := h.bounds
  have hA : (r.alpha:ℝ) ≤ r.beta := by exact_mod_cast hb.le
  have he' : (r.alpha:ℝ)+r.beta+2 = r.c := by exact_mod_cast he
  have hdet := h.determinant (le_refl _) hb.le
  have hl : (r.alpha:ℝ)*r.alpha + 2*r.alpha+10 ≤
      (r.c:ℝ)*((r.alpha-18286:ℕ):ℝ) + (d:ℝ)*d := by exact_mod_cast hdet
  rw [Nat.cast_sub ha.le,Nat.cast_ofNat] at hl
  have h1 := mul_le_mul_of_nonneg_left (h.miss hu hcross)
    (sub_nonneg.mpr (hs.trans hA))
  have h2 := congrArg (fun x : ℝ => x*(s-r.alpha)) he'
  linarith only [hminor,hl,h1,h2,hs,hA]

end Valid
end Aster71.ListRate
end
end

noncomputable section
namespace Aster71
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

structure ListDistribution (f : ListFamily) where
  support : Finset K
  inside : support ⊆ f.labels
  weight : K → ℝ
  pos : ∀ z ∈ support, 0 ≤ weight z
  total : ∑ z ∈ support, weight z = 1
  atom : ∀ z ∈ support, 262144 * weight z ≤ 5

namespace ListDistribution

variable {f : ListFamily} (p : ListDistribution f) {s : Finset I}

def hit (i : I) := ∑ z ∈ p.support, if i ∈ f.hits z then p.weight z else 0

theorem hit_nonneg (i : I) : 0 ≤ p.hit i := by
  apply sum_nonneg
  intro z hz
  exact ite_nonneg (p.pos z hz) le_rfl

theorem hit_le (i : I) : p.hit i ≤ 1 := by
  rw [← p.total]
  apply sum_le_sum
  intro z hz
  split_ifs
  · exact le_rfl
  · exact p.pos z hz

theorem sum_hit (s : Finset I) :
    ∑ i ∈ s, p.hit i =
      ∑ z ∈ p.support, p.weight z * ((s ∩ f.hits z).card : ℝ) := by
  unfold hit
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [← sum_filter, show s.filter (fun i => i ∈ f.hits z) = s ∩ f.hits z by
    ext i; simp, sum_const, nsmul_eq_mul, mul_comm]

theorem except (v : K → ℕ) (a : ℕ) (z : K)
    (hd : v z ≤ 262144)
    (hs : ∀ y ∈ p.support, y ≠ z → v y ≤ a) :
    ∑ y ∈ p.support, p.weight y * (v y : ℝ) ≤ a + 5 := by
  calc
    _ ≤ ∑ y ∈ p.support, (p.weight y * (a:ℝ) + if y = z then 5 else 0) := by
      apply sum_le_sum
      intro y hy
      by_cases he : y = z
      · subst y
        rw [ite_eq_left rfl]
        have hd' : (v z : ℝ) ≤ 262144 := by exact_mod_cast hd
        have hz := mul_le_mul_of_nonneg_left hd' (p.pos z hy)
        have hn := mul_nonneg (p.pos z hy) (Nat.cast_nonneg (α := ℝ) a)
        linarith only [p.atom z hy, hz, hn]
      · rw [ite_eq_right he, add_zero]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs y hy he) (p.pos y hy)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, p.total, one_mul, sum_ite_eq']
      split_ifs <;> linarith

theorem hit_cap (b : f.Basis) (hd : b.d ≤ 13500) {i : I}
    (hmin : ∀ j ∈ s, p.hit i ≤ p.hit j) (hi : 1-p.hit i ≤ 1/3)
    (z : K) (hz : z ∈ p.support) :
    (s ∩ f.hits z).card ≤ 178324 + 4*b.saving z := by
  have hs : ∑ j ∈ s ∩ f.hits z, p.hit j ≤ 131081 := by
    rw [p.sum_hit]
    have hh := p.except (fun y => ((s ∩ f.hits z) ∩ f.hits y).card) 131076 z
      (by rw [← IRSProfile.card_index]; exact card_le_univ _) (by
        intro y hy hne
        have hd := f.pair_hits (p.inside hz) (p.inside hy) hne.symm
        rw [inter_assoc]
        exact (card_le_card (inter_subset_right (s₁ := s))).trans (hd.trans (by decide)))
    exact hh.trans_eq (by norm_num)
  have hf : ∀ j ∈ s ∩ f.hits z, (2:ℝ)/3 ≤ p.hit j := by
    intro j hj
    exact le_trans (by linarith only [hi]) (hmin j (mem_inter.mp hj).1)
  have hconst := (sum_le_sum hf).trans hs
  rw [sum_const,nsmul_eq_mul] at hconst
  have hu : (s ∩ f.hits z).card ≤ 196630 := by
    exact_mod_cast (show ((s ∩ f.hits z).card:ℝ) ≤ 196630 by linarith only [hconst])
  have ht : (s ∩ f.hits z).card ≤ (f.hits z).card := card_le_card inter_subset_right
  unfold ListFamily.Basis.saving
  omega

def credit (b : f.Basis) := ∑ z ∈ p.support, p.weight z * (b.saving z:ℝ)

theorem bulk (b : f.Basis) (hd : b.d ≤ 13500) {i : I}
    (hmin : ∀ j ∈ s, p.hit i ≤ p.hit j) (hi : 1-p.hit i ≤ 1/3) :
    (s.card:ℝ)*(1-(1-p.hit i)) ≤ 178324+4*p.credit b := by
  rw [sub_sub_cancel]
  have h := sum_le_sum hmin
  rw [sum_const,nsmul_eq_mul,p.sum_hit] at h
  refine h.trans ?_
  calc
    _ ≤ ∑ z ∈ p.support, (p.weight z * 178324 + 4*(p.weight z * (b.saving z:ℝ))) := by
      apply sum_le_sum
      intro z hz
      have hc : ((s ∩ f.hits z).card:ℝ) ≤ 178324 + 4*(b.saving z:ℝ) := by
        exact_mod_cast p.hit_cap b hd hmin hi z hz
      exact (mul_le_mul_of_nonneg_left hc (p.pos z hz)).trans_eq (by ring)
    _ = _ := by rw [sum_add_distrib, ← sum_mul, ← mul_sum, p.total, one_mul]; rfl

theorem except_restricted (v : K → ℕ) (a : ℕ) (z : K)
    (hd : v z ≤ a + 83820)
    (hs : ∀ y ∈ p.support, y ≠ z → v y ≤ a) :
    ∑ y ∈ p.support, p.weight y * (v y : ℝ) ≤ a + 2 := by
  calc
    _ ≤ ∑ y ∈ p.support, (p.weight y * (a:ℝ) + if y = z then 2 else 0) := by
      apply sum_le_sum
      intro y hy
      by_cases he : y = z
      · subst y
        rw [ite_eq_left rfl]
        have hd' : (v z : ℝ) ≤ (a:ℝ) + 83820 := by exact_mod_cast hd
        have hz := mul_le_mul_of_nonneg_left hd' (p.pos z hy)
        linarith only [p.atom z hy, hz]
      · rw [ite_eq_right he, add_zero]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hs y hy he) (p.pos y hy)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_mul, p.total, one_mul, sum_ite_eq']
      split_ifs <;> linarith

theorem reduced (b : Duo P1.node f.r s 131076) (hsz : s.card ≤ b.a + 83820) :
    ∑ i ∈ s, p.hit i ≤ (b.a : ℝ)+2 := by
  let v (y : K) := (s ∩ f.hits y).card
  rw [p.sum_hit]
  have singled : ∃ z : K, ∀ y, y ∈ p.support → y ≠ z → b.P ≠ f.g y*b.Q := by
    by_cases he : ∃ z ∈ p.support, b.P = f.g z*b.Q
    · obtain ⟨z,hz,hp⟩ := he
      refine ⟨z,fun y hy hne H => ?_⟩
      have hq : b.Q ≠ 0 := by
        intro h
        apply b.det_ne
        simp [hp,h]
      exact f.distinct (p.inside hy) (p.inside hz) hne
        (mul_right_cancel₀ hq (H.symm.trans hp))
    · exact ⟨0,fun y hy _ hp => he ⟨y,hy,hp⟩⟩
  obtain ⟨z,hz⟩ := singled
  apply p.except_restricted v b.a z
  · exact (card_le_card (inter_subset_left (s₁ := s) (s₂ := f.hits z))).trans hsz
  intro y hy hne
  have ht : v y ≤ (b.P-f.g y*b.Q).natDegree := by
    apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero
      (sub_ne_zero.mpr (hz y hy hne)) P1.node.injective.injOn
    intro i hi
    obtain ⟨hi,hj⟩ := mem_inter.mp hi
    rw [eval_sub, eval_mul, f.mem_hits.mp hj, b.left i hi, sub_self]
  apply ht.trans
  apply (natDegree_sub_le ..).trans
  refine max_le b.fitL.num ?_
  rcases b.fitL.den with hq|hq
  · simp [hq]
  apply natDegree_mul_le.trans
  have := f.degree (p.inside hy)
  omega

theorem find_site (b : Duo P1.node f.r s 131076) (hs : s.Nonempty)
    (hsz : s.card ≤ b.a + 83820) :
    ∃ i ∈ s, 0 ≤ 1-p.hit i ∧
      (s.card:ℝ)-b.a-2 ≤ s.card*(1-p.hit i) ∧ (∀ j ∈ s, p.hit i ≤ p.hit j) := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image s p.hit hs
  refine ⟨i,hi,sub_nonneg.mpr (p.hit_le i),?_,hmin⟩
  · have hx := (sum_le_sum hmin).trans (p.reduced b hsz)
    rw [sum_const,nsmul_eq_mul] at hx
    linarith only [hx]

theorem sum_base (i : I) (x y : ℝ) :
    ∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then x else y) =
      x+(y-x)*(1-p.hit i) := by
  calc
    _ = ∑ z ∈ p.support, (p.weight z * y + (x-y)*
        (if i ∈ f.hits z then p.weight z else 0)) := by
      apply sum_congr rfl
      intro z _
      split_ifs <;> ring
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, ← mul_sum, p.total]
      unfold hit
      ring

theorem minor_false (b : f.Basis) {r : ListRate} (hr : r.Valid b.d)
    (g : Duo P1.node f.r s 131076) (hs : s.Nonempty) {x₀ A : ℕ}
    (hx₁ : b.d ≤ x₀) (hx₂ : x₀ ≤ r.alpha)
    (ha : A + g.a + 65534 ≤ x₀ + s.card)
    (hm : ∀ i ∈ s, (r.c : ℝ) *
        ∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then ((x₀-b.heightDiscount z:ℕ):ℝ)
          else ((r.beta-b.heightDiscount z:ℕ):ℝ)) ≤
       ((x₀*x₀ - b.d*b.d + 2*x₀ + (r.beta-x₀)*(A+1) : ℕ) : ℝ)) : False := by
  have bound := b.restrict_bound P1.node.injective g (subset_univ _)
  have hsize : s.card ≤ 65534+b.d+g.a := by
    have := b.leftSize
    have := b.rightSize
    have := g.sum
    omega
  have hsz : s.card ≤ g.a + 83820 := by have := b.range; omega
  obtain ⟨i,hi,hμ,hfloor,hmin⟩ := p.find_site g hs hsz
  have hu : (s.card : ℝ)-g.a ≤ 65534 + b.d := by
    rw [sub_le_iff_le_add]
    exact_mod_cast hsize
  have hn : (s.card : ℝ) ≤ 262144 := by
    exact_mod_cast (show s.card ≤ 262144 by rw [← IRSProfile.card_index]; exact card_le_univ _)
  have hδ : 0 ≤ p.credit b :=
    sum_nonneg (fun z hz => mul_nonneg (p.pos z hz) (Nat.cast_nonneg _))
  have hcross := hr.adjusted_cross hu hn hμ
    (by linarith only [p.hit_nonneg i]) hδ hfloor (fun hd => p.bulk b hd hmin)
  apply hr.impossible (s := (x₀:ℝ)) (by exact_mod_cast hx₂) hu hcross
  obtain ⟨_,_,_,_,hwidth,_,_,hα,hβ,_,_,he⟩ := hr.bounds
  have hbx : x₀ ≤ r.beta := hx₂.trans hβ.le
  have hbx' : (x₀:ℝ) ≤ r.beta := by exact_mod_cast hbx
  have hA : (A:ℝ)+g.a+65534 ≤ x₀+(s.card:ℝ) := by exact_mod_cast ha
  have hA' := mul_le_mul_of_nonneg_left
    (show (A:ℝ)+1 ≤ x₀+((s.card : ℝ)-g.a)-65533 by linarith only [hA])
    (sub_nonneg.mpr hbx')
  have hc := hm i hi
  have hupper : (r.beta:ℝ) ≤ 120000 := by
    exact_mod_cast (show r.beta ≤ 120000 by omega)
  have hgap : (r.beta:ℝ)-x₀ ≤ 120000 := by
    linarith only [hupper,Nat.cast_nonneg (α:=ℝ) x₀]
  have hgain : (x₀:ℝ)-18286+(r.beta-x₀)*(1-p.hit i+p.credit b/120000) ≤
      ∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then ((x₀-b.heightDiscount z:ℕ):ℝ)
          else ((r.beta-b.heightDiscount z:ℕ):ℝ)) := by
    calc
      _ ≤ (x₀:ℝ)-18286+(r.beta-x₀)*(1-p.hit i)+p.credit b := by
        linarith only [mul_le_mul_of_nonneg_right hgap hδ]
      _ = (∑ z ∈ p.support, p.weight z * (if i ∈ f.hits z then (x₀:ℝ)-18286
          else (r.beta:ℝ)-18286))+p.credit b := by rw [p.sum_base]; ring
      _ ≤ _ := by
        unfold credit
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro z hz
        rw [← mul_add]
        apply mul_le_mul_of_nonneg_left _ (p.pos z hz)
        have hbase (w : ℕ) : (w:ℝ)-18286+b.saving z ≤ ((w-b.heightDiscount z:ℕ):ℝ) := by
          have h : w + b.saving z ≤ w-b.heightDiscount z+18286 := by
            unfold ListFamily.Basis.heightDiscount
            have hh : b.saving z ≤ 18286 := (min_le_left ..).trans (Nat.sub_le ..)
            omega
          have h' := (Nat.cast_le (α:=ℝ)).mpr h
          rw [Nat.cast_add,Nat.cast_add,Nat.cast_ofNat] at h'
          linarith only [h']
        split_ifs <;> exact hbase _
  have hw := (mul_le_mul_of_nonneg_left hgain (Nat.cast_nonneg (α:=ℝ) r.c)).trans hc
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub (Nat.mul_le_mul hx₁ hx₁)] at hw
  push_cast at hw
  rw [Nat.cast_sub hbx] at hw
  linarith only [hw, hA']

end ListDistribution
end Aster71
end

section

noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {f : ListFamily} {b : f.Basis}
  {ι : K →+* E} {u : E} {ρ : E →+* F} {v : F}
  {D : MvPolynomial σ E} {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {V W : Polynomial F} {n t y x : ℕ}

namespace ListGeneric
variable (h : ListGeneric b ι u φ ρ D P Q V W v n)

include h in
theorem proper_mix (p : Primitive V W b.d x t) (ht : 0 < t) :
    (b.shift ι u).mixQ ρ p.A p.B ≠ 0 := by
  let d := b.shift ι u
  exact p.mix_nonzero d ρ v h.fresh ht h.left h.right

end ListGeneric
end Aster71
end
end

section

noncomputable section
namespace Aster71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical

variable {E F σ : Type} [Field E] [Field F] {f : ListFamily} {b : f.Basis}
  {ι : K →+* E} {u : E} {ρ : E →+* F} {v : F}
  {D : MvPolynomial σ E} {P Q : Polynomial (MvPolynomial σ E)}
  {φ : MvPolynomial σ E →+* F} {V W : Polynomial F} {n t y x : ℕ}

theorem size_bound_list {k : ℕ} (hk : k=262144) (hx : x ≤ 65534) :
    196610+x < k+131076 := by omega

theorem price_bound_list {s : Finset I} {a t : ℕ} (h : t+a+sᶜ.card=196610+x) :
    t+a+65534 ≤ x+s.card := by
  have hs := card_add_card_compl s
  rw [IRSProfile.card_index] at hs
  omega

namespace ListGeneric
variable (h : ListGeneric b ι u φ ρ D P Q V W v n)

include h in
theorem residual (p : Primitive V W b.d x t) (ht : 0 < t) (hx : x ≤ 65534) :
    ∃ (s : Finset I) (g : Duo P1.node f.r s 131076) (A : ℕ),
      s.Nonempty ∧ A+g.a+65534 ≤ x+s.card ∧
      Nonempty ((b.shift ι u).Residual (g.shift ι u) ρ p.A p.B A) := by
  let d := b.shift ι u
  have hq := h.proper_mix p ht
  have ha : d.a + p.A.natDegree ≤ 196610+x := by
    change b.a + p.A.natDegree ≤ _
    have := b.leftSize
    have := p.capA
    omega
  have hb : d.b + p.B.natDegree ≤ 196610+x := by
    change b.b + p.B.natDegree ≤ _
    have := b.rightSize
    have := p.capB
    omega
  have hn := size_bound_list (k:=Fintype.card I) IRSProfile.card_index hx
  obtain ⟨s,g,A,hs,hA,hG⟩ := d.retain (n:=196610+x) ha hb hq hn
  exact ⟨s,g,A,hs,price_bound_list hA,hG⟩

end ListGeneric
end Aster71
end
end
end
