import ProximityPrize.SubmissionLower.BevelHalt
import ProximityPrize.SubmissionLower.EdgeTrial
import ProximityPrize.SubmissionLower.Slateord9_14
import ProximityPrize.SubmissionLower.OrdinaryGrid
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section

namespace Aster71.Swell
open Deck Gauge Pool Finset Module MvPolynomial Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests Clipped Bevel
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

section EdgeSelect
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {a b c d e i j k l m n p q r s t u v w : ℕ}
  {f g h : Polynomial Φ} {x y z : Φ}
  {μ τ κ : ℚ} {φ : MvPolynomial Coord E →ₐ[E] Φ} {H : MvPolynomial Coord E}
  {family : Family} {J : K → Coord → E} {I₀ : Finset K}
  {B₁ : Box Coord} {u₁ : ℕ}
  {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]

theorem bounds_edge (hp : edgeCore b u₁) :
    2≤b ∧ b≤39 ∧ 5≤u₁ ∧ u₁≤12 ∧
    0<vertical u₁ ∧ vertical u₁<horizontal b u₁ ∧
    b-1≤horizontal b u₁ ∧ u₁-3+1≤vertical u₁ ∧ horizontal b u₁≤76 ∧
    (u₁≠5 → 2*(b-1)≤horizontal b u₁ ∧ 2*(u₁-3)+1≤vertical u₁ ∧ 7≤vertical u₁) := by
  rcases hp with ⟨rfl, rfl|rfl⟩ <;> decide

theorem price_le_edge (hp : edgeCore b u₁) (a w : ℕ) :
    price b u₁ a w ≤ 1000000*(bill b u₁ a w:ℚ) := by
  have he := gross_identity (bounds_edge hp).2.2.2.2.2.1.le a w
  have hh : (gross b u₁ a w:ℚ) ≤ 36000000*(bill b u₁ a w:ℚ) := by
    exact_mod_cast (show gross b u₁ a w ≤ 36000000*bill b u₁ a w by unfold bill;omega)
  linarith only [he,hh]

private theorem wideCore_clear_edge (hp : edgeCore b u₁) :
    13700000000000*(vertical u₁)^2*b ≤ 1000000*(cash b u₁+18) := by
  rcases hp with ⟨rfl, rfl|rfl⟩ <;> decide

theorem tile_rates_edge (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hp : edgeCore b u₁) (hx : Tile B₁ (horizontal b u₁) (vertical u₁))
    (ht₀ : 1 < I₀.card) (ht : 13700000000000*(vertical u₁)^2*b < I₀.card) (hr : ShortEq k₀ H)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0) :
    B₁.Scene H I₀ J (fun _ => 1) (((rate b u₁:ℚ)^2)/(6:ℚ)^2) (117532/(6:ℚ)) := by
  obtain ⟨_,hb,_,_,_,hv,hs,_,hw,hg⟩ := bounds_edge hp
  have hu : u₁ ≠ 5 := by rcases hp with ⟨rfl,_⟩; decide
  obtain ⟨h₃,h₄,h₅⟩ := hg hu
  have hm := h.model hx.toRoom
  have h₁ : ∀ z∈I₀,H∈thick (J z) 1 := fun z hz => by
    rw [thick_one,aeval_eq_eval];exact h.vanishes z hz
  have h₂ : 0<∑ _z∈I₀,(1:ℕ) := by simpa using card_pos.mpr h.nonempty
  have hB : Band B₁ H b u₁ (horizontal b u₁) (vertical u₁) 6 :=
    ⟨hm,h.active,h.small,hx.speed,by decide,by decide,h₃,h₄⟩
  have hj := g.jets.sub h.inside (le_refl 3)
  rw [g.base_eq] at hj
  rw [rate,ite_eq_right hu]
  exact hB.scene g.rates (by decide) hj h₁ h₂ (by positivity)
    (hB.poleFresh g.rates g.properties hj ht₀ ht hr h.vanishes he hb h₅ hv.le hw)

theorem regular_edge (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : edgeCore b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (horizontal b u₁) (vertical u₁) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((rate b u₁:ℚ)^2) (117532/6) := by
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht' : 1000000*(cash b u₁+18) < (clearSet H J I₀).card := by
    exact_mod_cast (clear_price h g hn hx).1
  have ht := (wideCore_clear_edge hp).trans_lt ht'
  have ht₀ : 1 < (clearSet H J I₀).card := by
    have h₀ := (clear_price h g hn hx).2.1
    omega
  have hh := h.restrict hs (card_pos.mp (Nat.zero_lt_of_lt ht))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  obtain ⟨_,_,_,_,hv,hs',_⟩ := bounds_edge hp
  obtain ⟨B,hB⟩ := tile hv hs'
  have hT := tile_rates_edge hh g hp hB ht₀ ht hr he
  obtain ⟨v,hv⟩ := has_setting (A₀:=((rate b u₁:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩

theorem Slash.toll_edge (hp : edgeCore b u) (hl : l<18000000) (hμ : 0<μ) (hk : k<τ)
    (hh : Slash (cash b u) (both b u a w l) (drift b u l) k μ τ) :
    Deck.shared l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
      1000000*((cash b u:ℚ)+18) := by
  let x : ℚ := ⌈τ⌉₊
  let D := μ*τ*(τ-k)
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hD : 0<D := mul_pos (mul_pos hμ hτ) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*price b u a w ≤ 1000000*(both b u a w l:ℚ) := by
    unfold both; push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le_edge hp a w) (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*price b u (b-1) (u-2) ≤ 1000000*x*(drift b u l:ℚ) := by
    unfold drift billRate; push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le_edge hp (b-1) (u-2)) (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤18000000 := by exact_mod_cast hl.le
  have hx' : x ≤ τ+1 := (Nat.ceil_lt_add_one hτ.le).le
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' (by norm_num : (0:ℚ)≤1000000)) (Nat.cast_nonneg (drift b u l))
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(both b u a w l:ℚ)+1000000*(τ+1)*(drift b u l:ℚ))/(τ*τ) =
      1000000*(((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ) := by
    field_simp <;> ring
  rw [he,mul_div_assoc]
  change ((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

theorem SlashF.toll_edge (hp : edgeCore b u) (hl : l<18000000) (hμ : 0<μ) (hk₀ : 0<k) (hk : k<τ)
    (hh : SlashF (cash b u) (both b u a w l) (drift b u l) k μ τ) :
    Deck.sharpened l k μ τ (price b u a w) (price b u (b-1) (u-2)) ≤
      1000000*((cash b u:ℚ)+18) := by
  let x : ℚ := ⌈τ⌉₊
  let D := μ*Gauge.shiftWidth μ τ k*(τ-k)
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hD : 0<D := mul_pos (mul_pos hμ (Gauge.shiftWidth_pos μ hτ (by exact_mod_cast hk₀ : (0:ℚ)<k))) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*price b u a w ≤ 1000000*(both b u a w l:ℚ) := by
    unfold both; push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le_edge hp a w) (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*price b u (b-1) (u-2) ≤ 1000000*x*(drift b u l:ℚ) := by
    unfold drift billRate; push_cast
    linarith only [mul_le_mul_of_nonneg_left (price_le_edge hp (b-1) (u-2)) (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤18000000 := by exact_mod_cast hl.le
  have hx' : x ≤ τ+1 := (Nat.ceil_lt_add_one hτ.le).le
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' (by norm_num : (0:ℚ)≤1000000)) (Nat.cast_nonneg (drift b u l))
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(both b u a w l:ℚ)+1000000*(τ+1)*(drift b u l:ℚ))/(τ*τ) =
      1000000*(((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ) := by
    field_simp <;> ring
  rw [he,mul_div_assoc]
  change ((both b u a w l:ℚ)+drift b u l)/(τ*τ)+(drift b u l:ℚ)/τ+(both b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

theorem select_edge (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : edgeCore b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular_edge hh g hn hx hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    have hne : u₁ ≠ 5 := by rcases hp with ⟨rfl,_⟩; decide
    rw [radius, if_neg hne]
    exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds_edge hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectBF_edge (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : edgeCore b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < sharpened l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular_edge hh g hn hx hp hr hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    have hne : u₁ ≠ 5 := by rcases hp with ⟨rfl,_⟩; decide
    rw [radius, if_neg hne]
    exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds_edge hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectB_edge (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hp : edgeCore b u₁) (hr : ShortEq k₀ H)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Basics b u₁ a w l e)
    (hs : Mixed b u₁ a w l e (Banner.width H) n r)
    (hd : d≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47253*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll_edge hp page.bound hμ hk).not_gt
      (select_edge hh g hn page.floor hp hr hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47253:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll_edge hp page.bound hμ hk₀ hk).not_gt
      (selectBF_edge hh g hn page.floor hp hr hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47253:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
end EdgeSelect

section EdgeHalt
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k}
  {a b c d e h i j l m n p q r s t u v w : ℕ} {μ : I → ℕ}
  {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ} {y : Polynomial Φ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam

theorem Trace.further_edge (τ : Trace ρ fam D S)
    (hu : Raw.index H ≤ 12)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hφ : principal φ (toE H))
    (ha : Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
    (hy : y ∈ towerSpace φ (grid ρ) (word ρ fam) (fun i => m-e*μ i) H D
      (S.swap l) l a w (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a) r)
    (hz : z ∈ clearSet (toE H) jets (hits fam jets H))
    (h₁ : 47253*j+D.natDegree*i≤r) (h₂ : hazard (Raw.index H)*j≤e) :
    y ∈ Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1) := by
  obtain ⟨hz',hr⟩ := mem_filter.mp hz
  obtain ⟨hl,hv⟩ := mem_filter.mp hz'
  rw [pderiv_map] at hr
  obtain ⟨J,δ,hc,ctx⟩ := τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
  have hε : hazard (Raw.index H)=1 ∧ Raw.index H≤5 ∨ hazard (Raw.index H)=2 := by
    unfold hazard; split <;> omega
  have hzero : φ (toE H)=0 := (hφ _).mpr dvd_rfl
  have hne := mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
  by_cases hh8 : Raw.index H ≤ 8
  · exact ctx.triangle hne hzero hh8 hε τ.nonzero
      (dvd_mul_left ..) (fun i _ => τ.sites i) τ.clean (τ.residue z hl)
      (τ.cost_eq ha hc a) h₁ h₂ hy
  rw [hazard,if_neg (by omega : Raw.index H ≠ 5)] at h₂
  exact ctx.triangle_four hne hzero hu τ.nonzero
    (dvd_mul_left ..) (fun i _ => τ.sites i) τ.clean (τ.residue z hl)
    (τ.cost_eq ha hc a) h₁ h₂ hy

theorem Trace.haltB_edge (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hr : Rich fam jets R H (income H.totalDegree (Raw.index H)))
    (hecore : edgeCore H.totalDegree (Raw.index H))
    (hp : PlanB H.totalDegree (Raw.index H)) : False := by
  have hu : Raw.index H ≤ 12 := by rcases hecore with ⟨hu,_⟩; omega
  have hhigh : slice H.totalDegree (Raw.index H) (251+H.totalDegree) (109+Raw.index H) <
      income H.totalDegree (Raw.index H) := by
    rcases hecore with ⟨hu', hb'|hb'⟩ <;> rw [hu', hb'] <;> decide +kernel
  let d := 131071+D.natDegree
  have hd : d≤132078 := (Nat.add_le_add_left τ.short 131071).trans (by decide)
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178324 := by
    by_contra! he
    exact hhigh.not_ge (Inlet.tall_cost hr g he.le hd τ.fits).le
  obtain ⟨a,w,l,d₀,c,p,hfund⟩ := hp
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ := Bevel.choose_funds hfund
    τ.short (altitude_degree d hr.prime.ne_zero) hL H rfl rfl
  have hfw : start (Raw.index H) ≤ Banner.width (toE H) := by
    rcases hecore with ⟨hu', _⟩
    rw [hu']
    exact Plane.partial_width hr.full.derivative
  have hq := (Banner.width_bound (toE H)).trans hr.full.index.le
  obtain ⟨r,hr',hs⟩ := p.supply _ hfw hq
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hr.full.prime
  choose μ hμ using fun i => precision_exists hr.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hr.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr'
  obtain ⟨table⟩ := g.table
  exact rejectB_edge hr.full table hr.large hecore (hr.toAtom.short g.seed) hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further_edge hu hμ hφ hallow hy hz h₁ h₂)

-- begin ordinary ext_12_27
private def ns_ext_12_27 : List Swell.Node := [⟨10,5650252⟩,⟨20,5655095⟩,⟨30,5659944⟩,⟨41,5665283⟩,⟨51,5670141⟩,⟨61,5675004⟩,⟨71,5679872⟩,⟨82,5685232⟩,⟨92,5690110⟩,⟨102,5694993⟩,⟨112,5699880⟩,⟨123,5705262⟩,⟨133,5710159⟩,⟨143,5715061⟩,⟨154,5715061⟩,⟨155,5715061⟩,⟨1176,5809347⟩,⟨2198,6080352⟩,⟨3219,6510237⟩,⟨4241,7337921⟩,⟨5262,8230164⟩,⟨6284,9162730⟩,⟨7305,10119412⟩,⟨8327,11093719⟩,⟨9348,12078650⟩,⟨10370,13072880⟩,⟨11391,14072305⟩,⟨12413,15077402⟩,⟨13434,16085155⟩,⟨14456,17096778⟩,⟨15477,18109726⟩,⟨16499,19125557⟩,⟨17520,20141953⟩,⟨18542,21160649⟩,⟨19563,22179447⟩,⟨20585,23200178⟩,⟨21606,24220712⟩,⟨22628,25242940⟩,⟨23649,26264770⟩,⟨24671,27288130⟩,⟨25692,28310953⟩,⟨26714,29335189⟩,⟨27735,30358787⟩,⟨28757,31383715⟩,⟨29778,32407933⟩,⟨30800,33433417⟩]
private theorem card_ext_12_27 : Swell.Card 27 12 38000 15400 75000 275 138192268413504193970 := by
  have hp : Swell.pageMix 27 12 38000 15400 75000 275 0 5645413 ns_ext_12_27=true := by decide +kernel
  refine Swell.plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cov_ext_12_27_0_s0 : Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 138192268413504193970 3538917 4328683 0 12 :=
  Bevel.agree (xs:=[⟨34881,328,3730609,92378740244514538,0⟩,⟨34904,322,3813579,93350553273586634,0⟩,⟨35054,322,3896549,94339000716356106,0⟩,⟨35118,318,3981759,95345779365881923,0⟩,⟨35156,313,4067519,96363876587461680,0⟩,⟨35237,310,4153658,97389389931116072,0⟩,⟨35317,307,4240897,98423147759412462,0⟩,⟨35395,304,4328682,99470492916418610,0⟩]) (by decide +kernel)
private theorem cov_ext_12_27_0_s1 : Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 138192268413504193970 4328683 4417622 0 12 :=
  Bevel.agree (xs:=[⟨35673,309,4417621,100524364369614077,0⟩]) (by decide +kernel)
private theorem cov_ext_12_27_0 : Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 138192268413504193970 3538917 4417622 0 12 :=
  (cov_ext_12_27_0_s0.join cov_ext_12_27_0_s1)
private theorem cov_ext_12_27_8 : Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 138192268413504193970 4417622 5154713 0 12 :=
  Bevel.agree (xs:=[⟨35701,304,4507152,101580625453421429,0⟩,⟨35698,298,4597214,102652241647518222,0⟩,⟨35904,300,4688333,103726261847981901,0⟩,⟨36059,300,4780010,104820049922025873,0⟩,⟨36105,296,4872336,105915150938116724,0⟩,⟨36261,296,4966013,107031214051683489,0⟩,⟨36303,292,5060013,108141859327485830,0⟩,⟨36458,292,5154712,109266958715289402,0⟩]) (by decide +kernel)
private theorem cov_ext_12_27_16 : Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 138192268413504193970 5154713 5931492 0 12 :=
  Bevel.agree (xs:=[⟨36496,288,5250123,110393237766079160,0⟩,⟨36652,288,5346420,111542996780453382,0⟩,⟨36687,284,5443657,112692850706525829,0⟩,⟨36561,275,5541224,113873545750273086,0⟩,⟨36712,275,5638791,115017997558316861,0⟩,⟨36863,275,5736358,116170460828101705,0⟩,⟨37014,275,5833924,117327640916796974,0⟩,⟨37165,275,5931491,118489497096444181,0⟩]) (by decide +kernel)
private theorem cov_ext_12_27_24 : Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 138192268413504193970 5931492 6595722 0 12 :=
  Bevel.agree (xs:=[⟨37316,275,6029058,119655987469342239,0⟩,⟨37467,275,6126625,120827068968047457,0⟩,⟨37618,275,6224192,122005134898145452,0⟩,⟨37769,275,6321758,123191735247526984,0⟩,⟨37920,275,6419325,124382826449899013,0⟩,⟨38071,275,6516892,125578360359035491,0⟩,⟨38193,275,6595721,126547499488775381,0⟩]) (by decide +kernel)
private theorem cov_ext_12_27_32_s0 : Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 138192268413504193970 6595722 6871622 0 12 :=
  Bevel.agree (xs:=[⟨38254,275,6635135,127033136210774357,0⟩,⟨38315,275,6674550,127519479877269734,0⟩,⟨38376,275,6713964,128006527076963272,0⟩,⟨38437,275,6753378,128494274365674448,0⟩,⟨38498,275,6792793,128984845220864124,0⟩,⟨38559,275,6832207,129476692549059439,0⟩,⟨38589,275,6851914,129718840215484369,0⟩,⟨38620,275,6871621,129969235866272211,0⟩]) (by decide +kernel)
private theorem cov_ext_12_27_32_s1 : Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 138192268413504193970 6871622 6885191 0 12 :=
  Bevel.agree (xs:=[⟨38641,275,6885190,130138960352302920,0⟩]) (by decide +kernel)
private theorem cov_ext_12_27_32 : Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 138192268413504193970 6595722 6885191 0 12 :=
  (cov_ext_12_27_32_s0.join cov_ext_12_27_32_s1)
private theorem cov_ext_12_27_40 : Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 138192268413504193970 6885191 6954637 0 12 :=
  Bevel.agree (xs:=[⟨38662,275,6898759,130308766749137686,0⟩,⟨38683,275,6912328,130478654908149034,0⟩,⟨38704,275,6925897,130648624680223289,0⟩,⟨38714,275,6932682,130729591308407424,0⟩,⟨38725,275,6939466,130818675915760571,0⟩,⟨38735,275,6946251,130899681283348451,0⟩,⟨38746,275,6953035,130988808464674800,0⟩,⟨38748,275,6954636,131005015799924499,0⟩]) (by decide +kernel)
private theorem cov_ext_12_27_48 : Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 138192268413504193970 6954637 6954637 0 12 :=
  Bevel.agree (xs:=[]) (by decide +kernel)
theorem plan_ext_12_27 : Bevel.PlanB 27 12 := ⟨38000,15400,75000,275,138192268413504193970,card_ext_12_27,((((((cov_ext_12_27_0.join cov_ext_12_27_8).join cov_ext_12_27_16).join cov_ext_12_27_24).join cov_ext_12_27_32).join cov_ext_12_27_40).join cov_ext_12_27_48)⟩
-- end ordinary ext_12_27
-- begin ordinary ext_12_28
private def ns_ext_12_28 : List Swell.Node := [⟨1,8917829⟩,⟨169,8999404⟩,⟨463,9144202⟩,⟨833,9144202⟩,⟨1264,9144202⟩,⟨1747,9156543⟩,⟨2275,9260982⟩,⟨2845,9406340⟩,⟨3453,9597052⟩,⟨4096,9988410⟩,⟨4772,10457587⟩,⟨5479,10986125⟩,⟨6216,11569641⟩,⟨6981,12202950⟩,⟨7773,12881879⟩,⟨8591,13602638⟩,⟨9434,14361825⟩,⟨10301,15156408⟩,⟨11191,15983680⟩,⟨12103,16841216⟩,⟨13038,17728730⟩,⟨13994,18643308⟩,⟨14970,19583129⟩,⟨15967,20548442⟩,⟨16983,21536712⟩,⟨18019,22548408⟩,⟨19073,23581149⟩,⟨20146,24635551⟩,⟨21237,25710325⟩,⟨22346,26805206⟩,⟨23472,27918980⟩,⟨24615,29051448⟩,⟨25774,30201447⟩,⟨26950,31369820⟩,⟨28142,32555446⟩,⟨29351,33759206⟩,⟨30574,34978012⟩,⟨31813,36213768⟩,⟨33068,37466398⟩,⟨34337,38733835⟩,⟨35621,40017017⟩,⟨36919,41314887⟩,⟨38232,42628397⟩,⟨39559,43956502⟩,⟨40900,45299162⟩,⟨42255,46656341⟩,⟨43623,48027005⟩,⟨45005,49412127⟩,⟨46400,50810676⟩]
private theorem card_ext_12_28 : Swell.Card 28 12 55000 23200 121000 407 713131632376326267031 := by
  have hp : Swell.pageMix 28 12 55000 23200 121000 407 0 8917346 ns_ext_12_28=true := by decide +kernel
  refine Swell.plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cov_ext_12_28_0_s0 : Bevel.Coverage 28 12 55000 23200 23200 23200 12 12 121000 407 713131632376326267031 3669988 4644988 0 12 :=
  Bevel.agree (xs:=[⟨51017,485,3812030,446479379250934436,0⟩,⟨51122,480,3925877,451015037832119238,0⟩,⟨51254,472,4042826,457735375138584808,0⟩,⟨51589,473,4160028,464620241271447591,0⟩,⟨51734,466,4278610,471420305017776154,0⟩,⟨51851,458,4399504,478360001842154107,0⟩,⟨52191,459,4521422,485521262871702704,0⟩,⟨52325,452,4644987,492600272459069058,0⟩]) (by decide +kernel)
private theorem cov_ext_12_28_0_s1 : Bevel.Coverage 28 12 55000 23200 23200 23200 12 12 121000 407 713131632376326267031 4644988 4769505 0 12 :=
  Bevel.agree (xs:=[⟨52453,445,4769504,499780600188670783,0⟩]) (by decide +kernel)
private theorem cov_ext_12_28_0 : Bevel.Coverage 28 12 55000 23200 23200 23200 12 12 121000 407 713131632376326267031 3669988 4769505 0 12 :=
  (cov_ext_12_28_0_s0.join cov_ext_12_28_0_s1)
private theorem cov_ext_12_28_8 : Bevel.Coverage 28 12 55000 23200 23200 23200 12 12 121000 407 713131632376326267031 4769505 5814445 0 12 :=
  Bevel.agree (xs:=[⟨52601,439,4895412,507039540203730341,0⟩,⟨52402,421,5022252,514546263510534897,0⟩,⟨53057,433,5151099,521850592686504975,0⟩,⟨52716,411,5281213,529567384303740711,0⟩,⟨52897,407,5412567,537175732378445519,0⟩,⟨53201,407,5545198,544718950467691511,0⟩,⟨53507,407,5679143,552375934804565160,0⟩,⟨53817,407,5814444,560201528631465062,0⟩]) (by decide +kernel)
private theorem cov_ext_12_28_16 : Bevel.Coverage 28 12 55000 23200 23200 23200 12 12 121000 407 713131632376326267031 5814445 6696208 0 12 :=
  Bevel.agree (xs:=[⟨54127,407,5949996,568071316968102395,0⟩,⟨54437,407,6085548,575984746806006097,0⟩,⟨54747,407,6221100,583948811815957194,0⟩,⟨55057,407,6356651,591994195048125409,0⟩,⟨55368,407,6492203,600107867251557251,0⟩,⟨55523,407,6560204,604167292050833586,0⟩,⟨55834,407,6696207,612343284823424885,0⟩]) (by decide +kernel)
private theorem cov_ext_12_28_24 : Bevel.Coverage 28 12 55000 23200 23200 23200 12 12 121000 407 713131632376326267031 6696208 7078095 0 12 :=
  Bevel.agree (xs:=[⟨55990,407,6764208,616460623903623399,0⟩,⟨56146,407,6832209,620611409323757011,0⟩,⟨56301,407,6900210,624745640833101030,0⟩,⟨56457,407,6968211,628916572127947632,0⟩,⟨56582,407,7023152,632265861613890881,0⟩,⟨56708,407,7078094,635648372276805706,0⟩]) (by decide +kernel)
private theorem cov_ext_12_28_32 : Bevel.Coverage 28 12 55000 23200 23200 23200 12 12 121000 407 713131632376326267031 7078095 7132961 0 12 :=
  Bevel.agree (xs:=[⟨56771,407,7105564,637342031628238932,0⟩,⟨56834,407,7132960,639037285209203957,0⟩]) (by decide +kernel)
theorem plan_ext_12_28 : Bevel.PlanB 28 12 := ⟨55000,23200,121000,407,713131632376326267031,card_ext_12_28,((((cov_ext_12_28_0.join cov_ext_12_28_8).join cov_ext_12_28_16).join cov_ext_12_28_24).join cov_ext_12_28_32)⟩
-- end ordinary ext_12_28

theorem twin_12_27_162900 : Contact.TwinPlan 27 12 162900000000000000 196 82 :=
  Biv.slopeTest.sound (xs:=[⟨5218937,4311,2024,3459,9,167,1,1,217415,46195149428439,33⟩,⟨6954636,3336,2069,2662,6,177,1,1,148046,33422272457382,30⟩]) (by decide +kernel)

theorem twin_12_28_162900 : Contact.TwinPlan 28 12 162900000000000000 196 82 :=
  Biv.slopeTest.sound (xs:=[⟨5507812,3940,1874,3165,8,168,1,1,157157,33630069572354,31⟩,⟨7132960,3265,2059,2613,6,176,1,1,139806,31485242846956,35⟩]) (by decide +kernel)

theorem kill_edge_27_28 (τ : Trace ρ fam D S) (src : Source ρ fam R E)
    (fit : Contact.Fits fam 132078) (hr : Rich fam jets R H (primary.price (Raw.index H)))
    (hecore : edgeCore H.totalDegree (Raw.index H)) : False := by
  obtain ⟨q⟩ := src.table
  have h0 : Rich fam jets R H 104700000000000000 := by
    refine ⟨hr.toAtom, hr.full, lt_of_not_ge fun hn₀ => ?_⟩
    have hre : edgeTry1212.r ≤ H.totalDegree := by rcases hecore with ⟨_, h|h⟩ <;> rw [h] <;> decide
    have hte : edgeTry1212.t ≤ Raw.index H := by rcases hecore with ⟨h,_⟩; rw [h]; decide
    have hah : Ahead H.totalDegree (Raw.index H) (primary.price (Raw.index H)) edgeTry1212.z := by
      rcases hecore with ⟨hu, hb|hb⟩ <;> rw [hu, hb] <;> decide +kernel
    have hbd : 104700000000000000 + 251 + edgeTry1212.price (109 - Raw.index H) < target := by
      rcases hecore with ⟨hu,_⟩; rw [hu]; decide +kernel
    have hd := hr.reserve q.toSetup hre hte hah.sound
    obtain ⟨G,hG⟩ := src.seed.retry (W:=edgeTry1212) q.toSetup hr.divides
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 251) _) hbd)
    obtain ⟨hg,hk⟩ := hG.focus q src.seed PassedgeTry1212.valid hd
    exact hg.reject q src.seed (graph_sound (edge_small_1212 (hg.possible src.seed hk)))
  have h1 : Rich fam jets R H 162900000000000000 := by
    refine ⟨h0.toAtom, h0.full, lt_of_not_ge fun hn₀ => ?_⟩
    have hre : edgeTry27_12.r ≤ H.totalDegree := by rcases hecore with ⟨_, h|h⟩ <;> rw [h] <;> decide
    have hte : edgeTry27_12.t ≤ Raw.index H := by rcases hecore with ⟨h,_⟩; rw [h]; decide
    have hah : Ahead H.totalDegree (Raw.index H) 104700000000000000 edgeTry27_12.z := by
      rcases hecore with ⟨hu, hb|hb⟩ <;> rw [hu, hb] <;> decide +kernel
    have hbd : 162900000000000000 + 251 + edgeTry27_12.price (109 - Raw.index H) < target := by
      rcases hecore with ⟨hu,_⟩; rw [hu]; decide +kernel
    have hd := h0.reserve q.toSetup hre hte hah.sound
    obtain ⟨G,hG⟩ := src.seed.retry (W:=edgeTry27_12) q.toSetup h0.divides
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 251) _) hbd)
    obtain ⟨hg,hk⟩ := hG.focus q src.seed PassedgeTry27_12.valid hd
    exact hg.reject q src.seed (graph_sound (edge_small_27_12 (hg.possible src.seed hk)))
  have h2 : Rich fam jets R H (income H.totalDegree (Raw.index H)) := by
    refine ⟨h1.toAtom, h1.full, lt_of_not_ge fun hn₀ => ?_⟩
    have htw : Contact.TwinPlan H.totalDegree (Raw.index H) 162900000000000000 196 82 := by
      rcases hecore with ⟨hu, hb|hb⟩
      · rw [hu, hb]; exact twin_12_27_162900
      · rw [hu, hb]; exact twin_12_28_162900
    obtain ⟨F,hF,_,huF⟩ := htw.seed src h1 fit
    have hnF := right_ne_zero_of_mul hF.ne
    have hy : Raw.index (H*F) ≤ 82 + Raw.index H := by
      rw [index_mul h1.prime.ne_zero hnF, add_comm]; exact Nat.add_le_add_right huF _
    have h' : Rich fam jets (H*F) H 162900000000000000 :=
      ⟨⟨h1.prime, dvd_mul_right .., h1.positive⟩, h1.full, h1.large⟩
    have hre : edgeTry27_12.r ≤ H.totalDegree := by rcases hecore with ⟨_, h|h⟩ <;> rw [h] <;> decide
    have hte : edgeTry27_12.t ≤ Raw.index H := by rcases hecore with ⟨h,_⟩; rw [h]; decide
    have hah : Ahead H.totalDegree (Raw.index H) 162900000000000000 edgeTry27_12.z := by
      rcases hecore with ⟨hu, hb|hb⟩ <;> rw [hu, hb] <;> decide +kernel
    have hbd : income H.totalDegree (Raw.index H) + 251 + edgeTry27_12.price 82 < target := by
      rcases hecore with ⟨hu, hb|hb⟩ <;> rw [hu, hb] <;> decide +kernel
    obtain ⟨G,hG⟩ := hF.retry_cap (W:=edgeTry27_12) q.toSetup h'.divides hy
      (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 251) _) hbd)
    obtain ⟨hg,hk⟩ := hG.focus q hF PassedgeTry27_12.valid (h'.reserve q.toSetup hre hte hah.sound)
    exact hg.reject q hF (graph_sound (edge_small_27_12 (hg.possible hF hk)))
  have hplan : PlanB H.totalDegree (Raw.index H) := by
    rcases hecore with ⟨hu, hb|hb⟩
    · rw [hu, hb]; exact plan_ext_12_27
    · rw [hu, hb]; exact plan_ext_12_28
  exact τ.haltB_edge ⟨src.seed, fit, src.table⟩ h2 hecore hplan

end EdgeHalt
end Aster71.Swell

namespace Aster71.Biv
theorem twin_7_25 : Contact.TwinPlan 25 7 16520000000000000 145 61 :=
  slopeTest.sound (xs:=[⟨4827839,1524,888,1336,8,146,2,1,7449,618813169077,26⟩,⟨5706368,1805,865,1479,5,135,1,1,19764,1161385231718,0⟩]) (by decide +kernel)

theorem twin_12_8 : Contact.TwinPlan 8 12 28320000000000000 151 63 :=
  slopeTest.sound (xs:=[⟨1847866,1421,541,1149,9,145,4,1,447,134016050842,31⟩,⟨2239743,1502,592,1210,8,146,3,1,1010,200102307432,26⟩,⟨2812027,1513,606,1209,6,141,2,1,2069,257307644354,24⟩,⟨3219912,1318,575,1063,5,146,2,1,1544,187592177092,22⟩,⟨3566480,1348,628,1095,5,150,2,1,1998,245011710630,22⟩]) (by decide +kernel)

theorem twin_12_9 : Contact.TwinPlan 9 12 28320000000000000 151 63 :=
  slopeTest.sound (xs:=[⟨2331217,1509,584,1211,7,132,2,1,1758,220183643865,29⟩,⟨2722820,1469,601,1205,8,155,3,1,945,207222779757,0⟩,⟨3159269,1469,601,1205,7,165,3,1,1028,222094823712,0⟩,⟨3744804,1115,509,903,4,151,2,1,890,110074348831,24⟩]) (by decide +kernel)

theorem twin_12_10 : Contact.TwinPlan 10 12 28320000000000000 151 63 :=
  slopeTest.sound (xs:=[⟨2143907,1474,564,1199,9,154,4,1,519,162675206466,6⟩,⟨2448713,1458,584,1201,9,163,4,1,546,177113703763,26⟩,⟨2727333,1389,567,1133,7,157,3,1,814,168302999068,25⟩,⟨3103893,1442,590,1183,7,165,3,1,928,204620035178,0⟩,⟨3413302,1298,583,1055,5,148,2,1,1555,191458479573,25⟩,⟨3923128,1332,638,1093,5,155,2,1,2029,258029998676,0⟩]) (by decide +kernel)

theorem twin_12_11 : Contact.TwinPlan 11 12 28320000000000000 151 63 :=
  slopeTest.sound (xs:=[⟨2388874,1446,568,1180,8,145,3,1,832,172652511101,26⟩,⟨2691046,1370,555,1118,7,155,3,1,751,155441161175,23⟩,⟨3019829,1403,586,1154,7,161,3,1,908,189650818255,23⟩,⟨3381970,1287,566,1045,5,148,2,1,1397,175557770528,23⟩,⟨4101452,1142,551,930,4,154,2,1,1161,141578783137,19⟩]) (by decide +kernel)
end Aster71.Biv
end
