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
    B₁.Scene H I₀ J (fun _ => 1) (((rate b u₁:ℚ)^2)/(6:ℚ)^2) (117485/(6:ℚ)) := by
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
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((rate b u₁:ℚ)^2) (117485/6) := by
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
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47263*j+d*i≤r → hazard u₁*j≤m →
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
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47263:ℕ)≤κ)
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
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47263:ℕ)≤κ)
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
    (h₁ : 47263*j+D.natDegree*i≤r) (h₂ : hazard (Raw.index H)*j≤e) :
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
  have hL : altitude d H ≤ (H.totalDegree+Raw.index H)*178334 := by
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

private def ns_ext_12_27 : List Swell.Node := [⟨10,5648998⟩,⟨20,5653842⟩,⟨30,5658691⟩,⟨41,5664029⟩,⟨51,5668888⟩,⟨61,5673751⟩,⟨71,5678619⟩,⟨82,5683979⟩,⟨92,5688857⟩,⟨102,5693740⟩,⟨112,5698628⟩,⟨123,5704009⟩,⟨133,5708907⟩,⟨143,5713809⟩,⟨154,5719207⟩,⟨155,5719698⟩,⟨1176,5808107⟩,⟨2198,6079175⟩,⟨3219,6507704⟩,⟨4241,7335571⟩,⟨5262,8227953⟩,⟨6284,9160625⟩,⟨7305,10117388⟩,⟨8327,11091759⟩,⟨9348,12076741⟩,⟨10370,13071013⟩,⟨11391,14070473⟩,⟨12413,15075600⟩,⟨13434,16083378⟩,⟨14456,17095022⟩,⟨15477,18107990⟩,⟨16499,19123837⟩,⟨17520,20140248⟩,⟨18542,21158957⟩,⟨19563,22177766⟩,⟨20585,23198508⟩,⟨21606,24219052⟩,⟨22628,25241289⟩,⟨23649,26263127⟩,⟨24671,27286494⟩,⟨25692,28309323⟩,⟨26714,29333565⟩,⟨27735,30357170⟩,⟨28757,31382103⟩,⟨29778,32406326⟩,⟨30800,33431814⟩]
private theorem card_ext_12_27 : Swell.Card 27 12 38000 15400 75000 275 138176510632312573697 := by
  have hp : Swell.pageMix 27 12 38000 15400 75000 275 0 5644159 ns_ext_12_27=true := by decide +kernel
  refine Swell.plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cov_ext_12_27_0 : Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 138176510632312573697 3538917 4417622 0 12 :=
  Bevel.agree (xs:=[⟨34815,325,3730609,92357100225194083,0⟩,⟨35052,322,3896549,94325788160689396,0⟩,⟨35003,313,3981759,95341130849012491,0⟩,⟨35154,313,4067519,96350473686948465,0⟩,⟨35235,310,4153658,97375861703579553,0⟩,⟨35315,307,4240897,98409491210609808,0⟩,⟨35393,304,4328682,99456768825282183,0⟩,⟨35470,301,4417621,100516464507221326,0⟩]) (by decide +kernel)
private theorem cov_ext_12_27_8 : Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 138176510632312573697 4417622 5154713 0 12 :=
  Bevel.agree (xs:=[⟨35545,298,4507152,101579524293687903,0⟩,⟨35696,298,4597214,102638186227290297,0⟩,⟨35716,293,4688333,103736901147540152,0⟩,⟨35813,291,4780010,104825155978097969,0⟩,⟨35909,289,4872336,105918379897698876,0⟩,⟨35977,286,4966013,107036728042981104,0⟩,⟨36071,284,5060013,108154087018148264,0⟩,⟨36164,282,5154712,109273822980308977,0⟩]) (by decide +kernel)
private theorem cov_ext_12_27_16 : Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 138176510632312573697 5154713 5931492 0 12 :=
  Bevel.agree (xs:=[⟨36256,280,5250123,110409164372243230,0⟩,⟨36317,277,5346420,111560002593845044,0⟩,⟨36407,275,5443657,112714278058862074,0⟩,⟨36558,275,5541224,113850915181684914,0⟩,⟨36709,275,5638791,114995148995579089,0⟩,⟨36860,275,5736358,116147518149088551,0⟩,⟨37011,275,5833924,117304604918822355,0⟩,⟨37162,275,5931491,118466368600061936,0⟩]) (by decide +kernel)
private theorem cov_ext_12_27_24 : Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 138176510632312573697 5931492 6595722 0 12 :=
  Bevel.agree (xs:=[⟨37313,275,6029058,119632767318346124,0⟩,⟨37464,275,6126625,120803758029471149,0⟩,⟨37615,275,6224192,121981605876258984,0⟩,⟨37766,275,6321758,123168116524041710,0⟩,⟨37917,275,6419325,124359118968854013,0⟩,⟨38068,275,6516892,125554565088999399,0⟩,⟨38129,275,6556306,126038742635468509,0⟩,⟨38190,275,6595721,126523634014062381,0⟩]) (by decide +kernel)
private theorem cov_ext_12_27_32 : Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 138176510632312573697 6595722 6885191 0 12 :=
  Bevel.agree (xs:=[⟨38251,275,6635135,127009235880869326,0⟩,⟨38312,275,6674550,127495544859092224,0⟩,⟨38373,275,6713964,127982557539051656,0⟩,⟨38434,275,6753378,128470270478182742,0⟩,⟨38495,275,6792793,128960674027292031,0⟩,⟨38556,275,6832207,129452487034055475,0⟩,⟨38617,275,6871621,129944996206365266,0⟩,⟨38638,275,6885190,130114708978748034,0⟩]) (by decide +kernel)
private theorem cov_ext_12_27_40 : Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 138176510632312573697 6885191 6954974 0 12 :=
  Bevel.agree (xs:=[⟨38659,275,6898759,130284503683127664,0⟩,⟨38680,275,6912328,130454380170946141,0⟩,⟨38701,275,6925897,130624338293159245,0⟩,⟨38722,275,6939466,130794377900236556,0⟩,⟨38743,275,6953035,130964498842161449,0⟩,⟨38744,275,6953681,130972601865596029,0⟩,⟨38745,275,6954327,130980705073105906,0⟩,⟨38746,275,6954973,130988808464674800,0⟩]) (by decide +kernel)
private theorem cov_ext_12_27_48 : Bevel.Coverage 27 12 38000 15400 15400 15400 12 12 75000 275 138176510632312573697 6954974 6955027 0 12 :=
  Bevel.agree (xs:=[⟨38747,275,6955026,130996912040286426,0⟩]) (by decide +kernel)
theorem plan_ext_12_27 : Bevel.PlanB 27 12 := ⟨38000,15400,75000,275,138176510632312573697,card_ext_12_27,((((((cov_ext_12_27_0.join cov_ext_12_27_8).join cov_ext_12_27_16).join cov_ext_12_27_24).join cov_ext_12_27_32).join cov_ext_12_27_40).join cov_ext_12_27_48)⟩
private def ns_ext_12_28 : List Swell.Node := [⟨14,8472177⟩,⟨29,8479436⟩,⟨44,8486703⟩,⟨59,8493976⟩,⟨74,8501257⟩,⟨89,8508544⟩,⟨104,8515839⟩,⟨119,8523141⟩,⟨134,8530450⟩,⟨149,8537766⟩,⟨164,8545090⟩,⟨179,8552420⟩,⟨194,8559758⟩,⟨209,8567103⟩,⟨224,8574455⟩,⟨225,8574945⟩,⟨1710,8701498⟩,⟨3196,9083181⟩,⟨4682,9902861⟩,⟨6168,11075492⟩,⟨7654,12350480⟩,⟨9140,13688385⟩,⟨10625,15065823⟩,⟨12111,16471382⟩,⟨13597,17895945⟩,⟨15083,19334238⟩,⟨16569,20782736⟩,⟨18055,22239008⟩,⟨19540,23700343⟩,⟨21026,25167453⟩,⟨22512,26638422⟩,⟨23998,28112542⟩,⟨25484,29589265⟩,⟨26970,31068163⟩,⟨28455,32547902⟩,⟨29941,34030199⟩,⟨31427,35513839⟩,⟨32913,36998638⟩,⟨34399,38484448⟩,⟨35885,39971141⟩,⟨37370,41457611⟩,⟨38856,42945770⟩,⟨40342,44434541⟩,⟨41828,45923859⟩,⟨43314,47413667⟩,⟨44800,48903916⟩]
private theorem card_ext_12_28 : Swell.Card 28 12 55000 22400 112000 395 633461821362028059127 := by
  have hp : Swell.pageMix 28 12 55000 22400 112000 395 0 8465408 ns_ext_12_28=true := by decide +kernel
  refine Swell.plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel
private theorem cov_ext_12_28_0 : Bevel.Coverage 28 12 55000 22400 22400 22400 12 12 112000 395 633461821362028059127 3669988 4769505 0 12 :=
  Bevel.agree (xs:=[⟨50874,469,3925877,419818792008713988,0⟩,⟨50907,457,4042826,425950406302563235,0⟩,⟨51208,457,4160028,432143245706783783,0⟩,⟨51367,451,4278610,438384979009068478,0⟩,⟨51449,442,4399504,444755779508299562,0⟩,⟨51675,439,4521422,451177067002950559,0⟩,⟨51822,433,4644987,457696109341138500,0⟩,⟨52044,430,4769504,464258643210037953,0⟩]) (by decide +kernel)
private theorem cov_ext_12_28_8 : Bevel.Coverage 28 12 55000 22400 22400 22400 12 12 112000 395 633461821362028059127 4769505 5814445 0 12 :=
  Bevel.agree (xs:=[⟨52182,424,4895412,470911850991798584,0⟩,⟨52399,421,5022252,477585688069120102,0⟩,⟨52529,415,5151099,484395354479975024,0⟩,⟨52713,411,5281213,491248316870461584,0⟩,⟨52894,407,5412567,498187164058312979,0⟩,⟨53072,403,5545198,505182214343476066,0⟩,⟨53247,399,5679143,512237235797915737,0⟩,⟨53419,395,5814444,519366335017020255,0⟩]) (by decide +kernel)
private theorem cov_ext_12_28_16 : Bevel.Coverage 28 12 55000 22400 22400 22400 12 12 112000 395 633461821362028059127 5814445 6696208 0 12 :=
  Bevel.agree (xs:=[⟨53720,395,5949996,526493723743851746,0⟩,⟨54021,395,6085548,533670827486811004,0⟩,⟨54322,395,6221100,540886880667445472,0⟩,⟨54623,395,6356651,548141384095321209,0⟩,⟨54924,395,6492203,555450954726824700,0⟩,⟨55075,395,6560204,559143759824083475,0⟩,⟨55226,395,6628206,562845980029658089,0⟩,⟨55377,395,6696207,566557544048209251,0⟩]) (by decide +kernel)
private theorem cov_ext_12_28_24 : Bevel.Coverage 28 12 55000 22400 22400 22400 12 12 112000 395 633461821362028059127 6696208 7078095 0 12 :=
  Bevel.agree (xs:=[⟨55528,395,6764208,570278379349671566,0⟩,⟨55679,395,6832209,574008412169249100,0⟩,⟨55830,395,6900210,577747567507419891,0⟩,⟨55981,395,6968211,581495769129931363,0⟩,⟨56042,395,6995682,583012491114835255,0⟩,⟨56103,395,7023152,584537771204479668,0⟩,⟨56164,395,7050623,586065904623619870,0⟩,⟨56225,395,7078094,587595499178030729,0⟩]) (by decide +kernel)
private theorem cov_ext_12_28_32 : Bevel.Coverage 28 12 55000 22400 22400 22400 12 12 112000 395 633461821362028059127 7078095 7133361 0 12 :=
  Bevel.agree (xs:=[⟨56286,395,7105564,589126549552100950,0⟩,⟨56307,395,7115021,589653968362656978,0⟩,⟨56328,395,7124478,590181558858872713,0⟩,⟨56349,395,7133360,590709320821019355,0⟩]) (by decide +kernel)
theorem plan_ext_12_28 : Bevel.PlanB 28 12 := ⟨55000,22400,112000,395,633461821362028059127,card_ext_12_28,((((cov_ext_12_28_0.join cov_ext_12_28_8).join cov_ext_12_28_16).join cov_ext_12_28_24).join cov_ext_12_28_32)⟩

theorem twin_12_27_162900 : Contact.TwinPlan 27 12 162900000000000000 196 82 :=
  Biv.twinTest.sound (xs:=[
    ⟨4294582,4524,1990,3772,18,170,1,64,9713955,2595946935143428⟩,
    ⟨5218937,3999,2079,3406,16,170,1,8,1172315,301128453372418⟩,
    ⟨6479632,3999,2079,3465,15,182,1,8,1093321,327861782583191⟩,
    ⟨6955026,4524,1990,4026,18,186,1,1,110794,43622000995580⟩]) (by decide +kernel)

theorem twin_12_28_162900 : Contact.TwinPlan 28 12 162900000000000000 196 82 :=
  Biv.twinTest.sound (xs:=[
    ⟨4466855,4093,1964,3419,16,170,1,32,4301811,1091361185555012⟩,
    ⟨5507812,3853,2003,3287,15,174,1,16,1976125,532202564388708⟩,
    ⟨6812836,3853,2003,3381,15,182,1,32,3462627,1104540938048188⟩,
    ⟨7133360,4365,1920,3923,18,186,1,1,77509,35901636624563⟩]) (by decide +kernel)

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
  twinTest.sound (xs:=[
    ⟨4827839,1532,888,1378,9,145,2,1637,11732613,1019397482579399⟩,
    ⟨5706688,1806,866,1480,5,135,1,1,19860,1166395087856⟩]) (by decide +kernel)

theorem twin_12_8 : Contact.TwinPlan 8 12 28320000000000000 151 63 :=
  twinTest.sound (xs:=[
    ⟨1847866,1318,500,1080,10,145,4,14234,2765539,1343874086096674⟩,
    ⟨2239743,1551,589,1271,10,145,3,1840,1300478,370394698530272⟩,
    ⟨2532825,1551,589,1271,9,155,3,366,282119,77834461684507⟩,
    ⟨2812027,1551,589,1271,8,145,2,577,780373,138479432451805⟩,
    ⟨3219912,1498,614,1228,7,165,3,3309,3801927,803382799212996⟩,
    ⟨3566680,1498,614,1228,6,165,3,1,1322,255238349100⟩]) (by decide +kernel)

theorem twin_12_9 : Contact.TwinPlan 9 12 28320000000000000 151 63 :=
  twinTest.sound (xs:=[
    ⟨2007378,1523,578,1187,6,135,2,6930,12658008,1517339729035020⟩,
    ⟨2331217,1470,602,1205,9,145,3,17712,15565129,3458142485894978⟩,
    ⟨2722820,1470,602,1205,8,155,3,362,344116,75283496273798⟩,
    ⟨3159269,1470,602,1205,7,165,3,3950,4086696,880554166219520⟩,
    ⟨3676924,1207,530,989,5,155,2,12426,11753977,1696957986692596⟩,
    ⟨3745014,1523,578,1187,3,155,2,1,2113,272521785484⟩]) (by decide +kernel)

theorem twin_12_10 : Contact.TwinPlan 10 12 28320000000000000 151 63 :=
  twinTest.sound (xs:=[
    ⟨2143907,1497,568,1227,10,155,4,13476,5898332,2257494952759852⟩,
    ⟨2448713,1497,568,1227,9,165,4,662,320994,116323101314872⟩,
    ⟨2727333,1497,568,1227,8,155,3,2236,1735686,426439839443320⟩,
    ⟨3103893,1443,591,1183,7,165,3,1261,1177033,258982203382864⟩,
    ⟨3413302,1443,591,1183,6,145,2,831,1441872,194302176623601⟩,
    ⟨3923348,1333,639,1093,5,155,2,1,2032,258756487926⟩]) (by decide +kernel)

theorem twin_12_11 : Contact.TwinPlan 11 12 28320000000000000 151 63 :=
  twinTest.sound (xs:=[
    ⟨2388874,1417,580,1161,8,145,3,16571,14498211,2883413374959542⟩,
    ⟨2691046,1471,558,1206,8,155,3,433,302006,76368026267900⟩,
    ⟨3019829,1417,580,1161,7,165,3,48,40292,9067075237152⟩,
    ⟨3381970,1204,493,987,5,145,2,6388,5277514,718576875763328⟩,
    ⟨4101682,1052,557,862,4,155,2,1,1032,123890959457⟩]) (by decide +kernel)
end Aster71.Biv
end
