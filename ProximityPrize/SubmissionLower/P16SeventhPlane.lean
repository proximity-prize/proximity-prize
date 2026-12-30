import ProximityPrize.SubmissionLower.P16LinearGraph
import ProximityPrize.SubmissionLower.P16Arc037
import ProximityPrize.SubmissionLower.P16TimberPrice
import ProximityPrize.SubmissionLower.P16RillMeter
import ProximityPrize.SubmissionLower.P16RillLane

set_option linter.all false
set_option Elab.async false

section UnitSeventhPlane
set_option autoImplicit false
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
noncomputable section
namespace Pine71.Plane
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

variable {K : Type} [Field K] [Algebra K Φ]

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}


/-- In a linear equation of index seven, reaching width seven forces
the top coefficient to depend on the second derivative. -/
theorem full_seven [CharP E 2130706433] (hw : Banner.width H=7)
    (htop : Clipped.endWeight H ≤ 1) : pderiv 2 (pderiv 3 H)≠0 := by
  intro hd
  have ht : Banner.width H ≤ 6 := by
    refine Koala73.Loom.cap_equiv.mpr fun x hx => ?_
    have h₁ : Banner.tail x≤7 := (Koala73.Loom.highest Banner.scale H _ hx).trans hw.le
    have h₂ : Finsupp.weight Clipped.tag x≤1 := (Koala73.Loom.highest Clipped.tag H _ hx).trans htop
    rw [Clipped.tag_eq] at h₂
    change Banner.tail x ≤ 6
    rw [Banner.tail_eq] at h₁ ⊢
    by_contra! h
    obtain ⟨y,rfl⟩ := lower_term (show 0<x 3 by omega)
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne
      (show (2:Coord)≠3 by decide)] at h h₁ h₂
    obtain ⟨z,rfl⟩ := lower_term (show 0<y 2 by omega)
    simp only [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.single_eq_of_ne
      (show (3:Coord)≠2 by decide)] at h h₁ h₂
    have hz : z 2 = 1 := by omega
    have hz' : z 3 = 0 := by omega
    have hh := congrArg (fun f : MvPolynomial Coord E => f.coeff z) hd
    have htwo : (2:E)≠0 := by
      have hh' : (↑(2:ℕ) : E) ≠ 0 := by rw [Ne,CharP.cast_eq_zero_iff E 2130706433];decide
      simpa using hh'
    apply MvPolynomial.mem_support_iff.mp hx
    simpa [coeff_pderiv,Finsupp.single_apply,hz,hz',one_add_one_eq_two,htwo] using hh
  omega

theorem seven_axis (hp : Banner.principal φ H) (htop : Clipped.endWeight H≤1)
    (hn : φ (pderiv 3 H)≠0) : axis φ 3 ∈ roofField φ := by
  have he := (hp H).mpr (dvd_refl _)
  obtain ⟨ha,hb⟩ := split_linear htop
  have h₁ := floor_le (floor_active φ ha)
  have h₂ := floor_le (floor_active φ hb)
  rw [map_sub,map_mul,he,zero_sub] at h₂
  have hm := div_mem (neg_mem h₂) h₁
  rw [neg_neg,mul_div_cancel_left₀ _ hn] at hm
  exact hm

theorem seven_all (hp : Banner.principal φ H) (hφ : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 H)≠0) (htop : Clipped.endWeight H≤1) (z : Φ) : z∈roofField φ := by
  have hi (i : Coord) : axis φ i∈roofField φ := by
    by_cases h : i=3
    · subst i
      exact seven_axis hp htop hn
    exact floor_le (floor_axis φ (by omega))
  have hv (P : MvPolynomial Coord E) : φ P∈roofField φ := by
    induction P using MvPolynomial.induction_on with
    | C e => exact floor_le (floor_active φ (kept_iff.mp (WeightCap.const _)))
    | add P Q hP hQ => rw [map_add];exact add_mem hP hQ
    | mul_X P i hP => rw [map_mul];exact mul_mem hP (hi i)
  obtain ⟨P,Q,hq,he⟩ := hφ z
  exact ((eq_div_iff hq).mpr he.symm).symm ▸ div_mem (hv P) (hv Q)

theorem seven_multiplicity [CharP E 2130706433] (hp : Banner.principal φ H)
    (hφ : Fractions φ.toRingHom) (hn : φ (pderiv 3 H)≠0) (hd : Follows φ H d₀ δ)
    (hw : Banner.width H=7) (htop : Clipped.endWeight H ≤ 1) :
    Multiplicity φ δ 2 := by
  obtain ⟨D,hD,hf⟩ := has_flow hd hn
  have hx : Transcendental (base φ 2) (axis φ 2) := axis_trans (independent hp hn) 2
  refine double (fun z hz ht h => ?_)
  have hh := polynomial_motion hx ht h (seven_all hp hφ hn htop z) hD.polynomial (hf z hz)
  rw [hD.next 2 (by decide)] at hh
  exact proper_pole hp (full_seven hw htop) hh

end Pine71.Plane
end
end
end UnitSeventhPlane

section UnitBirchSelect
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Timber
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

variable {v₁ : ℕ}

theorem selectBirch (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hx' : b ≤ 20 ∧ 6 ≤ u₁ ∧ u₁ ≤ 7 ∧ 90000000000 ≤ fuel b u₁)
    (htop : Clipped.endWeight H ≤ 1)
    (hm : v₁=5 → pderiv 2 (pderiv 3 H)≠0 ∨ Banner.width H=7)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius v₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel b u₁:ℚ)+4) < shared l k μ τ (timberPrice b u₁ a w)
      (timberPrice b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hx' htop hφ hf
  have hv : Plane.Multiplicity φ δ (radius v₁) := by
    unfold radius
    split
    · rename_i h₅
      rcases hm h₅ with h|h
      · exact Plane.linear_multiplicity hφ hf hsep hd htop h
      · exact Plane.seven_multiplicity hφ hf hsep hd h htop
    · exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [Tile.timberPrice_eq hB,Tile.timberPrice_eq hB] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectBirchF (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hx' : b ≤ 20 ∧ 6 ≤ u₁ ∧ u₁ ≤ 7 ∧ 90000000000 ≤ fuel b u₁)
    (htop : Clipped.endWeight H ≤ 1)
    (hm : v₁=5 → pderiv 2 (pderiv 3 H)≠0 ∨ Banner.width H=7)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius v₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel b u₁:ℚ)+4) < sharpened l k μ τ (timberPrice b u₁ a w)
      (timberPrice b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hx' htop hφ hf
  have hv : Plane.Multiplicity φ δ (radius v₁) := by
    unfold radius
    split
    · rename_i h₅
      rcases hm h₅ with h|h
      · exact Plane.linear_multiplicity hφ hf hsep hd htop h
      · exact Plane.seven_multiplicity hφ hf hsep hd h htop
    · exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [Tile.timberPrice_eq hB,Tile.timberPrice_eq hB] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectBirch (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hx' : b ≤ 20 ∧ 6 ≤ u₁ ∧ u₁ ≤ 7 ∧ 90000000000 ≤ fuel b u₁)
    (htop : Clipped.endWeight H ≤ 1)
    (hm : v₁=5 → pderiv 2 (pderiv 3 H)≠0 ∨ Banner.width H=7)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Basics b u₁ a w l e)
    (hs : Quote v₁ b u₁ a w l e (Banner.width H) n r)
    (hd : d≤1030) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47244*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  obtain ⟨k,y,hu,hy,ho|ho⟩ := hs
  · obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectBirch hh g hn page.floor hp hr hx' htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47244:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectBirchF hh g hn page.floor hp hr hx' htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47244:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Pine71.Swell.Timber
end
end
end UnitBirchSelect

section UnitBirchTrace
section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4200000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell
open Spire.Third.Cliff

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


open Clipped Bevel

variable {f z₀ i' : ℕ}




variable {T : Pay}
local notation "alt" => altitude (131071+D.natDegree) H
local notation "sz" => H.totalDegree
local notation "wt" => Raw.index H
local notation "bw" => Banner.width (toE H)
local notation "tp" => Bevel.topPair H

theorem row_loose (h : a+w≤s) :
    SlopeTrim.row ⟨a,w,z₀,p,s⟩ Banner.scale q t = DoubleCut.rowC a w z₀ p 3 q t := by
  ext x
  simp only [SlopeTrim.row,SlopeTrim.FrameBounds.cells,mem_filter,Bevel.tile,DoubleCut.rowC,Hinge.inside]
  have hr : DoubleCut.rate 3=Banner.scale := by funext i;simp [DoubleCut.rate]
  rw [DoubleCut.mark,hr,ord_eq]
  omega

theorem birch_wide :
    SlopeTrim.roof φ l ⟨a,w,z₀,p,s⟩ Banner.scale t ≤ Banner.roof φ l a w t := by
  refine palette_mono le_rfl (Submodule.map_mono ?_)
  intro F hF
  refine Banner.tail_mem.mpr fun x hx => ?_
  obtain ⟨ha,hw,_,_,_,ht⟩ := SlopeTrim.mem_strip.mp (SlopeTrim.mem_box.mp hF x hx)
  exact Banner.strip_mem.mpr ⟨ha,hw,ht⟩

theorem Trace.birch (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hw : endWeight H=1)
    (hx : sz ≤ 20 ∧ 6 ≤ wt ∧ wt ≤ 7 ∧ 90000000000 ≤ Timber.fuel sz wt)
    (hm : v=5 → pderiv 2 (pderiv 3 (toE H))≠0 ∨ bw=7)
    (payment : award T sz alt (131071+D.natDegree) μ)
    (page : Timber.Settle v sz wt 1 tp bw a w z₀ p l d c)
    (walk : Grove T sz wt a w z₀ p 1 tp l d c i j) (hi : i≤alt) (hj : alt<j) :
    False := by
  obtain ⟨hs,ht⟩ := slope_range H
  obtain ⟨t,⟨x,σ⟩,hlo,hhi,he,hwin⟩ := walk (topSlope H-sz) (by omega) _ hi hj
  simp only [Slip.test,if_true] at hwin
  dsimp only at hlo hhi he
  have hd := altitude_degree (131071+D.natDegree) hh.prime.ne_zero
  obtain ⟨hguard,hstep,hallow,plan⟩ := Bevel.Window.wing_sound hwin τ.short hlo hhi hd
  have hpay := Bevel.Window.grantedStream hguard hhi τ.short hd payment
  obtain ⟨L,hL,hAL,φ,hφ,hf⟩ := field hh.full.prime
  obtain ⟨table⟩ := g.table
  obtain ⟨r,hc,hval⟩ := page.supply
  let A : SlopeTrim.FrameBounds := ⟨a,w,z₀,p,a+w+topSlope H⟩
  have charge : ∑ t ∈ range (w+1),SlopeTrim.increment A (A.residual (toE H)) Banner.scale
      (Banner.width (toE H)) t*r t ≤ c := by
    have h₀ : a+w≤a+w+topSlope H := by omega
    have h₁ : a-sz+(w-wt)≤a+w+topSlope H-topSlope H := by omega
    simp only [SlopeTrim.increment,SlopeTrim.FrameBounds.residual,A,base_degree,base_index,
      Clipped.base_top,SlopeTrim.base_pair,SlopeTrim.base_slope,hw,row_loose h₀,row_loose h₁]
    exact hc
  have hs' : topSlope H≤sz+t := by omega
  have hs₁ : topSlope H = sz+t ∨ a-sz+(w-wt)≤a+w-x.trim-(sz+t) := by
    rcases he with he|⟨he,hz'⟩
    · exact .inl (by omega)
    have := plan.meter.size
    have := plan.meter.width
    exact .inr (by omega)
  have hω : ∀ x : Shape,Finsupp.weight Banner.scale x≤ord x := by
    intro x
    change Banner.tail x≤ord x
    rw [Banner.tail_eq,ord_eq]
    omega
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := SlopeTrim.weighted_wind hh.toAtom τ.positive
    hw.le (Or.inl hw) le_rfl (Or.inl rfl) hs' hs₁
    (by omega : a+w-x.trim≤a+w+topSlope H) hω (bdr:=r) (π:=S.swap l)
    (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
  have hoff : (fun i => payAt x.level x.stride 0 (μ i)) = fun i => x.level-x.stride*μ i := by
    funext i
    simp [payAt,Sprig.supplement]
  rw [hoff] at hy
  have htop : endWeight (toE H) ≤ 1 := (DoubleCut.base_top H).le.trans hw.le
  exact Timber.rejectBirch hh.full table hh.large hh.band (hh.toAtom.short g.seed) hx htop hm hφ hf
    ρ h₀ (birch_wide hroof) page.toBasics (hval n hn) τ.short hstep
    (fun z hz i j h₁ h₂ => τ.further hh (by omega) hμ hφ hallow hy hz h₁ h₂)
end Pine71.Swell
end
end
end UnitBirchTrace
