import ProximityPrize.SubmissionLower.LedgerDeck19
import ProximityPrize.SubmissionLower.SingleMiddle19
import ProximityPrize.SubmissionLower.AngularTier18
import ProximityPrize.SubmissionLower.BrVault19
import ProximityPrize.SubmissionLower.BrDeep19

/- StemJet19 -/
section FirstDeck19
/-! Using the graph charge for both order bounds. Adapted from RidgeJet19. -/
set_option Elab.async false
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
section StemFacetDeck
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
noncomputable section
namespace Aster71.Deck
open Swell.Slide19
open Gauge
open Pool
open Finset Polynomial Module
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

variable {J : Type} {I₀ I₁ I₂ I₃ : Finset J}
  {j₀ : J → Coord → E} {v₀ : J → Scale Φ} {ζ : J → E}
  {A₀ C₀ : ℚ} {b₀ u₀ l₀ : ℕ}
open Layers

variable {d₀ : Derivation ℤ E E}

theorem Setting.nBA0 {g price : ℕ} [CharP Φ 2130706433]
    (hb : Setting B₀ H φ b₀ u₀ l₀ I₀ j₀ v₀ A₀ C₀)
    (him : Stem19.Mint φ I₀ v₀ g price)
    (hf : Fractions φ.toRingHom) (hd : Follows φ H d₀ δ)
    (hi : Function.Injective ζ) (hz : ∀ z,d₀ (ζ z)=0)
    (ha : ∀ z∈I₀,Aligned d₀ (j₀ z) 3) (hs : b₀-1≤s) (ht : u₀-3+1≤t)
    (hh : h≠0) (hp : h∈Banner.roof φ l a b n) (hl : l<2130706433)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    {Q₀ : Polynomial E} (hq : Q₀≠0)
    (hguard : ∀ z∈I₀, Q₀.eval (ζ z) ≠ 0 → ∀ ν : ℚ, 0 < ν → ∀ f∈parts h, coeffDer δ f=0 →
      k<copies h f → f.eval (algebraMap E Φ (ζ z))≠0 →
      lift (v₀ z) ν (algebraMap E Φ (ζ z)) f ≤ 0)
    (hslant : ∀ z∈I₀, ∃ ν σ : ℚ, 0 < ν ∧ τ ≤ σ ∧ ν ≤ 1/40 ∧
      Price μ τ k ≤ ridge ν σ l k ∧ slanted φ (j₀ z) ν σ (algebraMap E Φ (ζ z)) h) :
    (I₀.card:ℚ) ≤ (Q₀.natDegree:ℚ) + auctionCost l k μ τ (Stem19.charge g price a b) (Stem19.charge g price s t) := by
  have hcap := main_cap hb.scene.standard hp
  have hlen := (Banner.mem_palette.mp hp).1
  let J₁ := I₀.filter fun z => Q₀.eval (ζ z)=0
  let I₁ := I₀.filter fun z => Q₀.eval (ζ z)≠0
  have ht₁ : J₁.card ≤ Q₀.natDegree :=
    Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hq hi.injOn (fun z hz => (mem_filter.mp hz).2)
  have hsplit₁ : J₁.card + I₁.card = I₀.card :=
    card_filter_add_card_filter_not (s:=I₀) _
  rw [←hsplit₁,Nat.cast_add]
  refine add_le_add (Nat.cast_le.mpr ht₁) ?_
  let I := I₁.filter fun z => h.eval (algebraMap E Φ (ζ z))≠0
  let J₀ := I₁.filter fun z => h.eval (algebraMap E Φ (ζ z))=0
  have hsI : I ⊆ I₀ := (filter_subset _ I₁).trans (filter_subset ..)
  have ht₀ : J₀.card ≤ l := by
    have hg := (algebraMap E Φ).injective.comp hi
    exact (Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hh hg.injOn
      (fun z hz => (mem_filter.mp hz).2)).trans hlen
  have hsplit : J₀.card + I.card = I₁.card :=
    card_filter_add_card_filter_not (s:=I₁) _
  have hg := hd.growth hb.scene.standard hb.model.law hs ht hcap
  have he := collision_ne hh (hlen.trans_lt hl) l
  have he' := moving_ne hh (hlen.trans_lt hl) hlen δ ⌈τ⌉₊
  have hx := him.sumPlus hb.scene.standard ((asymptotic_spread hf hh hcap).pow (2*l))
    (collision_space E hh hlen) he hsI
  have hy := him.sumPlus hb.scene.standard (moving_cost hf hh hlen ⌈τ⌉₊ hcap hg)
    (moving_space E hh δ l ⌈τ⌉₊) he' hsI
  rw [Stem19.charge_mul,Nat.cast_mul,Nat.cast_ofNat] at hx
  rw [Stem19.charge_add,Stem19.charge_mul,Stem19.charge_mul] at hy
  push_cast at hy
  let L := collision h l
  let R := moving δ h l ⌈τ⌉₊
  let x := fun z => max 0 ((v₀ z).val L)
  let y := fun z => max 0 ((v₀ z).val R)
  have h₁ : (∑ z∈I,x z) ≤ 2*l*Stem19.charge g price a b := by
    unfold x L
    linarith only [hx]
  have h₂ : (∑ z∈I,y z) ≤ 2*l*Stem19.charge g price a b +
      (⌈τ⌉₊:ℚ)*l*Stem19.charge g price s t := by
    unfold y R
    linarith only [hy]
  have h₃ : ∀ z ∈ I, 1 ≤ x z/(μ*auctionWidth μ τ k*(τ-k)) + y z/(τ*τ) := by
    intro z hI
    obtain ⟨hz₀,hne⟩ := mem_filter.mp hI
    obtain ⟨hZ,hgood⟩ := mem_filter.mp hz₀
    have hv := hb.points z hZ
    have hh₀ := hb.scene.orders z hZ
    rw [thick_one,aeval_eq_eval] at hh₀
    obtain ⟨ν,σ,hν,hτσ,hσ,hprice,hsl⟩ := hslant z hZ
    have ht₀ := lt_of_le_of_lt (Nat.cast_nonneg _) hk
    have hpos : 0 < Price μ τ k :=
      mul_pos (mul_pos hμ (auctionWidth_pos μ ht₀ (by exact_mod_cast hk₀ : (0:ℚ)<k))) (sub_pos.mpr hk)
    have hx₀ : 0 ≤ x z := le_max_left ..
    have hcut := le_min hτσ hτ
    have ht' := hk.trans_le hcut
    have hs₀ := hv.siftedRidge19 ht₀ hcut (hv.steady hf hd (shift_site (ha z hZ) hh₀)) (hd.constant (hz z))
      (hv.constant _) (isAlgebraic_algebraMap _) hν hh (hv.roof hh hp) hlen hne
      (hguard z hZ hgood ν hν) hσ hsl (x z) (y z)
      hx₀ (le_max_left ..) (le_max_right ..) (le_max_right ..) he he' hk₀ ht'
    exact hs₀.trans (add_le_add (div_le_div_of_nonneg_left hx₀ hpos hprice) le_rfl)
  have h₄ := sum_le_sum h₃
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib,←sum_div,←sum_div] at h₄
  have hpτ := lt_of_le_of_lt (Nat.cast_nonneg _) hk
  have hW := auctionWidth_pos μ hpτ (by exact_mod_cast hk₀ : (0:ℚ)<k)
  rw [←hsplit,Nat.cast_add,auctionCost,add_assoc]
  refine add_le_add (Nat.cast_le.mpr ht₀) (h₄.trans (add_le_add ?_ ?_))
  · exact div_le_div_of_nonneg_right h₁ (mul_nonneg (by positivity) (sub_nonneg.mpr hk.le))
  exact div_le_div_of_nonneg_right h₂ (by positivity)

end Aster71.Deck
end
end StemFacetDeck


end FirstDeck19

/- StemNode19 -/
section
/-! Gross billing and toll from middle_check’s SlideNode19 and Bill18. The new cut uses a quadratic on the full line. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
section
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell.StemBill19
open Ridge19
open Lane18
open Deck Gauge Koala73.Geometry
variable {row : Lane18} {a b u w i j m n t l e p k y : ℕ} {μ τ : ℚ}

variable {s price : ℕ}
def grossS (s price a w : ℕ) :=
  price^2*((30*s-12)*a+(34*s^2+12-37*s)*w)

def billS (s price a w : ℕ) :=
  (grossS s price a w+11999999)/12000000

def bothS (s price a w l : ℕ) := 2*l*billS s price a w
def driftS (s price b u l : ℕ) := l*billS s price (b-1) (u-2)

private theorem gross_eq (ok : 2≤s) (price a w : ℕ) :
    (grossS s price a w:ℚ) = 12 * Stem19.charge s price a w := by
  have ha : 12≤30*s := by omega
  have hb : 37*s≤34*s^2+12 := by nlinarith
  unfold grossS Stem19.charge
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ha,Nat.cast_sub hb]
  push_cast
  ring

private theorem pairPrice_le (ok : 2≤s) (a w : ℕ) :
    Stem19.charge s price a w ≤ 1000000*(billS s price a w:ℚ) := by
  have he := gross_eq ok price a w
  have hh : (grossS s price a w:ℚ) ≤ 12000000*(billS s price a w:ℚ) := by
    exact_mod_cast (show grossS s price a w ≤ 12000000*billS s price a w by unfold billS;omega)
  linarith only [he,hh]

private def Slash (p m n k : ℕ) (μ τ : ℚ) : Prop :=
  ((m:ℚ)+n)/(τ*τ)+n/τ+m/(μ*Gauge.auctionWidth μ τ k*(τ-k))<p

private theorem toll (ok : 2≤s) (hl : l<4000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ)
    (hh : Slash p (bothS s price a w l) (driftS s price b u l) k μ τ) :
    Deck.auctionCost l k μ τ (Stem19.charge s price a w) (Stem19.charge s price (b-1) (u-2)) ≤
      1000000*((p:ℚ)+4) := by
  let x : ℚ := ⌈τ⌉₊
  let D := μ*Gauge.auctionWidth μ τ k*(τ-k)
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hx : 0≤x := by unfold x;positivity
  have hD : 0<D := mul_pos (mul_pos hμ
    (Gauge.auctionWidth_pos μ hτ (by exact_mod_cast hk₀ : (0:ℚ)<k))) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*Stem19.charge s price a w ≤ 1000000*(bothS s price a w l:ℚ) := by
    unfold bothS
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (pairPrice_le (price:=price) ok a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*Stem19.charge s price (b-1) (u-2) ≤ 1000000*x*(driftS s price b u l:ℚ) := by
    unfold driftS
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (pairPrice_le (price:=price) ok (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤4000000 := by exact_mod_cast hl.le
  have hx' : x ≤ τ+1 := (Nat.ceil_lt_add_one hτ.le).le
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx'
    (by norm_num : (0:ℚ)≤1000000)) (Nat.cast_nonneg (driftS s price b u l))
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ (h₁.trans hm)) (mul_nonneg hτ.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(bothS s price a w l:ℚ)+1000000*(τ+1)*(driftS s price b u l:ℚ))/(τ*τ) =
      1000000*(((bothS s price a w l:ℚ)+driftS s price b u l)/(τ*τ)+(driftS s price b u l:ℚ)/τ) := by
    field_simp
    <;> ring
  rw [he,mul_div_assoc]
  change ((bothS s price a w l:ℚ)+driftS s price b u l)/(τ*τ)+(driftS s price b u l:ℚ)/τ+
    (bothS s price a w l:ℚ)/D < _ at hh
  linarith only [hh]

def nodeTest19 (s price : ℕ) (row : Lane18) (b u a w l e p k y : ℕ) : Bool :=
  decide (0<k ∧ 1107*k<y ∧ y≤1107*l) &&
    quota p (bothS s price a w l) (driftS s price b u l) k y l e row.hazard

private theorem quota_sound {ε : ℕ} (ha : 1107*k<y) (hb : y≤1107*l)
    (he : 0<e) (ht : quota p m n k y l e ε = true) :
    ∃ μ : ℚ, 0<μ ∧ Angle k l e ε y μ (y/1107) ∧ Slash p m n k μ (y/1107) := by
  let R := p*y*y-1107*(1107*(m+n)+n*y)
  let B := 39*1107*m*47215*y*y+1
  let P := 47215*e
  let W := (38*y+40*(1107*k))*(y-1107*k)
  have hall : B ≤ R*W ∧ ε*B ≤ R*P*(78*(1107*l)) ∧
      (ε*B-R*P*(76*y+2*(1107*k)))^2 ≤ 152*R*P^2*(R*W-B) :=
    of_decide_eq_true ht
  obtain ⟨h₀,hl,h₁⟩ := hall
  have hB : 0<B := Nat.succ_pos _
  have hRW : 0<R*W := hB.trans_le h₀
  have hR := Nat.pos_of_mul_pos_right hRW
  have hW := Nat.pos_of_mul_pos_left hRW
  have h₀' : (B:ℚ) ≤ R*W := by exact_mod_cast h₀
  have h₁' : (ε:ℚ)*B ≤ R*P*(76*y+2*(1107*k)) ∨
      ((ε:ℚ)*B-R*P*(76*y+2*(1107*k)))^2 ≤ 152*R*(P:ℚ)^2*(R*W-B) := by
    rcases le_total (ε*B) (R*P*(76*y+2*(1107*k))) with hh|hh
    · exact Or.inl (by exact_mod_cast hh)
    right
    have hh' := (Nat.cast_le (α:=ℚ)).mpr h₁
    rw [Nat.cast_pow,Nat.cast_sub hh,Nat.cast_mul _ (R*W-B),Nat.cast_sub h₀] at hh'
    push_cast at hh'
    exact hh'
  have heq : (W:ℚ) = quad (1107*k) y := by
    unfold W quad
    rw [Nat.cast_mul,Nat.cast_sub ha.le]
    push_cast
    rfl
  let μ := (1107:ℚ)*B/(47215*R*W)
  have hw : 0 < (W:ℚ) := by exact_mod_cast hW
  have hr : 0 < (R:ℚ) := by exact_mod_cast hR
  have hμ : 0<μ := by unfold μ;positivity
  have hsmall : μ ≤ 1/40 := by
    apply (div_le_iff₀ (show 0<(47215:ℚ)*R*W by positivity)).mpr
    linarith only [h₀',(show 0≤(B:ℚ) by positivity)]
  have hpay : μ*quad (1107*k) y = 1107*(B:ℚ)/(47215*R) := by
    rw [←heq];unfold μ;field_simp
  refine ⟨μ,hμ,angle he hr (by exact_mod_cast hb) hsmall hpay ?_ ?_ ?_,?_⟩
  · rw [←heq];exact h₀'
  · unfold P at hl
    exact_mod_cast hl
  · rw [←heq]
    unfold P at h₁'
    push_cast at h₁'
    exact h₁'
  have ht : 0<(y:ℚ) := by exact_mod_cast ((Nat.zero_le _).trans_lt ha)
  refine toll_real ht hr (by exact_mod_cast hB) hsmall hpay ?_ ?_
  · unfold R at hR ⊢
    rw [Nat.cast_sub (show 1107*(1107*(m+n)+n*y)≤p*y*y by omega)]
    push_cast
    rfl
  · unfold B;push_cast;ring

theorem node_sound19 (h : nodeTest19 s price row b u a w l e p k y = true)
    (he : 0<e) (hl : l<4000000) (ok : 2≤s) :
    ∃ μ τ : ℚ, 0<μ ∧ 0<k ∧ (k:ℚ)<τ ∧ τ≤l ∧ Angle k l e row.hazard y μ τ ∧
      Deck.auctionCost l k μ τ (Stem19.charge s price a w) (Stem19.charge s price (b-1) (u-2)) ≤
        1000000*((p:ℚ)+4) := by
  simp only [nodeTest19,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hk,ha,hb⟩,h⟩ := h
  have hτ : (k:ℚ)<y/1107 := by
    have ha' : (1107:ℚ)*k<y := by exact_mod_cast ha
    linarith only [ha']
  have hb' : (y:ℚ)≤1107*l := by exact_mod_cast hb
  obtain ⟨μ,hμ,hall,hq⟩ := quota_sound ha hb he h
  exact ⟨μ,y/1107,hμ,hk,hτ,by linarith,hall,toll ok hl hμ hk hτ hq⟩

end Aster71.Swell.StemBill19
end
end
end

/- StemSelect19 -/
section
/- Based on middle_check’s SlideSelect19 and DirectSelect18 with the extended degree estimate. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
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

open Plane


namespace Direct18
open Lane18
variable {row : Lane18} {ρ : K →+* k₀}
theorem nd8C {s₀ price : ℕ} (hs₀ : 2≤s₀)
    (hm : ∀ v : K → Scale Φ,(∀ z∈I₀,Local (v z) φ.toRingHom (J z)) → Stem19.Mint φ I₀ v s₀ price)
    (hh : Full family J H b u₁ I₀) (g : MidConcrete k₀ family J)
    (run : Runs18 H g.d J I₀ row.s row.t) (ok : Lane18.Allowed b u₁ row)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0)
    (ht₀ : 1<I₀.card) (ht : 2379734000000*(2*(u₁-3)+1)^2*b<I₀.card)
    (hR : ShortEq k₀ H)
    (hd : Follows φ H g.d δ)
    (hcost : 1000000*((p:ℚ)+4) < I₀.card)
    (hr : h∈Banner.roof φ l a w (w+1)) (h₀ : h≠0) (hg : Guarded E δ h k)
    (he' : 0<e) (hl : l<4000000)
    (hnode : StemBill19.nodeTest19 s₀ price row b u₁ a w l e p k n=true) (hd' : d≤1107)
    (hsl : ∀ z∈I₀,∃ Δ : ℕ,∀ i' j' : ℕ,
      (47215+row.hazard*Δ)*j'+d*i'≤n+e*Δ → h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i' (j'+1)) :
    False := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  obtain ⟨e₀,m,c,hc⟩ := ok.ticket
  obtain ⟨B,v,hB,hSet⟩ := nby8 hh g hφ hf ok.positive ok.spacing he ht₀ ht hR
    ok.maximum ok.speed run hc
  obtain ⟨μ,τ,hμ,hk₀,hk',hτ,hangle,htoll⟩ := StemBill19.node_sound19 hnode he' hl hs₀
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hslant : ∀ z∈I₀, ∃ ν σ : ℚ, 0 < ν ∧ τ ≤ σ ∧ ν ≤ 1/40 ∧
      Slide19.Price μ τ k ≤ ridge ν σ l k ∧ slanted φ (J z) ν σ (algebraMap E Φ (ζ z)) h := by
    intro z hz
    obtain ⟨Δ,hΔ⟩ := hsl z hz
    obtain ⟨ν,σ,hν,hτσ,hσ,h₁,h₂,h₃⟩ := hangle Δ
    refine ⟨ν,σ,hν,hτσ,hσ,h₃,?_⟩
    intro i' j' hij
    have hσ' : 0 < σ := (lt_of_le_of_lt (Nat.cast_nonneg _) hk').trans_le hτσ
    have h₄ := Slide19.threshold hν hσ' h₁ h₂ (by exact_mod_cast hd' : (d:ℚ)≤1107) hij
    exact hΔ i' j' (by exact_mod_cast h₄)
  have hsum := hSet.nBA0 (hm v hSet.points) hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside he))
    le_rfl (show u₁-3+1 ≤ u₁-2 by have := hh.low;omega) h₀ hr (hl.trans (by decide)) hμ hk₀ hk' hτ
    (one_ne_zero : (1:Polynomial E)≠0) (fun z hzi _ ν hν f hfx hder hcopies hne =>
      (hSet.points z hzi).no_gain (isAlgebraic_algebraMap _) hν (good h₀ hfx).1.ne_zero hne
        (hg f hfx hder hcopies)) hslant
  rw [Polynomial.natDegree_one,Nat.cast_zero,zero_add] at hsum
  exact hcost.not_ge (hsum.trans htoll)

end Direct18
end Aster71.Swell
end
end

/- StemVault19 -/
section
/-! Adapts BrVault19 using the extended leading coefficient estimate with the three-axis degree cut.
The ledger proof follows EightWindow18, MoveInterpolate18, MoveApply18,
and MovePlan18. The slant bound is from SlideMotion19 / SlideSelect19. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Swell.StemLedger19
open Contact Banner
variable {b u g p i j : ℕ} {row : Lane18}

def test (dep σ price : ℕ) (o : Tiers) (row : Lane18) (b u a w l e p : ℕ) : Bool :=
  decide (0<e ∧ 12*b*a<2130706433 ∧ l<4000000) &&
  Ledger18.test o (StemBill19.nodeTest19 σ price row b u a w l e p)
    (fun k => (l-k)*Brunn18.na78 b u a w (k+1) dep)
    (Direct18.initial a w b u l) l (Angular18.last 6 row.q u w)

end Aster71.Swell.StemLedger19
end


set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.MarkMove18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open Banner Raw Divisor18 StemLedger19
open scoped Classical
local notation "Coord" => Fin 4
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {φ : MvPolynomial Coord E →ₐ[E] Φ} {P₀ : MvPolynomial Coord E}
  {d₀ : Derivation ℤ E E} {δ₀ : Derivation ℤ Φ Φ}
  {a b u w n i p l j m e c d : ℕ} {f h : Polynomial Φ} {V : Submodule E (Polynomial Φ)}
  {o : Tiers} {row : Lane18}



variable {q trim : ℕ}

variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [Infinite E] [CharP Φ 2130706433]
  {R H : Form k} {D : Polynomial k} {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
  {π : Labels k →ₗ[k] Labels k} {δ : ℕ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

variable {χ : ι → ℕ} {r t : ℕ} {fee : Bill}
variable {dep σ price : ℕ}
theorem stem_interpolate {x : Fin 4 → E} (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (S : Axis k) (hlarge : w≤a) (hsmall : w-Raw.index H ≤ a-H.totalDegree)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hχ : ∀ i,χ i≤r) (hφ : principal φ (toE H)) (hr : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 (toE H)) ≠ 0) (hd : Follows φ (toE H) d₀ δ₀)
    (hv : (toE H).totalDegree<2130706433)
    (hg : 0 < (toE H).degreeOf 3) (hdeep : Brunn18.naq5 φ δ₀ dep) (hx : eval x (toE H)=0) (hse : eval x (pderiv 3 (toE H))≠0)
    (hb' : H.totalDegree≤42) (hu : 0 < Raw.index H)
    (hQ : width (toE H) ≤ row.q) (hcheck : test dep σ price o row H.totalDegree (Raw.index H) a w l e p=true)
    (hM : Funding H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
      D.natDegree n o.cap (∑ i,μ i) (∑ i,χ i) fee) :
    ∃ i y, StemBill19.nodeTest19 σ price row H.totalDegree (Raw.index H) a w l e p i y=true ∧
      ∃ h∈towerSpace φ pin msg (fun i => m-e*(μ i+t*χ i)) H D (S.swap l) l a w (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a) y,
      h∈roof φ l a w (w+1) ∧ h≠0 ∧ Guarded E δ₀ h i := by
  have h₁ := ledger_forbid hh hD S hf hc hχ hφ hM
  have hne : (toE H)≠0 := base_ne hh.prime.ne_zero
  have h₂ : (toE H).totalDegree≤a := (base_degree _).le.trans hM.bounds.1
  have h₃ : idx (toE H)≤w := (base_index _).le.trans hM.bounds.2.1
  have h₄ : w-idx (toE H)≤a-(toE H).totalDegree := by rw [base_degree,base_index]; exact hsmall
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hcheck
  obtain ⟨⟨he,hc',hl⟩,hcheck⟩ := hcheck
  have hsm : 12*(toE H).totalDegree*a<2130706433 := by rwa [base_degree]
  have htest : StemBill19.nodeTest19 σ price row H.totalDegree (Raw.index H) a w l e p
      (Angular18.last 6 row.q (Raw.index H) w) o.z=true := by
    have htest := hcheck
    simp only [Ledger18.test,Bool.and_eq_true] at htest
    exact htest.1.1
  have hpos : 0<Angular18.last 6 row.q (Raw.index H) w := by
    simp only [StemBill19.nodeTest19,Bool.and_eq_true,decide_eq_true_eq] at htest
    exact htest.1.1
  refine Flux18.trimmed (P:=fun i h => Guarded E δ₀ h i)
    ?_ hcheck ?_ ?_ h₁
  · rw [roof,palette_dim,Angle18.rank_main hφ hne h₂ h₃ hlarge h₄,base_degree,base_index]
    exact le_rfl
  · intro i y hnode S hs hbad
    have hi : 0 < i := by
      simp only [StemBill19.nodeTest19,Bool.and_eq_true,decide_eq_true_eq] at hnode
      exact hnode.1.1
    have hh' := Brunn18.nbh8 hφ hr hn hd hg hdeep hx hse
      (by rwa [base_degree]) (by rwa [base_index])
      hlarge h₂ h₃ hi hl hsm hs hbad
    rwa [base_degree,base_index] at hh'
  intro h h₀ hz
  by_contra hbad
  rw [mul_assoc] at hsm
  have hv₀ := Divisor18.witness hφ hr hn hd hv (by omega) (single φ δ₀) hz h₀ hbad
  exact Angular18.endpoint (d:=6) (u:=Raw.index H) hφ hr hn hQ h₀ hz
    (by simpa only [Angular18.many,lt_self_iff_false,false_and,ite_false] using hv₀)

end Aster71.Swell.MarkMove18


set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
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

open Lane18
variable {I₀ : Finset K} {row : Lane18} {loss : ℕ} {o : Tiers}


namespace MarkMove18
open StemLedger19
open Deck
variable {δ₀ : Derivation ℤ Φ Φ}
variable {dep σ price : ℕ}
theorem stem_forbid {χ : I → ℕ} {fee : Bill}
    (τ : JetTrace18 ρ fam D S)
    (hσ : 2≤σ)
    (hmint : ∀ v : K → Gauge.Scale Φ,(∀ z∈I₀,Gauge.Local (v z) φ.toRingHom (jets z)) →
      Stem19.Mint φ I₀ v σ price)
    (hA : Atom R H) (h : Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
    (g : MidConcrete k fam jets) (hR : ShortEq k (toE H))
    (hφ : principal φ (toE H)) (hf : Fractions φ.toRingHom)
    (hs : I₀ ⊆ hits fam jets H)
    (he : ∀ z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
    (ht₀ : 1<I₀.card)
    (ht : 2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
    (hd : Follows φ (toE H) g.d δ₀)
    (hrun : Runs18 (toE H) g.d jets I₀ row.s row.t)
    (hdg : 3 ≤ (toE H).degreeOf 3) (hub : (toE H).degreeOf 3 ≤ 5)
    (hdeep : Brunn18.naq5 φ δ₀ dep) (hhz : row.hazard=2)
    (hbh : H.totalDegree≤42) (hu : 0 < Raw.index H)
    (hQ : width (toE H) ≤ row.q)
    (ok : Lane18.Allowed H.totalDegree (Raw.index H) row)
    (hcost : 1000000*((p:ℚ)+4)<I₀.card)
    (hp : test dep σ price o row H.totalDegree (Raw.index H) a w l e p=true)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (hχ : ∀ i,χ i≤r)
    (hη : DiscMark18.IsMark ρ fam I₀ χ n)
    (hf₀ : Funding H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
      D.natDegree n o.cap (∑ i,μ i) (∑ i,χ i) fee) : False := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  obtain ⟨_,_,hlarge,hsmall,_⟩ := hf₀.bounds
  have hsep : φ (pderiv 3 (toE H))≠0 := fun h₀ =>
    partial_out h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
  have hb : (toE H).totalDegree<2130706433 :=
    h.degree.le.trans_lt (h.small.trans_lt (by decide))
  obtain ⟨z,hz⟩ := h.nonempty
  obtain ⟨j,y,hnode,P,hP,hr,hne,hg⟩ := stem_interpolate hA τ.positive S hlarge hsmall
    hμ IRSProfile.card_index hχ hφ hf hsep hd hb (by omega) hdeep (h.vanishes _ hz) (he _ hz) hbh hu hQ hp hf₀
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hp
  refine Direct18.nd8C (ρ:=ρ) hσ hmint h g hrun ok hφ hf he ht₀ ht hR hd hcost hr hne hg hp.1.1 hp.1.2.2 hnode τ.tight ?_
  intro z hz
  have heq : (toE H).degreeOf 3=H.degreeOf 3 := by
    rw [degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
  rw [heq] at hdg hub
  exact stair_slide19 τ (.inr ⟨hhz,by omega⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz)


end MarkMove18
end Aster71.Swell
end

set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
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

open Lane18
variable {I₀ : Finset K} {row : Lane18} {loss : ℕ} {o : Tiers}


namespace MarkMove18
open StemLedger19
open Deck
variable {δ₀ : Derivation ℤ Φ Φ}

variable {dep σ price : ℕ}
def StemBurn (dep σ price b u L h n s U r p : ℕ) (row : Lane18) : Prop :=
  ∃ (a w l m e t : ℕ) (o : Tiers) (fee : Bill),
    StemLedger19.test dep σ price o row b u a w l e p=true ∧
    Funding b u a w l m e r t L h n o.cap s U fee

def shieldFee (b u σ : ℕ) :=
  (118023^2*Tests.mv b u (originRate b u) ((σ+2)^2) (8*(σ+1)+2)+719)/720

theorem shieldFee_spec (b u σ : ℕ) :
    mid_slice b u ((σ+2)^2) (8*(σ+1)+2) ≤ (shieldFee b u σ:ℚ) := by
  let q := Tests.mv b u (originRate b u) ((σ+2)^2) (8*(σ+1)+2)
  have h : 118023^2*(q:ℚ) ≤ 720*(shieldFee b u σ:ℚ) := by
    exact_mod_cast (show 118023^2*q ≤ 720*shieldFee b u σ by unfold shieldFee q;omega)
  unfold q at h
  rw [Tests.mv_eq (show 33*vRate u ≤ originRate b u from le_max_left ..)] at h
  unfold mid_slice
  linarith only [h]

theorem shieldFee_sub {P Q : MvPolynomial Coord E} {b u m : ℕ}
    (h : Full fam jets P b u I₀) (g : MidConcrete k fam jets)
    (hn : ¬P∣Q) (hQ₀ : Q.totalDegree ≤ (σ+2)^2)
    (hQ₁ : weightedTotalDegree Fin.val Q ≤ 8*(σ+1)+2)
    (hh : shieldFee b u σ + m < (clearSet P jets I₀).card) :
    m < (visible P Q jets I₀).card := by
  let U := (clearSet P jets I₀).filter fun z => eval (jets z) Q=0
  have hu : U.card ≤ shieldFee b u σ := by
    by_cases he : U.Nonempty
    · have hi : U ⊆ I₀ := (filter_subset ..).trans (filter_subset ..)
      apply (Nat.cast_le (α:=ℚ)).mp
      refine le_trans ?_ (shieldFee_spec b u σ)
      exact (h.restrict hi he).mid_intersection g.toMidSetup (flat_mem.mpr ⟨hQ₀,hQ₁⟩)
        hn (fun z hz => (mem_filter.mp hz).2)
    rw [not_nonempty_iff_eq_empty.mp he,card_empty]
    exact Nat.zero_le _
  have hv : U.card+(visible P Q jets I₀).card = (clearSet P jets I₀).card :=
    card_filter_add_card_filter_not (s:=clearSet P jets I₀) (fun z => eval (jets z) Q=0)
  omega

def StemPlan (dep σ price b u N L h n s U r : ℕ) : Prop :=
  ∃ (p : ℕ) (row : Lane18), Lane18.Allowed b u row ∧
    Grant18 b u N p 0 ∧ Grant18 b u N (p+1) (shieldFee b u σ) ∧
    StemBurn dep σ price b u L h n s U r p row ∧
    row.q=u ∧ row.hazard=2 ∧ 2*(b-1)≤row.s ∧ 2*(u-3)+1≤row.t

variable {mult top : ℕ}
variable {χ : I → ℕ} {N : ℕ}
local notation "active" => clearSet (toE H) jets (hits fam jets H)
theorem stem_solo [IsAlgClosed k] [CharP Φ 2130706433] {extra steps limit : ℕ}
    (hσ : 2≤σ) (hσ₀ : σ≤96) (ticket : Ticket18 (σ+1) σ 1 price extra steps limit)
    (hsmall : Stem19.Small k φ δ₀ σ) (fit : Contact.Fits fam 132178)
    (τ : JetTrace18 ρ fam D S)
    (hh : Raw.Rich fam jets R H N) (g : MidConcrete k fam jets)
    (hφ : principal φ (toE H)) (hf : Fractions φ.toRingHom)
    (hd : Follows φ (toE H) g.d δ₀)
    (hdg : 3 ≤ (toE H).degreeOf 3) (hub : (toE H).degreeOf 3 ≤ 5)
    (hdeep : Brunn18.naq5 φ δ₀ dep) (hbh : H.totalDegree≤42) (hu : 0 < Raw.index H)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hχ : ∀ i,χ i≤r) (hmark : Mark ρ fam χ n)
    (hplans : StemPlan dep σ price H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
      D.natDegree n (∑ i,μ i) (∑ i,χ i) r)
    (hj : j≤1100000000)
    (hh₁ : altitude (131071+D.natDegree) H ≤ j) : False := by
  obtain ⟨p,row,hok,hc,hc',⟨a,w,l,m,e,t,o,fee,hcheck,hfund⟩,hq,hz,hs',ht'⟩ := hplans
  have hsep : φ (pderiv 3 (toE H))≠0 := fun h₀ =>
    partial_out hh.full.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
  obtain ⟨Q,hQ,hQ₀,hQ₁,hmint⟩ := Stem19.exposed hsmall g fit hφ hsep hd hσ hσ₀ ticket
  have hv := shieldFee_sub hh.full g (mt (hφ Q).mpr hQ) hQ₀ hQ₁
    (hc'.regular hh.full g.toMidSetup hh.large)
  have hs : visible (toE H) Q jets (hits fam jets H) ⊆ hits fam jets H :=
    (filter_subset ..).trans (filter_subset ..)
  obtain ⟨T,hT,hcard,hmark'⟩ := hmark _ (hs.trans hh.full.inside) _ hv
  have hv' : 0+1000000*(p+4)<T.card :=
    by rw [zero_add];exact (Nat.mul_lt_mul_of_pos_left (show p+4<p+1+4 by omega) (by decide : 0<1000000)).trans_le hcard
  have ht := hc.large.trans_lt hv'
  have h' := hh.full.restrict (hT.trans hs) (card_pos.mp (lt_trans (by decide) ht))
  have hR : ShortEq k (toE H) :=
    (polyBox_map (E:=E) (altitude_iff.mp hh₁)).short hj ((base_degree H).le.trans hh.full.small)
  have he : ∀ z∈T,eval (jets z) (pderiv 3 (toE H))≠0 :=
    fun _ hz => (mem_filter.mp (mem_filter.mp (hT hz)).1).2

  have hweight : WeightCap Fin.val (Raw.index H) (toE H) := Finset.sup_le_iff.mp h'.index.le
  have hl : Law (toE H) 3 H.totalDegree (Raw.index H) :=
    ⟨h'.degree.le,hweight,fun i _ => by omega⟩
  have hrun : Runs18 (toE H) g.d jets T row.s row.t := by
    exact Runs18.ordinary (g.jets_at h'.inside) h'.vanishes he hl
      (hok.positive.trans hok.spacing) hs' ht'
  rw [zero_add] at hv'
  have hQ : width (toE H) ≤ row.q := hq.symm ▸ (width_bound _).trans hh.full.index.le
  have hms := hmint h' (fun z hz => (mem_filter.mp (hT hz)).2) he
    ((by decide : 1<10000000000000000).trans ht)
    (hc.smooth.trans_lt (by rwa [zero_add])) hR
  exact stem_forbid τ hσ hms hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide : 1<10000000000000000).trans ht)
    (hc.smooth.trans_lt (by rwa [zero_add])) hd hrun hdg hub hdeep hz hbh hu hQ hok (by exact_mod_cast hv')
    hcheck hμ hχ hmark' hfund

end MarkMove18
end Aster71.Swell
end

end

/- StemLimit19 -/
section
/-! Three geometric prices when no small graph is available. The branch
at weight three uses the auxiliary dimensions from BrDeep19 scaled by 3/2. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
variable {a b u w m l d j r σ k : ℕ}

def thirdW (u w m : ℕ) := max 1 (u*(u*(w+3)-9*m))
def thirdA (b u a w m d : ℕ) :=
  max (thirdW u w m + 1) (u^2*(a+3)+9*b*m-(3+3*d)*u*m)
def thirdRaw (b u a w m d : ℕ) :=
  let A := thirdA b u a w m d
  let W := thirdW u w m
  (slope b u A W (a+3) (w+3)-m*gain d 3 A W)^3 / (216*volume b u A W ^ 2)

theorem Limit.thirdPrice (h : Limit b u d 3 m a w r) (hu : 0<u) :
    r ≤ thirdRaw b u a w m d := by
  let W := thirdW u w m
  let A := thirdA b u a w m d
  have hw : 0<W := lt_of_lt_of_le (by decide : 0<1) (le_max_left _ _)
  have ha : W<A := Nat.lt_of_succ_le (le_max_left _ _)
  have h₁ : 11*u*W^3 < 18*u*A*W^2 := by
    rw [pow_succ W 2]
    have hx := Nat.mul_lt_mul_of_pos_right ha (show 0<11*u*W^2 by positivity)
    have hy := Nat.mul_le_mul_right (u*A*W^2) (by decide : 11≤18)
    nlinarith only [hx,hy]
  have hv : 0 < volume b u A W := Nat.sub_pos_of_lt (h₁.trans_le (Nat.le_add_right _ _))
  apply (Nat.le_div_iff_mul_le (show 0<216*volume b u A W^2 by positivity)).mpr
  convert h A W hw ha using 1
  ring

def adjust (σ d u r : ℕ) := max d (σ+2-u/3*r)
def lastRate (σ d u : ℕ) := (σ+1-d)/(u/3)+1

def prices (F : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (prices F n) (F (n+1))

theorem prices_include (F : ℕ → ℕ) (h : 0<r) (h₁ : r≤k) : F r ≤ prices F k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [prices]
    rcases h₁.eq_or_lt with h₂|h₂
    · rw [h₂]; exact le_max_right _ _
    exact le_max_of_le_left (ih (by omega))

def lookup (b u a w m l d σ r : ℕ) :=
  (l+1-r*m)*nb6Q b u a w m (adjust σ d u r) 2

def stemCut (b u a w m l d σ : ℕ) :=
  max ((l+1-m)*max (thirdRaw b u a w m d) (wideRaw b u a w m))
    (prices (lookup b u a w m l d σ) (lastRate σ d u))

theorem shrink (hu : 3≤u) (rd : d≤j) (hj : σ+2≤j+u/3*r) :
    adjust σ d u (min r (lastRate σ d u)) ≤ j := by
  unfold adjust lastRate
  refine max_le rd ?_
  by_cases h : r ≤ (σ+1-d)/(u/3)+1
  · rw [min_eq_left h];omega
  rw [min_eq_right (by omega)]
  have hh : σ+1-d < u/3*((σ+1-d)/(u/3)+1) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0<u/3)).mp (Nat.lt_succ_self _) |>.trans_eq (mul_comm ..)
  omega
end Aster71.Banner.Brunn18
end
end

/- StemRows19 -/
section
/-! A common stationary divisor supplies a short graph unless
the principal equation pays one of the three prices in StemLimit19. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3300000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18 Raw Contact
open Census Koala73.Geometry Koala73.Loom Plane Plane.BM18 Pool Gauge Deck
open scoped Classical
local notation "Coord" => Fin 4
variable {k E Φ : Type} [Field k] [Field E] [Field Φ] [Algebra E Φ]
    [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E] [CharP Φ 2130706433]
    {φ : Four E →ₐ[E] Φ} {H R : Form k} {x : Coord → E}
    {d₀ : Derivation ℤ E E} {δ : Derivation ℤ Φ Φ}
    {f : Φ[X]} {P : Polynomial (Three E)}
    {a b u w m l d j r σ k₀ i h n : ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

variable [Fact (Irreducible f)]
theorem avoid_small (hsmall : ¬ Stem19.Small k φ δ σ) (hs : σ≤96)
    (hh : Atom R H) (hp : principal φ (toE H)) (hr : 0<H.degreeOf 3)
    (hu : H.degreeOf 3 ≤ u/3)
    (hm : f.Monic) (hz : coeffDer δ f=0)
    (hi : Transcendental (base φ 2) (f.coeff i))
    (hP : Fundamental19 φ f P (H.degreeOf 3))
    (hw : MvPolynomial.weightedTotalDegree Fin.val (carry (rootValue E f) P) ≤ 2)
    (hpay : H.degreeOf 3*n+(w/3)*altitude h H ≤ 1100000000*m) (hpos : 0<m)
    (hdiv : ∃ g∈physically k l a w h n, project k φ g≠0 ∧ f^m∣project k φ g) :
    σ+2 ≤ (carry (rootValue E f) P).totalDegree + u/3*f.natDegree := by
  by_contra! h
  have hsize := hP.upper.trans (Nat.mul_le_mul_right f.natDegree hu)
  have hx : P.natDegree < 2130706433 := by omega
  obtain ⟨g,hg,hg₀,hg₁⟩ := hdiv
  obtain ⟨F,c,hc,he,hF⟩ := hP.nuB6 hh hp hr hx hg hg₀ hg₁ hpos
  have ht := rootValue_transcendental hm hi
  obtain ⟨hF',hd,hD,hW⟩ := Stem19.scale hP hc he
    (fun j => carry_total (P:=P) ht j) (Stem19.from_carry ht hw)
  refine hsmall ⟨f,inferInstance,F,_,_,_,hF',hm,hz,hi,hD,hW,by omega,hF.trans ?_⟩
  exact Nat.div_le_of_le_mul (by rwa [mul_comm m 1100000000])

theorem stem_rows
    (hsmall : ¬ Stem19.Small k φ δ σ) (hσ : σ≤96)
    (hh : Atom R H) (hp : principal φ (toE H)) (hf : Fractions φ.toRingHom)
    (hn : φ (MvPolynomial.pderiv 3 (toE H))≠0)
    (hdeep : naq5 φ δ d)
    (hx : MvPolynomial.eval x (toE H)=0) (hs : MvPolynomial.eval x (MvPolynomial.pderiv 3 (toE H))≠0)
    (hu : 3 ≤ Raw.index H) (hr : 0<H.degreeOf 3)
    (hub : H.degreeOf 3 ≤ Raw.index H/3)
    (hm : f.Monic) (hz : coeffDer δ f=0) (hi : Transcendental (base φ 2) (f.coeff i))
    (hpay : H.degreeOf 3*n+(w/3)*altitude h H ≤ 1100000000*m) (hpos : 0<m)
    (hdiv : ∃ g∈physically k l a w h n, project k φ g≠0 ∧ f^m∣project k φ g) :
    (l+1-f.natDegree*m)*rows φ (f^m) a w ≤
       stemCut H.totalDegree (Raw.index H) a w m l d σ := by
  have hdeg : (toE H).degreeOf 3=H.degreeOf 3 := by
    rw [MvPolynomial.degreeOf,MvPolynomial.degreeOf,
      MvPolynomial.degrees_map_of_injective _ (IsFractionRing.injective ..)]
  obtain ⟨P,hP⟩ := ncn3 hp hf hn hdeg hr hm
  let τ := MvPolynomial.aeval (R:=RootBase E f)
    (fun i : Fin 3 => algebraMap Φ (AdjoinRoot f) (first φ i))
  have hτ : ∀ i,τ (MvPolynomial.X i)=algebraMap Φ (AdjoinRoot f) (first φ i) :=
    fun i => MvPolynomial.aeval_X _ i
  have ht' := rootValue_transcendental hm hi
  let F := carry (rootValue E f) P
  have hF : F≠0 ∧ ∀ Q, τ Q=0 ↔ F∣Q := nb9f hτ ht' hP
  have he : 1≤F.degreeOf 2 := by
    by_contra! hx'
    apply hP.prime.ne_zero
    apply vanishes_without_X hp hn (root_transcendental hm hi) ((hP.vanishes _).mpr (dvd_refl _))
    intro j
    apply Nat.eq_zero_of_le_zero
    exact (carry_degree (P:=P) ht' j 2).trans (by change F.degreeOf 2≤0;omega)
  have ht : Transcendental E (AdjoinRoot.root f) :=
    Transcendental.restrictScalars (algebraMap E (base φ 2)).injective (root_transcendental hm hi)
  have hh' : (toE H)≠0 := fun h => hn (by rw [h,map_zero,map_zero])
  have h₀ := wtLast F
  have hu' : 0 < Raw.index H := by omega
  have hn' := (Fact.out : Irreducible f).natDegree_pos
  have hmul : l+1-f.natDegree*m ≤ l+1-m := Nat.sub_le_sub_left
    (Nat.le_mul_of_pos_left m hn') _
  have hrole (d' j' : ℕ) (hd' : d' ≤ F.totalDegree)
      (hj' : j' ≤ MvPolynomial.weightedTotalDegree Fin.val F) :
      Limit H.totalDegree (Raw.index H) d' j' m a w (rows φ (f^m) a w) := by
    rw [←base_degree (E:=E),←base_index (E:=E)]
    exact limit_rows hp hh' hf hx hs ht hτ hF.1 hF.2 hd' hj'
  unfold stemCut
  by_cases hg' : F.degreeOf 2 = 1
  · rcases hdeep hm hz hi hτ hF hg' with h₁|h₁
    · by_cases h₃ : 3≤MvPolynomial.weightedTotalDegree Fin.val F
      · refine le_max_of_le_left (Nat.mul_le_mul hmul (le_max_of_le_left ?_))
        exact (hrole d 3 h₁ h₃).thirdPrice hu'
      let t := min f.natDegree (lastRate σ d (Raw.index H))
      have ht₀ : 0<t := lt_min hn' (Nat.succ_pos _)
      have hcut := avoid_small hsmall hσ hh hp hr hub hm hz hi hP
        (show MvPolynomial.weightedTotalDegree Fin.val F≤2 by omega) hpay hpos hdiv
      have ha := shrink hu h₁ hcut
      apply le_max_of_le_right
      refine le_trans ?_ (prices_include _ ht₀ (min_le_right ..))
      exact Nat.mul_le_mul (Nat.sub_le_sub_left (Nat.mul_le_mul_right m (min_le_left ..)) _)
        ((hrole _ 2 ha (by omega)).nc0K hu')
    refine le_max_of_le_left (Nat.mul_le_mul hmul (le_max_of_le_right ?_))
    exact (hrole 2 4 h₁.1 h₁.2).wideCost hu'
  have h₂ := MvPolynomial.degreeOf_le_totalDegree F 2
  refine le_max_of_le_left (Nat.mul_le_mul hmul (le_max_of_le_right ?_))
  exact (hrole 2 4 (by omega) (by omega)).wideCost hu'
end Aster71.Banner.Brunn18
end
end

/- StemLayer19 -/
section
/-! Retain an actual coefficient lift in FluxClear18 before applying the
common divisor estimate in BrDeep19. -/
set_option autoImplicit false
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Banner.Brunn18
open Polynomial Finset Module Divisor18 Raw Contact
open Census Koala73.Geometry Koala73.Loom Plane Plane.BM18 Pool Gauge Deck
open scoped Classical
local notation "Coord" => Fin 4
variable {K E Φ : Type} [Field K] [Field E] [Field Φ] [Algebra E Φ]
    [Algebra (Polynomial K) E] [IsFractionRing (Polynomial K) E]
    {φ : Four E →ₐ[E] Φ} {H R : Form K} {x : Coord → E}
    {d₀ : Derivation ℤ E E} {δ : Derivation ℤ Φ Φ}
    {V : Submodule E (Polynomial Φ)}
    {a b u w m l d j r σ k i h n : ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial K) E)

def Witness (K : Type) [Field K] [Algebra (Polynomial K) E] (φ : Four E →ₐ[E] Φ)
    (l a w h n : ℕ) (V : Submodule E (Polynomial Φ)) : Prop :=
  (∃ P ∈ V, P ≠ 0) → ∃ g∈physically K l a w h n, project K φ g∈V ∧ project K φ g≠0

def stemBill (b u a w l k d σ : ℕ) :=
  if 5*(357679*a)+(w/3)*10000000 ≤ 1100000000*(k+1)
    then stemCut b u a w (k+1) l d σ
    else (l-k)*na78 b u a w (k+1) d

theorem layer_bound [Infinite E] [CharP Φ 2130706433]
    (hsmall : ¬ Stem19.Small K φ δ σ) (hσ : σ≤96)
    (hh : Atom R H) (hp : principal φ (toE H)) (hf : Fractions φ.toRingHom)
    (hn : φ (MvPolynomial.pderiv 3 (toE H))≠0) (hd : Follows φ (toE H) d₀ δ)
    (hdeep : naq5 φ δ d) (hx : MvPolynomial.eval x (toE H)=0)
    (hs : MvPolynomial.eval x (MvPolynomial.pderiv 3 (toE H))≠0)
    (hb' : H.totalDegree≤42) (hu : 3 ≤ Raw.index H) (hu' : Raw.index H≤17)
    (hr : 0<H.degreeOf 3) (hub : H.degreeOf 3 ≤ Raw.index H/3)
    (ha : w≤a) (hba : H.totalDegree≤a) (huw : Raw.index H≤w)
    (hk : 0<k) (hl : l<4000000) (ht : 12*H.totalDegree*a<2130706433)
    (hcap : n≤357679*a) (hL : altitude h H≤10000000)
    (hv : V≤roof φ l a w (w+1)) (hwit : Witness K φ l a w h n V)
    (hbad : ∀ P∈V,P≠0 → ¬Gauge.Guarded E δ P k) :
    finrank E V ≤ stemBill H.totalDegree (Raw.index H) a w l k d σ := by
  have hb₀ := base_degree (E:=E) H
  have hu₀ := base_index (E:=E) H
  unfold stemBill
  split
  case isFalse =>
    have hg : 0 < (toE H).degreeOf 3 := by
      rwa [MvPolynomial.degreeOf,MvPolynomial.degrees_map_of_injective _ (IsFractionRing.injective ..)]
    have h₁ := nbh8 hp hf hn hd hg hdeep hx hs
      (by rwa [hb₀]) (by rw [hu₀];omega) ha (by rwa [hb₀]) (by rwa [hu₀]) hk hl
      (by rwa [hb₀]) hv hbad
    rwa [hb₀,hu₀] at h₁
  rename_i hpay
  have hcharge : H.degreeOf 3*n+(w/3)*altitude h H ≤ 1100000000*(k+1) :=
    (Nat.add_le_add (Nat.mul_le_mul (by omega : H.degreeOf 3≤5) hcap)
      (Nat.mul_le_mul_left _ hL)).trans hpay
  letI : Module.Finite E V := Submodule.finiteDimensional_of_le hv
  have hl' (P) (hP : P ∈ V) : natDegree P ≤ l := (mem_palette.mp (hv hP)).1
  by_cases hv' : ∃ P ∈ V, P ≠ 0
  · obtain ⟨P,hP,hz,hdiv⟩ := common hk (show l<2130706433 by omega) hl' hv'
    have hu₁ := hbad P hP hz
    unfold Guarded at hu₁
    push Not at hu₁
    obtain ⟨f,hf',he,hm,i,hi⟩ := hu₁
    obtain ⟨hir,hm',_⟩ := good hz hf'
    letI : Fact (Irreducible f) := ⟨hir⟩
    have hd' : δ (f.coeff i)=0 := by rw [←coeffDer_coeff,he,Polynomial.coeff_zero]
    have ht' : Transcendental (base φ 2) (f.coeff i) := fun ha' =>
      hi (constant_of_fixed hp hf hn hd (by rw [hb₀];omega)
        (ribbon_total hf hz hf' (hv hP) i) (copies_pos hf') (by rw [hb₀];nlinarith) ha' hd')
    have ht₂ : f.natDegree*(k+1)-1 < (f^(k+1)).natDegree := by
      rw [natDegree_pow,mul_comm (k+1)]
      have h₀ := Irreducible.natDegree_pos hir
      exact Nat.sub_lt (by positivity) (by decide)
    have hleader := leader_narrow (Q:=face φ a w) ht₂ hl' (hdiv f hf' hm)
      (fun P hP => (mem_palette.mp (hv hP)).2)
    obtain ⟨g,hg,hv₀,hg₀⟩ := hwit hv'
    rw [show l-(f.natDegree*(k+1)-1) = l+1-f.natDegree*(k+1) by
      have h₀ := Irreducible.natDegree_pos hir
      have h₁ : 0<f.natDegree*(k+1) := by positivity
      omega] at hleader
    exact hleader.trans (stem_rows hsmall hσ hh hp hf hn hdeep hx hs hu hr hub hm' he ht'
      hcharge (Nat.succ_pos _) ⟨g,hg,hg₀,hdiv f hf' hm _ hv₀⟩)
  push Not at hv'
  have hz : V=⊥ := eq_bot_iff.mpr fun P h => by rw [hv' P h];exact Submodule.zero_mem _
  subst V
  simp
end Aster71.Banner.Brunn18
end
namespace Aster71.Swell.Flux18
open Finset Module Contact Banner Biv Raw Deck
open scoped Classical
local notation "Coord" => Fin 4
variable {k E Φ ι : Type} [Field k] [Field E] [Field Φ] [Algebra E Φ]
    [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
    {φ : MvPolynomial Coord E →ₐ[E] Φ} {H : Form k} {D : Polynomial k}
    {π : Labels k →ₗ[k] Labels k} {pin msg : ι → k} {μ : ι → ℕ}
    {o : Tiers} {N : ℕ → ℕ → Bool} {L : ℕ → ℕ} {P : ℕ → Polynomial Φ → Prop}
    {a w b l t d n y : ℕ}
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

theorem witnessed
    (hr : finrank E (roof φ l a w (w+1)) ≤ b)
    (htest : Ledger18.test o N L b l t=true)
    (hbound : ∀ i y, N i y=true → ∀ U : Submodule E (Polynomial Φ),U≤roof φ l a w (w+1) →
       Brunn18.Witness k φ l a w d n U → (∀ h∈U,h≠0 → ¬P i h) → finrank E U ≤ L i)
    (hend : ∀ h∈roof φ l a w (w+1),h≠0 → P t h)
    (hp : YClip18.Ledger φ pin msg μ H D π l a w d n y o.cap → False) :
    ∃ i y, N i y=true ∧ ∃ h∈towerSpace φ pin msg μ H D π l a w d n y,
      h∈roof φ l a w (w+1) ∧ h≠0 ∧ P i h := by
  let W := fun r => towerSpace φ pin msg μ H D π l a w d n r
  have hw : Antitone W := by
    intro i j hij
    exact slower hij
  have hle (r : ℕ) : W r ≤ roof φ l a w (w+1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h,hh,rfl⟩
    exact project_cap φ (physically_le (archive_le hh.1))
  have hfin (r : ℕ) : Module.Finite E (W r) := Submodule.finiteDimensional_of_le (hle r)
  simp only [Ledger18.test,Bool.and_eq_true,decide_eq_true_eq] at htest
  obtain ⟨⟨ht,hpath⟩,hcost⟩ := htest
  by_contra! hbad
  have hwitness (r : ℕ) : Brunn18.Witness k φ l a w d n (W r) := by
    rintro ⟨P,hP,hz⟩
    by_contra! he
    apply hz
    have hle' : W r ≤ ⊥ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨g,hg,rfl⟩
      exact (he _ (archive_le hg.1) (enters hg))
    exact (hle' hP)
  have hc : ∀ i y, N i y=true → finrank E (W y) ≤ L i :=
    fun i y h => hbound i y h _ (hle y) (hwitness y) (fun v hv he => hbad i y h v hv (hle _ hv) he)
  have hi := (Submodule.finrank_mono (hle 0)).trans hr
  have hsum := (Ledger18.integrate hfin hw hi hpath hc).2.trans hcost
  rw [Nat.Ico_zero_eq_range] at hsum
  refine hp ⟨o.z,_,hsum,?_,?_⟩
  · intro r _ U hu _ _
    letI := hfin r
    exact Submodule.finrank_mono hu
  intro h hh h₀
  by_contra hn
  exact hbad t _ ht _ hh h₀ hn (hend _ h₀ hn)

end Aster71.Swell.Flux18

end

/- StemFar19 -/
section
/-! Adapts BrVault19 using the extended leading coefficient estimate with the three-axis degree cut.
The ledger proof follows EightWindow18, MoveInterpolate18, MoveApply18,
and MovePlan18. The slant bound is from SlideMotion19 / SlideSelect19. -/
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
noncomputable section
namespace Aster71.Swell.StemFar19
open Contact Banner
variable {b u g p i j : ℕ} {row : Lane18}

def test (dep σ : ℕ) (o : Tiers) (row : Lane18) (b u a w l e p : ℕ) : Bool :=
  decide (0<e ∧ 12*b*a<2130706433 ∧ l<4000000) &&
  Ledger18.test o (Ridge19.nodeTest19 row b u a w l e p)
    (fun k => Brunn18.stemBill b u a w l k dep σ)
    (Direct18.initial a w b u l) l (Angular18.last 6 row.q u w)

end Aster71.Swell.StemFar19
end


set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
namespace Aster71.Swell.MarkMove18
open Finset Module Biv Contact Census Plane Pool Deck Gauge MvPolynomial Koala73.Geometry Koala73.Loom
open Banner Raw Divisor18 StemFar19
open scoped Classical
local notation "Coord" => Fin 4
variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {φ : MvPolynomial Coord E →ₐ[E] Φ} {P₀ : MvPolynomial Coord E}
  {d₀ : Derivation ℤ E E} {δ₀ : Derivation ℤ Φ Φ}
  {a b u w n i p l j m e c d : ℕ} {f h : Polynomial Φ} {V : Submodule E (Polynomial Φ)}
  {o : Tiers} {row : Lane18}



variable {q trim : ℕ}

variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [Infinite E] [CharP Φ 2130706433]
  {R H : Form k} {D : Polynomial k} {ι : Type} [Fintype ι] {pin msg : ι → k} {μ : ι → ℕ}
  {π : Labels k →ₗ[k] Labels k} {δ : ℕ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

variable {χ : ι → ℕ} {r t : ℕ} {fee : Bill}
variable {dep σ : ℕ}
theorem far_interpolate {x : Fin 4 → E} (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hσ : σ≤96) (hsmall₀ : ¬ Stem19.Small k φ δ₀ σ) (hmA : m≤2*a)
    (hlimit : altitude (131071+D.natDegree) H ≤ 10000000)
    (hτ : D.natDegree≤1107) (hu₀ : 3 ≤ Raw.index H) (hu₁ : Raw.index H≤17)
    (S : Axis k) (hlarge : w≤a) (hsmall : w-Raw.index H ≤ a-H.totalDegree)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hχ : ∀ i,χ i≤r) (hφ : principal φ (toE H)) (hr : Fractions φ.toRingHom)
    (hn : φ (pderiv 3 (toE H)) ≠ 0) (hd : Follows φ (toE H) d₀ δ₀)
    (hv : (toE H).totalDegree<2130706433)
    (hg : 0 < (toE H).degreeOf 3) (hdeep : Brunn18.naq5 φ δ₀ dep) (hx : eval x (toE H)=0) (hse : eval x (pderiv 3 (toE H))≠0)
    (hb' : H.totalDegree≤42) (hu : 0 < Raw.index H)
    (hQ : width (toE H) ≤ row.q) (hcheck : test dep σ o row H.totalDegree (Raw.index H) a w l e p=true)
    (hM : Funding H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
      D.natDegree n o.cap (∑ i,μ i) (∑ i,χ i) fee) :
    ∃ i y, Ridge19.nodeTest19 row H.totalDegree (Raw.index H) a w l e p i y=true ∧
      ∃ h∈towerSpace φ pin msg (fun i => m-e*(μ i+t*χ i)) H D (S.swap l) l a w (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H+t*n) m e+D.natDegree*a) y,
      h∈roof φ l a w (w+1) ∧ h≠0 ∧ Guarded E δ₀ h i := by
  have h₁ := ledger_forbid hh hD S hf hc hχ hφ hM
  have hne : (toE H)≠0 := base_ne hh.prime.ne_zero
  have h₂ : (toE H).totalDegree≤a := (base_degree _).le.trans hM.bounds.1
  have h₃ : idx (toE H)≤w := (base_index _).le.trans hM.bounds.2.1
  have h₄ : w-idx (toE H)≤a-(toE H).totalDegree := by rw [base_degree,base_index]; exact hsmall
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hcheck
  obtain ⟨⟨he,hc',hl⟩,hcheck⟩ := hcheck
  have hsm : 12*(toE H).totalDegree*a<2130706433 := by rwa [base_degree]
  have htest : Ridge19.nodeTest19 row H.totalDegree (Raw.index H) a w l e p
      (Angular18.last 6 row.q (Raw.index H) w) o.z=true := by
    have htest := hcheck
    simp only [Ledger18.test,Bool.and_eq_true] at htest
    exact htest.1.1
  have hpos : 0<Angular18.last 6 row.q (Raw.index H) w := by
    simp only [Ridge19.nodeTest19,Bool.and_eq_true,decide_eq_true_eq] at htest
    exact htest.1.1
  refine Flux18.witnessed (P:=fun i h => Guarded E δ₀ h i)
    ?_ hcheck ?_ ?_ h₁
  · rw [roof,palette_dim,Angle18.rank_main hφ hne h₂ h₃ hlarge h₄,base_degree,base_index]
    exact le_rfl
  · intro i y hnode S hs hwit hbad
    have hi : 0 < i := by
      simp only [Ridge19.nodeTest19,Bool.and_eq_true,decide_eq_true_eq] at hnode
      exact hnode.1.1
    have hr₀ : 0<H.degreeOf 3 := by
      rwa [degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)] at hg
    have hu₂ : H.degreeOf 3 ≤ Raw.index H/3 := by
      apply MvPolynomial.degreeOf_le_iff.mpr
      intro t ht
      have h₀ : Contact.ord t ≤ Raw.index H := Finset.le_sup (f:=Finsupp.weight Fin.val) ht
      rw [Contact.ord_eq] at h₀
      omega
    refine Brunn18.layer_bound hsmall₀ hσ hh hφ hr hn hd hdeep hx hse hb' hu₀ hu₁ hr₀ hu₂
      hlarge hM.bounds.1 hM.bounds.2.1 hi hl hc' ?_ hlimit hs hwit hbad
    unfold limitAt
    have h₀ := Nat.mul_le_mul_right 178286 hmA
    have h₁ := Nat.mul_le_mul_right a hτ
    omega
  intro h h₀ hz
  by_contra hbad
  rw [mul_assoc] at hsm
  have hv₀ := Divisor18.witness hφ hr hn hd hv (by omega) (single φ δ₀) hz h₀ hbad
  exact Angular18.endpoint (d:=6) (u:=Raw.index H) hφ hr hn hQ h₀ hz
    (by simpa only [Angular18.many,lt_self_iff_false,false_and,ite_false] using hv₀)

end Aster71.Swell.MarkMove18


set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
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

open Lane18
variable {I₀ : Finset K} {row : Lane18} {loss : ℕ} {o : Tiers}


namespace MarkMove18
open StemFar19
open Deck
variable {δ₀ : Derivation ℤ Φ Φ}
variable {dep σ : ℕ}
theorem far_forbid {χ : I → ℕ} {fee : Bill}
    (τ : JetTrace18 ρ fam D S)
    (hσ : σ≤96) (hsmall₀ : ¬ Stem19.Small k φ δ₀ σ) (hmA : m≤2*a)
    (hlimit : altitude (131071+D.natDegree) H ≤ 10000000)
    (hu₁ : Raw.index H≤17)
    (hA : Atom R H) (h : Full fam jets (toE H) H.totalDegree (Raw.index H) I₀)
    (g : MidConcrete k fam jets) (hR : ShortEq k (toE H))
    (hφ : principal φ (toE H)) (hf : Fractions φ.toRingHom)
    (hs : I₀ ⊆ hits fam jets H)
    (he : ∀ z∈I₀,eval (jets z) (pderiv 3 (toE H))≠0)
    (ht₀ : 1<I₀.card)
    (ht : 2379734000000*(2*(Raw.index H-3)+1)^2*H.totalDegree<I₀.card)
    (hd : Follows φ (toE H) g.d δ₀)
    (hrun : Runs18 (toE H) g.d jets I₀ row.s row.t)
    (hdg : 3 ≤ (toE H).degreeOf 3) (hub : (toE H).degreeOf 3 ≤ 5)
    (hdeep : Brunn18.naq5 φ δ₀ dep) (hhz : row.hazard=2)
    (hbh : H.totalDegree≤42) (hu : 0 < Raw.index H)
    (hQ : width (toE H) ≤ row.q)
    (ok : Lane18.Allowed H.totalDegree (Raw.index H) row)
    (hcost : 1000000*((p:ℚ)+4)<I₀.card)
    (hp : test dep σ o row H.totalDegree (Raw.index H) a w l e p=true)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) (hχ : ∀ i,χ i≤r)
    (hη : DiscMark18.IsMark ρ fam I₀ χ n)
    (hf₀ : Funding H.totalDegree (Raw.index H) a w l m e r t (altitude (131071+D.natDegree) H)
      D.natDegree n o.cap (∑ i,μ i) (∑ i,χ i) fee) : False := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  obtain ⟨_,_,hlarge,hsmall,_⟩ := hf₀.bounds
  have hsep : φ (pderiv 3 (toE H))≠0 := fun h₀ =>
    partial_out h.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp h₀))
  have hb : (toE H).totalDegree<2130706433 :=
    h.degree.le.trans_lt (h.small.trans_lt (by decide))
  obtain ⟨z,hz⟩ := h.nonempty
  obtain ⟨j,y,hnode,P,hP,hr,hne,hg⟩ := far_interpolate hA τ.positive hσ hsmall₀ hmA hlimit τ.tight h.low hu₁ S hlarge hsmall
    hμ IRSProfile.card_index hχ hφ hf hsep hd hb (by omega) hdeep (h.vanishes _ hz) (he _ hz) hbh hu hQ hp hf₀
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hp
  refine Direct18.nbb7 (ρ:=ρ) h g hrun ok hφ hf he ht₀ ht hR hd hcost hr hne hg hp.1.1 hp.1.2.2 hnode τ.tight ?_
  intro z hz
  have heq : (toE H).degreeOf 3=H.degreeOf 3 := by
    rw [degreeOf,degreeOf,degrees_map_of_injective _ (IsFractionRing.injective ..)]
  rw [heq] at hdg hub
  exact stair_slide19 τ (.inr ⟨hhz,by omega⟩) hμ hη hφ hf₀.allowed rfl le_rfl hP hz (hs hz) (he _ hz)


end MarkMove18
end Aster71.Swell
end

set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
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

open Lane18
variable {I₀ : Finset K} {row : Lane18} {loss : ℕ} {o : Tiers}


namespace MarkMove18
open StemFar19
open Deck
variable {δ₀ : Derivation ℤ Φ Φ}

variable {dep σ : ℕ}
def FarBurn (dep σ b u L h n s U r p : ℕ) (row : Lane18) : Prop :=
  ∃ (a w l m e t : ℕ) (o : Tiers) (fee : Bill),
    StemFar19.test dep σ o row b u a w l e p=true ∧ m≤2*a ∧
    Funding b u a w l m e r t L h n o.cap s U fee

def FarPlan (dep σ b u N L h n s U r : ℕ) : Prop :=
  ∃ (p : ℕ) (row : Lane18), Lane18.Allowed b u row ∧
    Grant18 b u N p 0 ∧ Grant18 b u N (p+1) 0 ∧
    FarBurn dep σ b u L h n s U r p row ∧
    row.q=u ∧ row.hazard=2 ∧ 2*(b-1)≤row.s ∧ 2*(u-3)+1≤row.t

variable {mult top : ℕ}
variable {χ : I → ℕ} {N : ℕ}
local notation "active" => clearSet (toE H) jets (hits fam jets H)
theorem far_solo
    (hσ : σ≤96) (hsmall₀ : ¬ Stem19.Small k φ δ₀ σ) (hu₁ : Raw.index H ≤17)
    (τ : JetTrace18 ρ fam D S)
    (hh : Raw.Rich fam jets R H N) (g : MidConcrete k fam jets)
    (hφ : principal φ (toE H)) (hf : Fractions φ.toRingHom)
    (hd : Follows φ (toE H) g.d δ₀)
    (hdg : 3 ≤ (toE H).degreeOf 3) (hub : (toE H).degreeOf 3 ≤ 5)
    (hdeep : Brunn18.naq5 φ δ₀ dep) (hbh : H.totalDegree≤42) (hu : 0 < Raw.index H)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hχ : ∀ i,χ i≤r) (hmark : Mark ρ fam χ n)
    (hplans : FarPlan dep σ H.totalDegree (Raw.index H) N (altitude (131071+D.natDegree) H)
      D.natDegree n (∑ i,μ i) (∑ i,χ i) r)
    (hj : j≤10000000)
    (hh₁ : altitude (131071+D.natDegree) H ≤ j) : False := by
  obtain ⟨p,row,hok,hc,hc',⟨a,w,l,m,e,t,o,fee,hcheck,hmA,hfund⟩,hq,hz,hs',ht'⟩ := hplans
  have hv := hc'.regular hh.full g.toMidSetup hh.large
  have hs : active ⊆ hits fam jets H := filter_subset ..
  obtain ⟨T,hT,hcard,hmark'⟩ := hmark _ (hs.trans hh.full.inside) _ hv
  have hv' : 0+1000000*(p+4)<T.card :=
    (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (show p+4<p+1+4 by omega) (by decide : 0<1000000)) 0).trans_le hcard
  have ht := hc.large.trans_lt hv'
  have h' := hh.full.restrict (hT.trans hs) (card_pos.mp (lt_trans (by decide) ht))
  have hR : ShortEq k (toE H) :=
    (polyBox_map (E:=E) (altitude_iff.mp hh₁)).short (hj.trans (by decide)) ((base_degree H).le.trans hh.full.small)
  have he : ∀ z∈T,eval (jets z) (pderiv 3 (toE H))≠0 :=
    fun _ hz => (mem_filter.mp (hT hz)).2

  have hweight : WeightCap Fin.val (Raw.index H) (toE H) := Finset.sup_le_iff.mp h'.index.le
  have hl : Law (toE H) 3 H.totalDegree (Raw.index H) :=
    ⟨h'.degree.le,hweight,fun i _ => by omega⟩
  have hrun : Runs18 (toE H) g.d jets T row.s row.t := by
    exact Runs18.ordinary (g.jets_at h'.inside) h'.vanishes he hl
      (hok.positive.trans hok.spacing) hs' ht'
  rw [zero_add] at hv'
  have hQ : width (toE H) ≤ row.q := hq.symm ▸ (width_bound _).trans hh.full.index.le
  exact far_forbid τ hσ hsmall₀ hmA (hh₁.trans hj) hu₁ hh.toAtom h' g hR hφ hf (hT.trans hs) he ((by decide : 1<10000000000000000).trans ht)
    (hc.smooth.trans_lt (by rwa [zero_add])) hd hrun hdg hub hdeep hz hbh hu hQ hok (by exact_mod_cast hv')
    hcheck hμ hχ hmark' hfund

end MarkMove18
end Aster71.Swell
end

end

/- StemInvoice19 -/
section
/-! The BrInvoice19 window argument with RidgeLedger19 nodes. -/
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 7500000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open Koala73.Slices Koala73.Slices.Orbit Raw Layers Tests
open ProximityPrize.Benchmark Disc18 High19 BoxTiny19 Koala73.Pivot7101
open Swell Swell.MarkMove18 Banner Plane Deck
open scoped Classical Pointwise


namespace StemPass19
open SlideBounds19
variable {dep σ price : ℕ}
variable {a b d e h i j k l m n p q r s u v w x y N U L W : ℕ} {z : Rule} {row : Lane18}

def Payment (dep σ price b u N L h n s U r : ℕ) :=
  if price=0 then FarPlan dep σ b u N L h n s U r else StemPlan dep σ price b u N L h n s U r

def Window (dep σ price b u N r i j m n : ℕ) (z : Rule) : Prop :=
  Range b i j m n z (fun L h x s U => Payment dep σ price b u N L h x s U r)

def check (dep σ price b u r i j m n p : ℕ) (row : Lane18) (z : Rule) (pack : Bundle) : Bool :=
  (if price=0 then StemFar19.test dep σ pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p &&
      decide (pack.v.m ≤ 2*pack.v.a)
    else StemLedger19.test dep σ price pack.o row b u pack.v.a pack.v.w pack.v.l pack.v.e p) &&
    pack.v.nEE9 b u i j m n r pack.o.cap z

def extraGrant (σ price b u N p : ℕ) :=
  price ≠ 0 → 720*(shieldFee b u σ+1000000*(p+1+4))+rate18 b u ≤ 720*N
instance : Decidable (extraGrant σ price b u N p) := by unfold extraGrant;infer_instance

theorem buy (h : Slide19.Info 2 1 u b u N p row) (hg₀ : extraGrant σ price b u N p) (pack : Bundle)
    (ht : check dep σ price b u r i j m n p row z pack=true) : Window dep σ price b u N r i j m n z := by
  intro L h₀ x s U hf hh hl hr hm hn hd hg
  obtain ⟨ok,h₁,h₂,he⟩ := h
  rw [check,nEH4,Bool.and_eq_true] at ht
  have hv := DeckRow.funded ht.2 hf hh hl hr hm hn hd hg
  have h₃ := ht.1
  unfold Payment
  split
  · rename_i hpr
    rw [if_pos hpr,Bool.and_eq_true,decide_eq_true_eq] at h₃
    exact ⟨p,row,ok,h₁,h₂,⟨_,_,_,_,_,_,_,_,h₃.1,h₃.2,hv⟩,he.1,he.2.2⟩
  rename_i hpr
  rw [if_neg hpr] at h₃
  have hl : Grant18 b u N (p+1) (shieldFee b u σ) := by
    have hle := Nat.add_le_add_right (Nat.zero_le (shieldFee b u σ)) (1000000*(p+1+4))
    exact ⟨hg₀ hpr,h₂.large.trans hle,h₂.smooth.trans hle,h₂.limit⟩
  exact ⟨p,row,ok,h₁,hl,⟨_,_,_,_,_,_,_,_,h₃,hv⟩,he.1,he.2.2⟩

theorem Window.joinL (h₁ : Window dep σ price b u N r i k m n z) (h₂ : Window dep σ price b u N r (k+1) j m n z) :
    Window dep σ price b u N r i j m n z := by
  intro L h x s U hf hh hl hr hm hn hd hg
  by_cases h₀ : L≤k
  · exact h₁ L h x s U hf hh hl h₀ hm hn hd hg
  exact h₂ L h x s U hf hh (by omega) hr hm hn hd hg

theorem Window.joinN (h₁ : Window dep σ price b u N r i j m k z) (h₂ : Window dep σ price b u N r i j (k+1) n z) :
    Window dep σ price b u N r i j m n z := by
  intro L h x s U hf hh hl hr hm hn hd hg
  by_cases h₀ : x≤k
  · exact h₁ L h x s U hf hh hl hr hm h₀ hd hg
  exact h₂ L h x s U hf hh hl hr (by omega) hn hd hg

def Stock (dep σ price : ℕ) {k : Type} [Field k] (ρ : K →+* k) (fam : Family) (b u W L h s : ℕ) : Prop :=
  ∃ (r n : ℕ) (χ : I → ℕ), (∀ i, χ i ≤ r) ∧ Mark ρ fam χ n ∧
    Payment dep σ price b u W L h n s (∑ i, χ i) r

def Low (dep σ price b u W i j : ℕ) : Prop :=
  ∀ (k E : Type) [Field k] [Field E] [Algebra (Polynomial k) E]
    [IsFractionRing (Polynomial k) E] [Infinite E] [CharP k 2130706433] [CharP E 2130706433]
    (ρ : K →+* k) (fam : Family) (F H : Form k) (h : ℕ) (μ : I → ℕ),
    Atom F H → Fits fam 132178 → H.totalDegree=b → Raw.index H=u → 
    (∀ i, Precision (grid ρ i) (word ρ fam i) H (μ i)) →
    924 ≤ h → h ≤ 1107 → i ≤ altitude (131071+h) H → altitude (131071+h) H ≤ j →
    Stock dep σ price ρ fam b u W (altitude (131071+h) H) h (∑ i, μ i)



theorem Low.glue (hl : Low dep σ price b u W i L) (hr : Low dep σ price b u W (L+1) j) : Low dep σ price b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
  by_cases he : altitude (131071+h) H ≤ L
  · exact hl k E ρ fam F H h μ ha fit hb hu hm hs ht hi he
  exact hr k E ρ fam F H h μ ha fit hb hu hm hs ht (by omega) hj

theorem naked (p : Window dep σ price b u W 0 i j 0 0 ⟨1,0,0,262144*(b+u),0,0⟩) :
    Low dep σ price b u W i j := by
  intro k E _ _ _ _ _ _ _ ρ fam F H h μ ha fit hb hu hm hs ht hi hj
  have hsum : ∑ r, μ r ≤ 262144*(b+u) := by
    calc
      _ ≤ ∑ _r : I, (b+u) := sum_le_sum fun r _ =>
        (contact_bound ha (hm r).divides).trans (by omega)
      _ = _ := by rw [sum_const,card_univ,IRSProfile.card_index,smul_eq_mul]
  refine ⟨0,0,fun _ => 0,fun _ => le_rfl,unmarked ρ fam,?_⟩
  apply p _ _ _ _ _ hs ht hi hj le_rfl le_rfl
  · rw [←hb]
    exact altitude_degree _ ha.prime.ne_zero
  simp [Rule.Holds,hsum]

theorem conclude (hu₁ : u≤17) (hb₁ : b≤42)
    (cost : j≤10000000) (hs : 2≤σ) (hs' : σ≤96) (hp : price≠0)
    {extra steps limit : ℕ} (ticket : Ticket18 (σ+1) σ 1 price extra steps limit)
    (hc : Low dep σ price b u (1000000000000*q) (131995*b) j)
    (hf₀ : Low dep σ 0 b u (1000000000000*q) (131995*b) j) :
    RidgePass19.Item dep b u q j := by
  intro k E Φ _ _ _ _ _ _ _ _ _ _ _ ρ fam F H D S φ δ P τ hr g hφ hf hd hb hu fit hj _ _ hdeg hdep
  subst b u
  choose μ hh using fun i => precision_exists hr.toAtom (grid ρ i) (word ρ fam i)
  have hi := (Nat.mul_le_mul_right H.totalDegree
    (show 131995≤131071+D.natDegree by have := τ.floor;omega)).trans
    (altitude_degree _ hr.toAtom.prime.ne_zero)
  have ub : P.degreeOf 3 ≤ 5 := by
    refine degreeOf_le_iff.mpr fun x hx => ?_
    have hc : WeightCap Fin.val (Raw.index H) P := Finset.sup_le_iff.mp hr.full.index.le
    have h₀ : Contact.ord x ≤ Raw.index H := hc x hx
    rw [Contact.ord_eq] at h₀
    omega
  by_cases he : Stem19.Small k φ δ σ
  · obtain ⟨r,n,χ,hχ,hmark,hpay⟩ := hc k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl
      hh τ.floor τ.tight hi hj
    rw [Payment,if_neg hp] at hpay
    exact stem_solo hs hs' ticket he fit τ hr g hφ hf hd hdeg ub hdep hb₁ (by have := hr.full.low;omega)
      hh hχ hmark hpay (cost.trans (by decide)) hj
  obtain ⟨r,n,χ,hχ,hmark,hpay⟩ := hf₀ k E ρ fam F H D.natDegree μ hr.toAtom fit rfl rfl
    hh τ.floor τ.tight hi hj
  rw [Payment,if_pos rfl] at hpay
  exact far_solo hs' he hu₁ τ hr g hφ hf hd hdeg ub hdep hb₁ (by have := hr.full.low;omega)
    hh hχ hmark hpay cost hj

variable {f : Fare}
def audit (dep σ price b u j : ℕ) (f : Fare) : ℕ → Strip → Bool
  | _, [] => false
  | i, t :: rest =>
    check dep σ price b u 0 i t.1 0 0 f.p (f.wideRow 2 1 u b u) (revenue b u) t.2 &&
      if rest.isEmpty then decide (t.1=j) else audit dep σ price b u j f (t.1+1) rest

theorem cover {xs : Strip} (h : f.wideOk 2 1 u b u N=true)
    (hg : extraGrant σ price b u N f.p) (hx : audit dep σ price b u j f i xs=true) :
    Window dep σ price b u N 0 i j 0 0 (revenue b u) := by
  induction xs generalizing i with
  | nil => simp [audit] at hx
  | cons t rest ih =>
    rw [audit,Bool.and_eq_true] at hx
    have ht := buy (Fare.wideInfo h) hg t.2 hx.1
    split at hx
    · have he : t.1=j := of_decide_eq_true hx.2
      rwa [←he]
    exact ht.joinL (ih hx.2)

theorem low (f : Fare) (xs : Strip) (h : f.wideOk 2 1 u b u N=true)
    (hg : extraGrant σ price b u N f.p) (hx : audit dep σ price b u j f i xs=true) : Low dep σ price b u N i j :=
  naked (cover h hg hx)


end StemPass19
end Aster71.Contact
end

end
