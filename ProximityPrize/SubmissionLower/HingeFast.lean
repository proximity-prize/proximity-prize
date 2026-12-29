-- PairTrace
import ProximityPrize.SubmissionLower.BevelTotals
import ProximityPrize.SubmissionLower.HingeBalance
import ProximityPrize.SubmissionLower.FacetCurve
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false

section PairTrace
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

variable {G : Form k} {η : I → ℕ} {V : Submodule k (Labels k)}

def visible (H G : MvPolynomial Coord E) (J : K → Coord → E) (Z₀ : Finset K) :=
  (clearSet H J Z₀).filter fun z => eval (J z) G ≠ 0

theorem Trace.stair (τ : Trace ρ fam D S) (hu : Raw.index H ≤ 8)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hη : ∀ i,Precision (grid ρ i) (word ρ fam i) G (η i))
    (hφ : principal φ (toE H))
    (ha : Biv.allowed (131071+D.natDegree)
      (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e)
    (hb : b=limitAt (131071+D.natDegree)
      (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e+D.natDegree*a)
    (hV : V ≤ archive (grid ρ) (word ρ fam) (fun i=>m-e*(μ i+η i)) H D
      (S.swap l) l a w (131071+D.natDegree) b)
    (hy : y ∈ fleet E (project k φ) (layer V H l a w (131071+D.natDegree) b r))
    (hz : z ∈ visible (toE H) (toE G) jets (hits fam jets H))
    (h₁ : 47253*j+D.natDegree*i≤r) (h₂ : hazard (Raw.index H)*j≤e) :
    y ∈ Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1) := by
  obtain ⟨hz₀,hg⟩ := mem_filter.mp hz
  obtain ⟨hz',hr⟩ := mem_filter.mp hz₀
  obtain ⟨hl,hv⟩ := mem_filter.mp hz'
  rw [pderiv_map] at hr
  obtain ⟨J,δ,hc,ctx⟩ := τ.hit hl hμ (read_zero.mp hv) (mt read_zero.mpr hr)
  have hε : hazard (Raw.index H)=1 ∧ Raw.index H≤5 ∨ hazard (Raw.index H)=2 := by
    unfold hazard
    split <;> omega
  have hzero : φ (toE H)=0 := (hφ _).mpr dvd_rfl
  have hne := mul_ne_zero (locator_ne (grid ρ) J) τ.nonzero
  have hm : (∑ i ∈ J, η i) ≤ altitude (131071+D.natDegree) G := by
    refine (roots_bound (grid_inj ρ) (mt read_zero.mpr hg)
      (μ:=η) (J:=J) ?_).trans (read_degree ctx.degree G)
    exact fun i hi => read_order (ctx.hits i hi) (hη i).divides
  have he : b+e*(altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G+
      (178324-(131071+D.natDegree))) = m*J.card+D.natDegree*a := by
    rw [hb,hc,←Nat.add_sub_assoc ha.1]
    unfold limitAt
    have := ha.fee
    omega
  apply (show fleet E (project k φ) (layer V H l a w (131071+D.natDegree) b r) ≤
    Sprig.touch φ (jets z) (algebraMap E Φ (lifted E (ρ z))) i (j+1) from ?_) hy
  apply Submodule.span_le.mpr
  rintro _ ⟨T,hT,rfl⟩
  exact ctx.stair_triangle hne hzero hu hε τ.nonzero (dvd_mul_left ..)
    (fun i _ => τ.sites i) τ.clean (τ.residue z hl) (hV hT.1) hT.2 hm he h₁ h₂

end Aster71.Swell
end
end PairTrace

section PairSample
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)


variable {G : MvPolynomial Coord E}

def Allows (b u c v n p : ℕ) :=
  720*(1000000*(p+4))+Tests.fee b u b u+Tests.fee b u c v≤720*n

instance : Decidable (Allows b u₁ c a n p) := by unfold Allows;infer_instance

theorem visible_price (hh : Full family J H b u₁ I₀) (g : Setup family J)
    (hf : G ∈ flat.frame E c a) (hn : ¬ H ∣ G)
    (ha : Allows b u₁ c a n p) (hi : n<I₀.card) :
    1000000*((p:ℚ)+4)<(visible H G J I₀).card := by
  have hs := hh.singular g
  let T := (clearSet H J I₀).filter fun z => eval (J z) G=0
  have ht : (T.card:ℚ) ≤ slice b u₁ c a := by
    rcases T.eq_empty_or_nonempty with h|h
    · rw [h,card_empty,Nat.cast_zero]
      exact slice_pos hh.low hh.small c a
    have sub : T ⊆ I₀ := (filter_subset _ _).trans (filter_subset _ _)
    exact (hh.restrict sub h).intersection g hf hn (fun z hz => (mem_filter.mp hz).2)
  have hc : ((I₀.filter (fun z => eval (J z) (pderiv 3 H)=0)).card:ℚ) +
      (clearSet H J I₀).card = I₀.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
      (fun z => eval (J z) (pderiv 3 H)=0)
  have hd : (T.card:ℚ)+(visible H G J I₀).card=(clearSet H J I₀).card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=clearSet H J I₀)
      (fun z => eval (J z) G=0)
  have hq : 720*(1000000*((p:ℚ)+4))+(Tests.fee b u₁ b u₁:ℚ)+
      Tests.fee b u₁ c a≤720*(n:ℚ) := by unfold Allows at ha; exact_mod_cast ha
  rw [fee_eq,fee_eq] at hq
  unfold Layers.discard at hs
  linarith only [hs,ht,hc,hd,hq,(Nat.cast_lt.mpr hi : (n:ℚ)<I₀.card)]

def plainHorizontal (b u : ℕ) := if u=5 then max 4 (b-1) else max (2*(b-1)) ((33*(2*u-5)+19)/20)
def admitted (_b u : ℕ) := 3≤u ∧ u≤8

instance : Decidable (admitted b u₁) := by unfold admitted;infer_instance

theorem admitted.bounds (hp : admitted b u₁) :
    3≤u₁ ∧ 0<vertical u₁ ∧ vertical u₁<plainHorizontal b u₁ ∧
    b-1≤plainHorizontal b u₁ ∧ u₁-3+1≤vertical u₁ ∧
      (u₁≠5 → 2*(b-1)≤plainHorizontal b u₁ ∧ 2*(u₁-3)+1≤vertical u₁) := by
  unfold admitted at hp
  unfold plainHorizontal vertical
  split <;> omega

def plainPrice (b u a w : ℕ) : ℚ :=
  117532^2 * Census.mixed (plainHorizontal b u) (vertical u) b u a w

theorem Tile.plain_eq (hx : Tile B₁ (plainHorizontal b u₁) (vertical u₁)) (a w : ℕ) :
    ticket B₁ 6 b u₁ (117532^2) a w = plainPrice b u₁ a w := by
  unfold ticket Aster71.Layers.charge plainPrice
  rw [hx.x,hx.y]
  unfold Census.mixed
  push_cast
  ring

theorem ordinary_rates (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hp : admitted b u₁) (hx : Tile B₁ (plainHorizontal b u₁) (vertical u₁))
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0) :
    B₁.Scene H I₀ J (fun _ => 1) ((117532:ℚ)^2/6^2) (117532/6) := by
  obtain ⟨_,_,_,hs,_,hg⟩ := hp.bounds
  have hm := h.model hx.toRoom
  by_cases hu : u₁=5
  · subst u₁
    obtain ⟨ha,hb⟩ := simple_surface hm g hx hs h.inside h.vanishes he
    refine ⟨h.prime,hx.toStandard,?_,?_,hb,ha,by positivity,by positivity⟩
    · intro z hz
      rw [thick_one,aeval_eq_eval];exact h.vanishes z hz
    · simpa using card_pos.mpr h.nonempty
  obtain ⟨h₃,h₄⟩ := hg hu
  have hB : Band B₁ H b u₁ (plainHorizontal b u₁) (vertical u₁) 6 :=
    ⟨hm,h.active,h.small,hx.speed,by decide,by decide,h₃,h₄⟩
  have hj := g.jets.sub h.inside (le_refl 3)
  rw [g.base_eq] at hj
  exact hB.unit g.rates (by decide) hj h.vanishes h.nonempty

theorem plain_select (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : 1000000*((p:ℚ)+4)<I₀.card) (hp : admitted b u₁)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*1*(k+1))
    (hslant : ∀z∈I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((p:ℚ)+4) < sharpened l k μ τ (plainPrice b u₁ a w)
      (plainPrice b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨hu₀,hv₀,hs,_,_,_⟩ := hp.bounds
  obtain ⟨B,hB⟩ := tile hv₀ hs
  have hT := ordinary_rates hh g hp hB he
  obtain ⟨v,hSet⟩ := has_setting (A₀:=((117532:ℚ)^2)) (l₀:=6) hφ hf
    (hh.model hB.toRoom) (by decide) (by simpa only [Nat.cast_ofNat] using hT) he
  have hv := Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside he))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [hB.plain_eq,hB.plain_eq] at hsum
  exact lt_of_lt_of_le hn hsum

end Aster71.Swell
end
end PairSample
