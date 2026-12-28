import ProximityPrize.SubmissionLower.MidProved
import ProximityPrize.SubmissionLower.MidPrice
import ProximityPrize.SubmissionLower.HingeShift
import ProximityPrize.SubmissionLower.JointTable
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E


open Tests Contact
namespace Full
variable (h : Full f y H b u T)
include h

theorem price_mid (mini : Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) tinySum) (new : Supply f.labels y 144500 63000 144500 (fun _ _ => True) freshSum) (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 0 0 0)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (hu : 43 ≤ u) (hu' : u ≤ 64) (hb' : 198 ≤ b) (hb'' : b ≤ 247) :
    T.card ≤ price7110 (max u (3*b-635)) := by
  obtain ⟨n,h₀,hnn,hs₀,he⟩ := midScan.sound midReady hu hu hu' hb' hb''
  refine le_trans (le_of_lt ?_) hnn
  have hx := mini.auxiliary (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
    h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine MidLicensed.deny he new hp h.toTypeCap h.active h.derivative ha
    (by positivity) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l s hb e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨F,hF,hdeg,hfw,hsf,hv⟩ := hx.subset (hS.trans h.inside)

  have hm₀ : Band B H b u (MidsRate b u) (MidvRate u) l :=
    ⟨h.toTypeCap.model hb.toRoom,h.active,hb'',hb.speed,hb.scale.trans (by decide),hb.multiple,
      by unfold MidsRate;omega,by unfold MidvRate;omega⟩
  refine hm₀.scene g.rates (by decide) hj ho hw (by positivity) ?_
  obtain ⟨κ₀,hι⟩ := g.properties.inclusion
  have hn' := g.properties.length
  have hx' := g.rates.bounds.2.2.1
  exact MidBound.proved.reduced hj hb.speed hι g.properties.deriv g.properties.char g.rates
    (by omega) g.properties.upper g.rates.ceiling hb.scale hb.multiple
    (hb.speed.vertical.trans hb.toRoom.flat.le)
    (by unfold MidsRate MidvRate;omega) (by unfold MidvRate;omega) (by unfold MidsRate MidvRate;omega)
    hm₀.law hm₀.deg hm₀.indexSpeed (by unfold MidsRate MidvRate;omega) h.active hb'' hu' h.prime hR hm
    ⟨F,hF,hdeg,hfw,hsf,hv⟩
end Full
end Aster71.Layers
end
