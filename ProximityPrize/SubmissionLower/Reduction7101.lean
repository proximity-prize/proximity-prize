import ProximityPrize.SubmissionLower.Slope7101
import ProximityPrize.SubmissionLower.Upper7101

/- Reduction of the 71.07 target to a scalar estimate and the remaining chord range. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p)
open scoped Classical
open Twin Koala73.Polar Chord

namespace Hemlock7101
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {g F : Decoders} {t : Finset K} {a : ℕ}
variable {w : K} {B V : Polynomial K} {r : I → K}

theorem upper (h : Chord r g t B V F a w)
    (ht : 245700000000000000 ≤ t.card)
    (hm : ∀ z ∈ t, 178402 ≤ (marks r (g z)).card) :
    B.natDegree + a ≤ 11219 := by
  by_contra! hbig
  obtain ⟨H,q,hq⟩ := Full7101.covers hbig (h.scale_joint (by omega))
  obtain ⟨L,hl,hcard⟩ := exists_subset_card_eq ht
  have hp : ∀ z ∈ t, 178402 ≤ (univ ∩ marks r (g z)).card := by simpa using hm
  obtain ⟨U,hU⟩ := on_grid h hp (Y₀:=arena) (by exact Subset.rfl) hl
  have hv : Fintype.card K = Box71.fieldSize73 := Sol1.C64.native_field_card
  have hD : (secondary B V F w).D.natDegree = (primary B V F w).D.natDegree :=
    turn_degree _
  have hT : L.Nonempty := card_pos.mp (by omega)
  have hc : Pin71.Profile p (Fintype.card K) L.card arena.card
      (primary B V F w).D.natDegree 178402 (131071+B.natDegree-a)
      30 44 (30*178402+2*44*B.natDegree) H 500000000 q := by
    rw [hv,hcard,size_arena]
    exact hq
  have hI : Pin71.Impossible K p := Pin71.impossible
  exact hI hU (h.primary_works hl) (h.secondary_works hl) h.sep h.primary_fast h.secondary_fast
    hD (by decide : 0 < 44) hT hc

theorem positive (hl : CJ0.ScalarList 178402 29119999999999999)
    (h : Chord r g t B V F a w) (ht : 245700000000000000 ≤ t.card)
    (hm : ∀ z ∈ t, 178402 ≤ (marks r (g z)).card) :
    a < B.natDegree := by
  by_contra! he
  obtain ⟨hf,hs⟩ := hl r
  have hi : t.image g ⊆ hf.toFinset := by
    intro f hmem
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hmem
    refine hf.mem_toFinset.mpr ⟨?_, hm z hz⟩
    have hd : (g z).natDegree < 131072 := by have := h.degree z hz; omega
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hd)
  have hc := card_le_card hi
  rw [card_image_of_injOn h.inj, ← Set.ncard_eq_toFinset_card _ hf] at hc
  omega

def Exclusion : Prop :=
  ∀ (r : I → K) (g : Decoders) (t : Finset K) (B V : Polynomial K) (F : Decoders)
    (a : ℕ) (w : K), Chord r g t B V F a w → 245700000000000000 ≤ t.card →
    (∀ z ∈ t, 178402 ≤ (marks r (g z)).card) →
    a < B.natDegree → B.natDegree + a ≤ 11219 → False

theorem reduction (hl : CJ0.ScalarList 178402 29119999999999999)
    (hc : Exclusion) : ProtocolClaim 7107 468 1465 := by
  apply Koala7101.Protocol.frontier hl
  intro u s hs
  by_contra! hcard
  obtain ⟨f,hf⟩ := Koala7101.Slices.family_of_marks u s hs
  obtain ⟨r,g,t,B,V,F,a,w,h,ht,hm⟩ := mere_chord_large7101 hf hcard
  exact hc r g t B V F a w h ht hm (positive hl h ht hm) (upper h ht hm)

end Hemlock7101
end Koala73.Slices.Orbit
end
