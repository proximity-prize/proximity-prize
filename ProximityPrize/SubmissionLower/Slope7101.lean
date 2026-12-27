import ProximityPrize.SubmissionLower.Frontier7101
import ProximityPrize.SubmissionLower.Grid7101
import ProximityPrize.SubmissionLower.Pin7101
import ProximityPrize.SubmissionLower.ClearingCore
set_option linter.all false
set_option Elab.async false

set_option linter.unusedSectionVars false

/- Adapted from the slope argument in Estuary001, 026, 027 and 029 at 39db4b51. -/
/- Slices71 -/
section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
namespace Koala7101.Slices
open Polynomial ProximityPrize.Benchmark FrobeniusLocator Koala7101.Protocol
noncomputable section
open scoped Classical
abbrev Decoders := K → Polynomial K
def err (u : Words) (f : Decoders) (a : K) (i : I) : K :=
  eval (P1.node i) (f a) - (u 0 i + a * u 1 i)
def zeros (u : Words) (f : Decoders) (a : K) : Finset I :=
  Finset.univ.filter fun i => err u f a i = 0
structure Family (u : Words) (f : Decoders) (s : Finset K) : Prop where
  deg : ∀ a ∈ s, (f a).degree < (P1.k : WithBot ℕ)
  mass : ∀ a ∈ s, A ≤ (zeros u f a).card
  bad : ∀ a ∈ s, ¬ (ExtendsOn P1.node (u 0) P1.k (zeros u f a) ∧
                      ExtendsOn P1.node (u 1) P1.k (zeros u f a))
variable {u : Words} {f : Decoders} {s t : Finset K}
theorem family_of_marks (u : Words) (s : Finset K)
    (h : ∀ a ∈ s, Nonempty (P1.BadMarkAt A u a)) :
    ∃ f, Family u f s := by
  let f : Decoders := fun a => if ha : a ∈ s then (h a ha).some.decoder else 0
  have hsub (a : K) (ha : a ∈ s) : (h a ha).some.support ⊆ zeros u f a := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, sub_eq_zero.mpr (by
      dsimp [f]; rw [dite_eq_left ha]; exact (h a ha).some.hits i hi)⟩
  refine ⟨f, ?_, fun a ha => (h a ha).some.agreement.trans (Finset.card_le_card (hsub a ha)), ?_⟩
  · intro a ha
    dsimp [f]
    rw [dite_eq_left ha]
    exact (h a ha).some.degree
  · rintro a ha ⟨⟨p, hp, ep⟩, ⟨q,hq,eq⟩⟩
    exact (h a ha).some.nonjoint ⟨⟨p,hp,fun i hi => ep i (hsub a ha hi)⟩,
      ⟨q,hq,fun i hi => eq i (hsub a ha hi)⟩⟩
end
end Koala7101.Slices
end


section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
open Koala73.Square
theorem glen_second_cost7101 {m n : ℕ} (hs : 173500000000000000 ≤ m) (hj : n ≤ 83781) :
    8+p*8+n*(1+p*1) ≤ m-173316889118321015 :=
  le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)
      ((show 8+p*8+83781*(1+p*1) ≤ 173500000000000000-173316889118321015 by decide +kernel).trans
        (Nat.sub_le_sub_right hs 173316889118321015))
end Koala73.Slices.Orbit
end
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
variable {u : Words} {f g h : Decoders} {s t : Finset K} {a b n : ℕ}
open Twin
variable {P Q R : Form3} {z : K} {i : I}
variable {E : Type} [CommRing E]
open Koala73.Square
theorem glen_twice7101 (h₀ : Koala7101.Slices.Family u f s) (hsize : 173500000000000000 ≤ s.card) :
    ∃ t ⊆ s, ∃ P Q R, 173316889118321015 ≤ t.card ∧ Marked u f t P Q R := by
  have h : Family u f s :=
    ⟨h₀.deg,fun z hz => (show 176547 ≤ 178363 by decide).trans (h₀.mass z hz),h₀.bad⟩
  obtain ⟨e,he,hcard⟩ := Finset.exists_subset_card_eq
    (show criticalSize ≤ s.card from le_trans (by decide) hsize)
  have hh : Critical u f e := critical_of_size (h.sub he) hcard
  obtain ⟨G,P,Q,R,hg,hg',hr,he⟩ := Twin.reduce71 hh h
  have hbase := transfer_cost71 (le_trans (by decide) hsize)
  obtain ⟨v,hvsub,hv,h₁⟩ := remark71 (b:=133021931750570104) (n:=8+p*8) h hg hg' hr he univ (fun i _ ↦ mem_univ i)
    hbase le_rfl (fun i ↦ hr.cost u i s)
  obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide) hv)
  let J := univ \ zeros u f z
  have hj : J.card ≤ 83781 := by
    unfold J
    rw [card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
    have hv : 178363 ≤ (zeros u f z).card := h₀.mass z (hvsub hz)
    exact (Nat.sub_le_sub_left hv 262144).trans (by decide +kernel)
  have hs (i : I) (hi : defect u P Q R i ≠ 0) : i ∈ J :=
    mem_sdiff.mpr ⟨mem_univ _,fun hm ↦ hi (h₁.marked z hz i hm)⟩
  have hb := glen_second_cost7101 hsize hj
  obtain ⟨t,ht,hm,hm'⟩ := remark71 (b:=173316889118321015) (n:=1+p*1) h hg hg' hr he J hs hb (by decide)
    (fun i ↦ precise_cost h₁ i s)
  exact ⟨t,ht,P,Q,R,hm,hm'⟩
end Koala73.Slices.Orbit
end
end
/- HemlockLarge71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Hemlock7101
open Geometry Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p)
open scoped Classical
open Twin Koala73.Polar Chord
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
variable {g F : Decoders} {t : Finset K} {a : ℕ}
variable {w : K} {B V : Polynomial K} {r : I → K} {S : Finset I}
theorem restrict_works {P : Post K} {c : ℕ} {Y₀ : Finset K}
    (h : Works P c arena t g) (hy : Y₀ ⊆ arena) : Works P c Y₀ t g := by
  have hw : nodes Y₀ ∣ nodes arena := prod_dvd_prod_of_subset _ _ _ hy
  exact ⟨h.nonzero,h.free.of_isCoprime_of_dvd_right hw,h.first,h.second,h.clean,h.residue⟩
theorem on_grid (h : Chord r g t B V F a w)
    (hp : ∀ z ∈ t, 178363 ≤ (S ∩ marks r (g z)).card)
    {Y₀ L : Finset K} (hy : S.image (P1.node : I → K) ⊆ Y₀) (hl : L ⊆ t) :
    ∃ U : Polynomial K, Instance Y₀ U g L 178363 (131071+B.natDegree-a) := by
  let U := Lagrange.interpolate univ (P1.node : I → K) r
  refine ⟨U,h.inj.mono hl,fun z hz => h.degree z (hl hz),?_⟩
  intro z hz
  let T := S ∩ marks r (g z)
  refine ⟨T.image (P1.node : I → K),(image_mono _ (show T ⊆ S from inter_subset_left)).trans hy,?_,?_⟩
  · rw [card_image_of_injective _ P1.node.injective]
    exact hp z (hl hz)
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp (mem_inter.mp hj).2).2.trans
    (Lagrange.eval_interpolate_at_node r P1.node.injective.injOn (mem_univ _)).symm
theorem large_pole {e : ℕ} (h : Chord r g t B V F a w)
    (ht : 173268438984718289 ≤ t.card)
    (hp : ∀ z ∈ t, 178363 ≤ (S ∩ marks r (g z)).card)
    (hb : 4368 ≤ B.natDegree) (hb' : B.natDegree+a ≤ 15091)
    (hd : 127607 ≤ 131071+B.natDegree-a)
    (he : e = 0)
    (hs : S.card ≤ 247500+a+e) : False := by
  have hi : S.image (P1.node : I → K) ⊆ arena := image_mono _ (subset_univ S)
  have hn : 247500+a+e ≤ arena.card := by rw [size_arena]; omega
  obtain ⟨Y₀,hy,hy',hc⟩ := exists_subsuperset_card_eq hi (card_image_le.trans hs) hn
  obtain ⟨L,hl,hcard⟩ := exists_subset_card_eq ht
  obtain ⟨U,hU⟩ := on_grid h hp hy hl
  obtain ⟨H,q,hq⟩ := profile hb hb' hd he
  have hv : Fintype.card K = Box71.fieldSize73 := Sol1.C64.native_field_card
  have hD : (secondary B V F w).D.natDegree = (primary B V F w).D.natDegree :=
    turn_degree _
  have hT : L.Nonempty := card_pos.mp (by omega)
  have hq' : Pin71.Profile p (Fintype.card K) L.card Y₀.card
      (primary B V F w).D.natDegree 178363 (131071+B.natDegree-a)
      39 54 (39*178363+108*B.natDegree) H 600000000 q := by
    rw [hv,hcard,hc]
    exact hq
  have hI : Pin71.Impossible K p := Pin71.impossible
  exact hI hU (restrict_works (h.primary_works hl) hy')
    (restrict_works (h.secondary_works hl) hy') h.sep h.primary_fast h.secondary_fast
    hD (by decide : 0 < 54) hT hq'
end Koala73.Slices.Orbit.Hemlock7101
end
end

/- HemlockFinal71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
open Twin
variable {u : Words} {f g : Decoders} {s t : Finset K}
variable {w : K} {J : Finset I}
namespace Hemlock7101
local instance (priority := high) : DecidableEq I := Classical.typeDecidableEq _
theorem joint {r : I → K} {F : Decoders} {B V : Polynomial K} {a : ℕ}
    (h : Chord r g t B V F a w) (ht : 173268438984718289 ≤ t.card)
    (hm : ∀ z ∈ t, 178363 ≤ (zeros u f z).card)
    (hx : ∀ z ∈ t, zeros u f z ⊆ marks r (g z))
    (ho : ∀ z ∈ t, zeros u f z ⊆ univ \ J) :
    J.card + a ≤ 14643 ∧ B.natDegree + a ≤ 15091 := by
  have hb := h.scale_joint (by omega)
  have hd : 127607 ≤ 131071+B.natDegree-a := by have := h.price; omega
  have hp : Sail.ChallisGrid7101.Present r g t (univ \ J) := by
    intro z hz
    exact (hm z hz).trans (card_le_card (subset_inter (ho z hz) (hx z hz)))
  refine ⟨?_,hb⟩
  by_contra! hj
  have hlen : (univ \ J).card ≤ 247500+a+0 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
    omega
  by_cases hbig : 4368 ≤ B.natDegree
  · exact large_pole (S:=univ \ J) h ht hp hbig hb hd rfl hlen
  have ht' := Sail.Hemlock7101.grid h.toPacket hp hd (by omega)
  omega
end Hemlock7101
end Koala73.Slices.Orbit
end
end
/- MereSlope71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit
open Geometry MvPolynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open Soft.Twist (p σ primeMap)
open scoped Classical
open Twin
variable {u : Words} {f g : Decoders} {s t : Finset K}
variable {w : K} {J : Finset I}
namespace Hemlock7101
local instance (priority := high) mereDecidableI : DecidableEq I := Classical.typeDecidableEq _
theorem mere_pass (hf : Koala7101.Slices.Family u f s)
    (hsize : 250630728111395089 ≤ s.card) :
    ∃ S ⊆ s, ∃ P Q R, Marked u f S P Q R ∧
      ∃ U ⊆ S, 250590000000000000 ≤ U.card ∧ ∀ z ∈ U, Clear P Q z := by
  obtain ⟨s',hs',P,Q,R,hm,h₁⟩ := glen_twice7101 hf (by omega)
  obtain ⟨t,ht,ht',hc⟩ := glen_clear_many71 h₁ hm
  obtain ⟨w,hw⟩ := card_pos.mp (lt_of_lt_of_le (by decide) ht')
  let T : Tower u f s' t P Q R w :=
    ⟨h₁,ht,le_trans (by decide) ht',hc,hw,fun z hz =>
      (common_denom h₁ (ht hz) (hc z hz) (fun c => divide h₁ (ht hz) (hc z hz) c w)).some⟩
  obtain ⟨T'⟩ := descend T
  obtain ⟨C₁⟩ := conductor T'
  obtain ⟨G,H⟩ := Kernel.minimum C₁
  obtain ⟨D,hD⟩ := G.basis
  obtain ⟨r,g,hp,he,hh⟩ := G.fixed_list_full hD
  have hch := G.chord H hD hp he
  let J := univ.filter fun i : I => defect u P Q R i ≠ 0
  have hJ (i : I) (h : defect u P Q R i ≠ 0) : i ∈ J := mem_filter.mpr ⟨mem_univ _,h⟩
  have ho (z : K) (hz : z ∈ t) : zeros u f z ⊆ univ \ J := by
    intro i hi
    exact mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_filter.mp h).2 (h₁.marked z (ht hz) i hi)⟩
  obtain ⟨hj,hb⟩ := joint hch ht' (fun z hz => hf.mass z (hs' (ht hz))) hh ho
  have hwidth := G.toll_floor D
  have hj' : J.card + widthPair P Q ≤ 33699 := by
    rw [width_eq h₁]
    omega
  have h : Family u f s :=
    ⟨hf.deg,fun z hz => (show 176547 ≤ 178363 by decide).trans (hf.mass z hz),hf.bad⟩
  obtain ⟨S,hS,hcard,hmark⟩ := Challis71.restore_marked h₁ h (by omega) hJ hj'
  obtain ⟨U,hU,hcost,hgood⟩ := Challis71.clear_cost G S
  refine ⟨S,hS,P,Q,R,hmark,U,hU,?_,hgood⟩
  have h₀ : J.card + (degreeOf 0 P-G.B.natDegree) ≤ 14643 := by omega
  rw [show 1+p*1 = 2130706434 by decide +kernel] at hcard hcost
  omega
end Hemlock7101
theorem mere_chord_large7101 (h : Koala7101.Slices.Family u f s)
    (hsize : 250630728111395089 ≤ s.card) :
    ∃ r g t B V F a w, Chord r g t B V F a w ∧ 250590000000000000 ≤ t.card ∧
      ∀ z ∈ t, 178363 ≤ (marks r (g z)).card := by
  obtain ⟨s',hs',P,Q,R,h₁,t,ht,ht',hc⟩ := Hemlock7101.mere_pass h hsize
  obtain ⟨w,hw⟩ := card_pos.mp (lt_of_lt_of_le (by decide) ht')
  let T : Tower u f s' t P Q R w :=
    ⟨h₁,ht,le_trans (by decide) ht',hc,hw,fun z hz =>
      (common_denom h₁ (ht hz) (hc z hz) (fun c => divide h₁ (ht hz) (hc z hz) c w)).some⟩
  obtain ⟨T'⟩ := descend T
  obtain ⟨C₁⟩ := conductor T'
  obtain ⟨G,H⟩ := Kernel.minimum C₁
  obtain ⟨D,hD⟩ := G.basis
  obtain ⟨r,g,hp,he,hh⟩ := G.fixed_list_full hD
  refine ⟨_,_,_,_,_,_,_,_,G.chord H hD hp he,ht',fun z hz => ?_⟩
  exact (h.mass z (hs' (ht hz))).trans (card_le_card (hh z hz))
end Koala73.Slices.Orbit
end
end
