import ProximityPrize.SubmissionLower.Frontier7101
import ProximityPrize.SubmissionLower.Grid7101
import ProximityPrize.SubmissionLower.Pin7101
import ProximityPrize.SubmissionLower.ClearingCore
set_option Elab.async false
set_option linter.all false

section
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
theorem glen_second_cost7101 {m n : ℕ} (hs : 173500000000000000 ≤ m) (hj : n ≤ 83829) :
    8+p*8+n*(1+p*1) ≤ m-173316889118321015 :=
  le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)
      ((show 8+p*8+83829*(1+p*1) ≤ 173500000000000000-173316889118321015 by decide +kernel).trans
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
    ⟨h₀.deg,fun z hz => (show 176547 ≤ 178315 by decide).trans (h₀.mass z hz),h₀.bad⟩
  obtain ⟨e,he,hcard⟩ := Finset.exists_subset_card_eq
    (show criticalSize ≤ s.card from le_trans (by decide) hsize)
  have hh : Critical u f e := critical_of_size (h.sub he) hcard
  obtain ⟨G,P,Q,R,hg,hg',hr,he⟩ := Twin.reduce71 hh h
  have hbase := transfer_cost71 (le_trans (by decide) hsize)
  obtain ⟨v,hvsub,hv,h₁⟩ := remark71 (b:=133021931750570104) (n:=8+p*8) h hg hg' hr he univ (fun i _ ↦ mem_univ i)
    hbase le_rfl (fun i ↦ hr.cost u i s)
  obtain ⟨z,hz⟩ := card_pos.mp (lt_of_lt_of_le (by decide) hv)
  let J := univ \ zeros u f z
  have hj : J.card ≤ 83829 := by
    unfold J
    rw [card_sdiff_of_subset (subset_univ _),card_univ,IRSProfile.card_index]
    have hv : 178315 ≤ (zeros u f z).card := h₀.mass z (hvsub hz)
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
    (hp : ∀ z ∈ t, 178315 ≤ (S ∩ marks r (g z)).card)
    {Y₀ L : Finset K} (hy : S.image (P1.node : I → K) ⊆ Y₀) (hl : L ⊆ t) :
    ∃ U : Polynomial K, Instance Y₀ U g L 178315 (131071+B.natDegree-a) := by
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
    (hp : ∀ z ∈ t, 178315 ≤ (S ∩ marks r (g z)).card)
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
      (primary B V F w).D.natDegree 178315 (131071+B.natDegree-a)
      39 54 (39*178315+108*B.natDegree) H 600000000 q := by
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
    (hm : ∀ z ∈ t, 178315 ≤ (zeros u f z).card)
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
    (hsize : 264980728111395089 ≤ s.card) :
    ∃ S ⊆ s, ∃ P Q R, Marked u f S P Q R ∧
      ∃ U ⊆ S, 264940000000000000 ≤ U.card ∧ ∀ z ∈ U, Clear P Q z := by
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
    ⟨hf.deg,fun z hz => (show 176547 ≤ 178315 by decide).trans (hf.mass z hz),hf.bad⟩
  obtain ⟨S,hS,hcard,hmark⟩ := Challis71.restore_marked h₁ h (by omega) hJ hj'
  obtain ⟨U,hU,hcost,hgood⟩ := Challis71.clear_cost G S
  refine ⟨S,hS,P,Q,R,hmark,U,hU,?_,hgood⟩
  have h₀ : J.card + (degreeOf 0 P-G.B.natDegree) ≤ 14643 := by omega
  rw [show 1+p*1 = 2130706434 by decide +kernel] at hcard hcost
  omega
end Hemlock7101
theorem mere_chord_large7101 (h : Koala7101.Slices.Family u f s)
    (hsize : 264980728111395089 ≤ s.card) :
    ∃ r g t B V F a w, Chord r g t B V F a w ∧ 264940000000000000 ≤ t.card ∧
      ∀ z ∈ t, 178315 ≤ (marks r (g z)).card := by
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
end

section
set_option autoImplicit false

section Upper7101
/- Full grid version of the quota estimate from Estuary007. -/
namespace Koala73.Polar.Full7101
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 22000
open Finset
def scan (u q : ℕ) : Bool :=
  (List.range 45).all fun k => (List.range (45-k)).all fun j =>
    decide (k*(k*262144 + 2*u*k + 2*k*(30*178315-j*(131071-u))
      - k*k*(131071-u) - 262144*Quota71.loss k (30-j)) ≤ q)
theorem of_scan {u q : ℕ} (h : scan u q = true) :
    Pin71.Quota 44 30 262144 u 178315 (131071-u) q := by
  intro k j _ hkj
  have h₁ := List.all_eq_true.mp h k (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega)))
theorem below {u q b a : ℕ} (hu : b+a ≤ u)
    (hc : Pin71.Quota 44 30 262144 u 178315 (131071-u) q) :
    Pin71.Quota 44 30 262144 b 178315 (131071+b-a-2*b) q := by
  have hb : b ≤ u := by omega
  have hd : 131071-u ≤ 131071+b-a-2*b := by omega
  intro k j hk hkj
  refine le_trans ?_ (hc k j hk hkj)
  apply Nat.mul_le_mul_left
  have h₁ := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 2 hb)
  have h₂ := Nat.mul_le_mul_left (2*k)
    (Nat.sub_le_sub_left (Nat.mul_le_mul_left j hd) (30*178315))
  have h₃ := Nat.mul_le_mul_left (k*k) hd
  omega
theorem toll_c (n H : ℕ) : toll 44 H n 30 0 = 465*n*(H+1) := by
  rw [toll_formula,mul_zero,add_zero,show (∑ i : Fin 30, (30-i.val)) = 465 by decide +kernel]
theorem toll_p (b H p : ℕ) (h : 44*p ≤ H) :
    feeFast 44 H b 44 p = 990*b*(H+1)+15180*b*p :=
  fast_exact (t:=14190) h (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem supply_lower (E d H : ℕ) :
    45*E*(H+1) ≤ supply 44 E d H+990*d*(H+1) :=
  supply_floor (M:=44) (by decide +kernel) E d H
theorem room_enough (b a H : ℕ)
    (hh : 44*2130706433 ≤ H)
    (hc : 465*262144*(H+1)+(990*b*(H+1)+15180*b*1+
       (990*b*(H+1)+15180*b*2130706433))+990*(131071+b-a)*(H+1) <
        45*(30*178315+2*44*b)*(H+1)) :
    fastSpace 44 (30*178315+2*44*b) (131071+b-a) H 262144 30 b 44 1 b 2130706433 := by
  rw [fastSpace,toll_c,toll_p b H 1 (by omega),toll_p b H _ hh]
  exact Nat.add_lt_add_iff_right.mp (hc.trans_le (supply_lower ..))
theorem scan11305 : Pin71.Quota 44 30 262144 11305 178315 (131071-11305) 1664893164 :=
  of_scan (by decide +kernel)
theorem scan11381 : Pin71.Quota 44 30 262144 11381 178315 (131071-11381) 1669610712 :=
  of_scan (by decide +kernel)
theorem scan15091 : Pin71.Quota 44 30 262144 15091 178315 (131071-15091) 1900763336 :=
  of_scan (by decide +kernel)
theorem covers {b a : ℕ} (hl : 11304 ≤ b+a) (hu : b+a ≤ 15091) :
    ∃ H q, Pin71.Profile 2130706433 Box71.fieldSize73 264940000000000000 262144 b 178315
      (131071+b-a) 30 44 (30*178315+2*44*b) H 500000000 q := by
  by_cases case11382 : 11382 ≤ b+a
  · refine ⟨1110000000000,1900763336,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below (by omega) scan15091,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
  by_cases case11306 : 11306 ≤ b+a
  · refine ⟨1410000000000,1669610712,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below (by omega) scan11381,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
  refine ⟨1420000000000,1664893164,room_enough _ _ _ (by decide) ?_,?_,?_,by decide,
      ?_,?_,by decide,?_,?_,below (by omega) scan11305,by decide,?_,?_,?_,?_⟩ <;>
      (try simp only [Box71.fieldSize73]) <;> omega
end Koala73.Polar.Full7101
end Upper7101

section Reduction7101
/- Reduction of the 71.11 target to a scalar estimate and the remaining chord range. -/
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
    (ht : 264940000000000000 ≤ t.card)
    (hm : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card) :
    B.natDegree + a ≤ 11303 := by
  by_contra! hbig
  obtain ⟨H,q,hq⟩ := Full7101.covers (by omega) (h.scale_joint (by omega))
  obtain ⟨L,hl,hcard⟩ := exists_subset_card_eq ht
  have hp : ∀ z ∈ t, 178315 ≤ (univ ∩ marks r (g z)).card := by simpa using hm
  obtain ⟨U,hU⟩ := on_grid h hp (Y₀:=arena) (by exact Subset.rfl) hl
  have hv : Fintype.card K = Box71.fieldSize73 := Sol1.C64.native_field_card
  have hD : (secondary B V F w).D.natDegree = (primary B V F w).D.natDegree :=
    turn_degree _
  have hT : L.Nonempty := card_pos.mp (by omega)
  have hc : Pin71.Profile p (Fintype.card K) L.card arena.card
      (primary B V F w).D.natDegree 178315 (131071+B.natDegree-a)
      30 44 (30*178315+2*44*B.natDegree) H 500000000 q := by
    rw [hv,hcard,size_arena]
    exact hq
  have hI : Pin71.Impossible K p := Pin71.impossible
  exact hI hU (h.primary_works hl) (h.secondary_works hl) h.sep h.primary_fast h.secondary_fast
    hD (by decide : 0 < 44) hT hc

theorem positive (hl : CJ0.ScalarList 178315 9999999999999999)
    (h : Chord r g t B V F a w) (ht : 264940000000000000 ≤ t.card)
    (hm : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card) :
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
    (a : ℕ) (w : K), Chord r g t B V F a w → 264940000000000000 ≤ t.card →
    (∀ z ∈ t, 178315 ≤ (marks r (g z)).card) →
    a < B.natDegree → B.natDegree + a ≤ 11303 → False

theorem reduction (hl : CJ0.ScalarList 178315 9999999999999999)
    (hc : Exclusion) : ProtocolClaim 7116 417 1304 := by
  apply Koala7101.Protocol.frontier hl
  intro u s hs
  by_contra! hcard
  obtain ⟨f,hf⟩ := Koala7101.Slices.family_of_marks u s hs
  obtain ⟨r,g,t,B,V,F,a,w,h,ht,hm⟩ := mere_chord_large7101 hf hcard
  exact hc r g t B V F a w h ht hm (positive hl h (by omega) hm) (upper h (by omega) hm)

end Hemlock7101
end Koala73.Slices.Orbit
end
end Reduction7101
end

section
/- Adapted from eylonyogev’s 71.00 proof for the 178315 agreement threshold. -/
set_option linter.unusedSectionVars false

section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Polynomial Koala73.Protocol
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a b c : ℕ} {w : K}
theorem primitive (U W : Polynomial K) (hn : U ≠ 0) :
    ∃ R A D : Polynomial K, IsCoprime A D ∧ U = R*A ∧ W = R*D ∧
    R.natDegree + P0.amplitudeDegree A D = P0.amplitudeDegree U W := by
  obtain ⟨A,ha⟩ := gcd_dvd_left U W
  obtain ⟨D,hd⟩ := gcd_dvd_right U W
  have hr : gcd U W ≠ 0 := left_ne_zero_of_mul (ha ▸ hn : gcd U W * A ≠ 0)
  have hA : A ≠ 0 := right_ne_zero_of_mul (ha ▸ hn : gcd U W * A ≠ 0)
  obtain ⟨x,y,h⟩ := exists_gcd_eq_mul_add_mul U W
  refine ⟨gcd U W,A,D,⟨x,y,?_⟩,ha,hd,?_⟩
  · apply mul_left_cancel₀ hr
    calc
      _ = (gcd U W * A)*x + (gcd U W * D)*y := by ring
      _ = gcd U W * 1 := by rw [←ha,←hd,←h,mul_one]
  unfold P0.amplitudeDegree
  have he : U.natDegree = (gcd U W).natDegree + A.natDegree :=
    (congrArg natDegree ha).trans (natDegree_mul hr hA)
  by_cases hD : D = 0
  · have hW : W = 0 := hd.trans (by rw [hD,mul_zero])
    rw [he,hD,natDegree_zero,max_eq_left (Nat.zero_le _)]
    exact (max_eq_left (by rw [hW,natDegree_zero]; omega)).symm
  have he' : W.natDegree = (gcd U W).natDegree + D.natDegree :=
    (congrArg natDegree hd).trans (natDegree_mul hr hD)
  omega
variable (h : Chord r g t B V F a w)
include h
theorem amplitude :
    ∃ R A D : Polynomial K, IsCoprime A D ∧ F w = R*A ∧ F 1 - F 0 = R*D ∧
      R.natDegree + P0.amplitudeDegree A D = a := by
  have hn : F w ≠ 0 := fun he => h.safe _ h.anchor 0 (by rw [he,eval_zero])
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ t, z ≠ w := by
    by_contra! hh
    have ht := Finset.card_le_one.mpr (show ∀ x ∈ t, ∀ y ∈ t, x = y from
      fun x hx y hy => (hh _ hx).trans (hh _ hy).symm)
    have := h.large
    omega
  have he : C (z-w) * (F 1 - F 0) = F z - F w := by
    rw [h.affine z,h.affine w,map_sub]
    ring
  have hw := natDegree_sub_le (F z) (F w)
  rw [←he,natDegree_C_mul (sub_ne_zero.mpr hz'),h.height _ hz,h.height _ h.anchor,max_self] at hw
  have hq : P0.amplitudeDegree (F w) (F 1 - F 0) = a := by
    rw [P0.amplitudeDegree,h.height _ h.anchor,max_eq_left hw]
  rw [←hq]
  exact primitive _ _ hn
end Koala73.Slices.Orbit.Paired7101
end
end

/- DualModel71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Polynomial Koala73.Protocol
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a b c : ℕ} {w : K}
structure Realizes (r : I → K) (B V : Polynomial K) (F : Decoders) (a : ℕ) (w : K)
    {u : Words} (M : P1.ModelAt 11304 u ∅) : Prop where
  start : M.shift = w
  plane₀ : M.pencil₀ = 0
  plane₁ : M.pencil₁ = 0
  word : M.word = r
  norm : M.E = normalize B
  residue : M.Q + M.E * (V / M.E) = V
  amplitude : ∀ z, M.factor * M.amplitude z = F z
  fee : M.factor.natDegree + P0.amplitudeDegree M.A₀ M.A₁ = a
theorem model (h : Chord r g t B V F a w) (hb : B.natDegree+a ≤ 11304) :
    ∃ (u : Words) (M : P1.ModelAt 11304 u ∅), Realizes r B V F a w M := by
  obtain ⟨R,A,D,hcop,hA,hD,hfee⟩ := amplitude h
  let E := normalize B
  let Q := V % E
  have hn : E.Monic := monic_normalize h.nonzero
  have hd : E ∣ B := normalize_dvd_iff.mpr (dvd_refl B)
  have he : NoSites E := fun i hi => h.sites i (eval_eq_zero_of_dvd_of_eval_eq_zero hd hi)
  have hR : R ∣ F w := ⟨A,hA⟩
  have hr : NoSites R := fun i hi => h.safe _ h.anchor i (eval_eq_zero_of_dvd_of_eval_eq_zero hR hi)
  have hf := (h.clean w h.anchor).of_isCoprime_of_dvd_left hd
  have hq : IsCoprime Q E := by
    have hv := h.slope.symm.of_isCoprime_of_dvd_right hd
    rw [← EuclideanDomain.mod_add_div V E] at hv
    exact hv.of_add_mul_left_left
  let u₁ (i : I) := (Q.eval (P1.node i) + R.eval (P1.node i) * D.eval (P1.node i) * r i) /
    E.eval (P1.node i)
  let u₀ (i : I) := (R.eval (P1.node i) * A.eval (P1.node i) * r i) / E.eval (P1.node i) - w * u₁ i
  let u : Words := ![u₀,u₁]
  have h₀ : ∀ i, E.eval (P1.node i) * (u 0 i + w * u 1 i - (0 : Polynomial K).eval (P1.node i)) =
      R.eval (P1.node i) * A.eval (P1.node i) * r i := by
    intro i
    change _ * (u₀ i + w*u₁ i - _) = _
    rw [eval_zero,sub_zero]
    unfold u₀
    rw [sub_add_cancel,mul_div_cancel₀ _ (he i)]
  have h₁ : ∀ i, E.eval (P1.node i) * (u 1 i - (0 : Polynomial K).eval (P1.node i)) =
      Q.eval (P1.node i) + R.eval (P1.node i) * D.eval (P1.node i) * r i := by
    intro i
    change _ * (u₁ i - _) = _
    rw [eval_zero,sub_zero]
    exact mul_div_cancel₀ _ (he i)
  have hE : E.natDegree = B.natDegree := natDegree_normalize
  let M : P1.ModelAt 11304 u ∅ := {
    shift := w, pencil₀ := 0, pencil₁ := 0
    pencil₀_degree := by rw [degree_zero]; exact WithBot.bot_lt_coe _
    pencil₁_degree := by rw [degree_zero]; exact WithBot.bot_lt_coe _
    E := E, factor := R, Q := Q, A₀ := A, A₁ := D, word := r
    word_fixed := h.prime
    word_deleted := fun i hi => (Finset.notMem_empty i hi).elim
    E_monic := hn, E_nodes := he, factor_nodes := fun i _ => hr i
    coprime_factor := hf.of_isCoprime_of_dvd_right hR
    offset_proper := degree_mod_lt _ hn.ne_zero, offset_reduced := hq
    adjacent_coprime := (h.sep.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right (_root_.map_dvd turn hd)
    amplitudes_primitive := hcop
    first_amplitude_unit := hf.symm.of_isCoprime_of_dvd_left ⟨R,hA.trans (mul_comm ..)⟩
    height_bound := by omega
    first_word := fun i _ => h₀ i, second_word := fun i _ => h₁ i }
  refine ⟨u,M,rfl,rfl,rfl,rfl,rfl,EuclideanDomain.mod_add_div _ _,?_,hfee⟩
  intro z
  change R * (A + C (z-w) * D) = F z
  calc
    _ = F w + C (z-w) * (F 1 - F 0) := by rw [hA,hD]; ring
    _ = F z := by rw [h.affine z,h.affine w,map_sub]; ring
end Koala73.Slices.Orbit.Paired7101
end
end

/- DualJoint71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Polynomial Koala73.Protocol FrobeniusLocator
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a b c : ℕ} {w : K}
variable {u : Words} {M : P1.ModelAt 11304 u ∅}
theorem code_bound {P : Polynomial K} (hp : P.degree < P0.k) : P.natDegree ≤ 131071 := by
  by_cases he : P = 0
  · rw [he,natDegree_zero]; decide
  exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt he).mpr hp)
theorem reduced_bound (M : P1.ModelAt 11304 u ∅) : M.Q.natDegree ≤ M.E.natDegree := by
  by_cases he : M.Q = 0
  · rw [he,natDegree_zero]; exact Nat.zero_le _
  exact (natDegree_lt_natDegree he M.offset_proper).le
theorem nojoint (H : Realizes r B V F a w M) (hb : 0 < B.natDegree)
    {S : Finset I} (hs : 178315 ≤ S.card) :
    ¬(ExtendsOn P1.node (u 0) P0.k S ∧ ExtendsOn P1.node (u 1) P0.k S) := by
  rintro ⟨⟨P,hp,hx⟩,⟨Q,hq,hy⟩⟩
  let W := M.A₀ * Q - M.A₁ * (P + C M.shift * Q)
  have hd : M.E * W = M.A₀ * M.Q := by
    apply sub_eq_zero.mp
    by_contra hn
    have hsz : S.card ≤ (M.E * W - M.A₀ * M.Q).natDegree := by
      apply Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hn P1.node.injective.injOn
      intro i hi
      have h0 := M.first_word i (Finset.notMem_empty _)
      have h1 := M.second_word i (Finset.notMem_empty _)
      rw [H.plane₀,eval_zero,sub_zero] at h0
      rw [H.plane₁,eval_zero,sub_zero] at h1
      simp only [W,eval_sub,eval_add,eval_mul,eval_C,hx i hi,hy i hi]
      linear_combination M.A₀.eval (P1.node i) * h1 - M.A₁.eval (P1.node i) * h0
    have hmax := M.height_bound
    unfold P0.amplitudeDegree at hmax
    have hc : (P + C M.shift * Q).natDegree ≤ 131071 :=
      (natDegree_add_le ..).trans (max_le (code_bound hp) ((natDegree_C_mul_le ..).trans (code_bound hq)))
    have hW : W.natDegree ≤ 142375 := by
      apply (natDegree_sub_le ..).trans
      exact max_le (natDegree_mul_le.trans (by have := code_bound hq; omega))
        (natDegree_mul_le.trans (by omega))
    have hq' := reduced_bound M
    have hu : (M.E * W - M.A₀ * M.Q).natDegree ≤ 153679 := by
      apply (natDegree_sub_le ..).trans
      exact max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega))
    omega
  have he := (M.first_amplitude_unit.mul_left M.offset_reduced).symm.isUnit_of_dvd
    (show M.E ∣ M.A₀ * M.Q from ⟨W,hd.symm⟩)
  have hz := natDegree_eq_zero_of_isUnit he
  rw [H.norm,natDegree_normalize] at hz
  omega
end Koala73.Slices.Orbit.Paired7101
end
end

/- DualMark71 -/
section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Polynomial Koala73.Protocol
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a b c : ℕ} {w z : K}
variable {u : Words} {M : P1.ModelAt 11304 u ∅}
variable (h : Chord r g t B V F a w) (H : Realizes r B V F a w M)
include H in
theorem overhead : M.overhead = (B.natDegree : ℤ) - a := by
  have := H.fee
  rw [P1.ModelAt.overhead,H.norm,natDegree_normalize]
  omega
include h H
theorem quotient (hz : z ∈ t) :
    ∃ P : Polynomial K, M.E * P = C (M.label z) * M.Q + M.factor * M.amplitude z * g z ∧
      P.degree < P0.k := by
  have hd : M.E ∣ C (M.label z) * M.Q + M.factor * M.amplitude z * g z := by
    rw [H.amplitude,P1.ModelAt.label,H.start]
    have h₀ : M.E ∣ C (z-w) * V + F z * g z := by rw [H.norm]; exact normalize_dvd_iff.mpr (h.residue z hz)
    have h₁ : M.E ∣ C (z-w) * (M.E * (V / M.E)) :=
      dvd_mul_of_dvd_right (dvd_mul_right ..) _
    convert dvd_sub h₀ h₁ using 1
    linear_combination C (z-w) * H.residue
  obtain ⟨P,hP⟩ := hd
  refine ⟨P,hP.symm,?_⟩
  by_cases hn : P = 0
  · rw [hn,degree_zero]; exact WithBot.bot_lt_coe _
  have he : M.E.natDegree = B.natDegree := by rw [H.norm,natDegree_normalize]
  have hq := (natDegree_C_mul_le (M.label z) M.Q).trans (reduced_bound M)
  have h₀ : (M.factor * M.amplitude z * g z).natDegree ≤ 131071+B.natDegree := by
    rw [H.amplitude]
    apply natDegree_mul_le.trans
    rw [h.height z hz]
    have := h.price
    have := h.degree z hz
    omega
  have hm := natDegree_add_le (C (M.label z) * M.Q) (M.factor * M.amplitude z * g z)
  rw [hP,natDegree_mul M.E_monic.ne_zero hn] at hm
  apply (natDegree_lt_iff_degree_lt hn).mp
  change P.natDegree < 131072
  omega
theorem mark (hz : z ∈ t) (hm : 178315 ≤ (marks r (g z)).card) :
    Nonempty (P1.MarkAt (A:=178315) M z (g z)) := by
  obtain ⟨P,hP,hk⟩ := quotient h H hz
  have hh (i : I) (hi : i ∈ marks r (g z)) : (g z).eval (P1.node i) = M.word i := by
    rw [H.word]
    exact (Finset.mem_filter.mp hi).2
  have hh' (i : I) (hi : i ∈ marks r (g z)) : P.eval (P1.node i) = u 0 i + z * u 1 i := by
    apply mul_left_cancel₀ (M.E_nodes i)
    have he := congrArg (fun T : Polynomial K => T.eval (P1.node i)) hP
    simp only [P1.ModelAt.amplitude,P1.ModelAt.label,eval_mul,eval_add,eval_C,hh i hi] at he
    have h0 := M.first_word i (Finset.notMem_empty _)
    have h1 := M.second_word i (Finset.notMem_empty _)
    rw [H.plane₀,eval_zero,sub_zero] at h0
    rw [H.plane₁,eval_zero,sub_zero] at h1
    linear_combination he - h0 - (z-M.shift) * h1
  let bad : P1.BadMarkAt 178315 u z := ⟨marks r (g z),P,hm,hk,hh',nojoint H h.width hm⟩
  refine ⟨bad,by simp,h.fixed z hz,Or.inr ?_,hh,?_,?_⟩
  · rw [overhead H]
    change _ ≤ (131072 : ℤ) - 1 + _
    have := h.degree _ hz
    have := h.price
    omega
  · have he := (h.clean z hz).symm.of_isCoprime_of_dvd_right
      (show M.E ∣ B from H.norm.symm ▸ normalize_dvd_iff.mpr (dvd_refl B))
    rw [←H.amplitude] at he
    exact he.of_mul_left_right
  · rw [P1.ModelAt.decoder,H.plane₀,H.plane₁,mul_zero,sub_zero,sub_zero]
    change M.E * P - _ = _
    rw [hP,add_sub_cancel_left]
end Koala73.Slices.Orbit.Paired7101
end
end


noncomputable section
namespace Koala73.Slices.Orbit.Paired7101
open Koala73.Protocol
open scoped Classical
variable {r : I → K} {g F : Decoders} {t : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
theorem family (h : Chord r g t B V F a w) (hb : B.natDegree+a ≤ 11303)
    (hm : ∀ z ∈ t, 178315 ≤ (marks r (g z)).card) :
    ∃ (u : Words) (M : P1.ModelAt 11304 u ∅) (U : P1.FamilyAt 178315 M t),
    Realizes r B V F a w M ∧ M.E.natDegree = B.natDegree ∧
    M.overhead = (B.natDegree : ℤ)-a ∧ U.scalar = g ∧ M.word = r := by
  obtain ⟨u,M,H⟩ := model h (by omega)
  let U : P1.FamilyAt 178315 M t :=
    ⟨g,fun z hz => (mark h H hz (hm z hz)).some,h.inj⟩
  exact ⟨u,M,U,H,by rw [H.norm,Polynomial.natDegree_normalize],overhead H,rfl,H.word⟩
end Koala73.Slices.Orbit.Paired7101
end
end
