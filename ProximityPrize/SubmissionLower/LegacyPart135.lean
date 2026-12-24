-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart134

set_option Elab.async false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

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
variable {w y c : K} {T : Descent u f s t P Q R w} {C : Conductor T}
namespace Kernel
variable (G : Kernel C)
theorem loss_fixed {L : Polynomial K} (hz : z ∈ t)
    (hl : T.g z - T.g w = G.loss * L) :
    G.loss * L = turn G.loss * turn L := by
  rw [←map_mul,←hl,map_sub,T.fixed z hz,T.fixed w T.center]
theorem basis : ∃ D, Generator G.loss (turn G.loss) D := by
  obtain ⟨z,hz,hne⟩ := exists_mem_ne (lt_of_lt_of_le (by decide) T.mass) w
  obtain ⟨q,hq⟩ := G.loss_gap hz
  have hn : q ≠ 0 := by
    intro h
    rw [h,mul_zero] at hq
    exact hne (T.inj hz T.center (sub_eq_zero.mp hq))
  exact generator G.loss_ne hn (G.loss_fixed hz hq)
theorem length {D : Polynomial K} (hD : Generator G.loss (turn G.loss) D) :
    ∀ z ∈ t, G.loss * D ∣ T.g z - T.g w := by
  intro z hz
  obtain ⟨q,hq⟩ := G.loss_gap hz
  obtain ⟨v,_,hv⟩ := hD.span (G.loss_fixed hz hq)
  exact ⟨v,by rw [hq,hv,mul_assoc]⟩
def toll (D : Polynomial K) := G.fee + D.natDegree
theorem fixed_list {D : Polynomial K} (hD : Generator G.loss (turn G.loss) D) :
    ∃ r' g', Scalar r' g' t (131071 + G.B.natDegree - G.toll D) ∧
      ∀ z ∈ t, T.g z - T.g w = (G.loss * D) * g' z := by
  have hn := mul_ne_zero G.loss_ne hD.nonzero
  have hi : NoSites (G.loss*D) := by
    intro i
    rw [Polynomial.eval_mul]
    exact mul_ne_zero (G.loss_sites i) (hD.sites i)
  have hf : turn (G.loss*D) = G.loss*D := (map_mul turn _ _).trans hD.acts.symm
  choose! g' hg using G.length hD
  let r' := fun i => (T.word i - Polynomial.eval (P1.node i) (T.g w)) /
    Polynomial.eval (P1.node i) (G.loss*D)
  refine ⟨r',g',⟨⟨?_,?_,?_,T.mass⟩,?_,?_⟩,hg⟩
  · intro z hz y hy he
    apply T.inj hz hy
    suffices T.g z - T.g w = T.g y - T.g w from sub_left_inj.mp this
    rw [hg z hz,hg y hy,he]
  · intro z hz
    by_cases ha : g' z = 0
    · simp [ha]
    have hx := (Polynomial.natDegree_sub_le (T.g z) (T.g w)).trans
      (max_le (T.degree hz) (T.degree T.center))
    rw [hg z hz,Polynomial.natDegree_mul hn ha,
      Polynomial.natDegree_mul G.loss_ne hD.nonzero,G.loss_degree] at hx
    obtain ⟨ha',hb'⟩ := C.size
    have hc := G.splitL
    unfold toll fee
    omega
  · intro z hz
    apply (T.scalar.mass z hz).trans
    apply card_le_card
    intro i hi'
    refine mem_filter.mpr ⟨mem_univ i,(eq_div_iff (hi i)).mpr ?_⟩
    rw [mul_comm,←Polynomial.eval_mul,←hg z hz,Polynomial.eval_sub,(mem_filter.mp hi').2]
  · intro i
    dsimp only [r']
    rw [map_div₀,map_sub,T.prime,←eval_turn,←eval_turn,hf,T.fixed w T.center]
  · intro z hz
    apply mul_left_cancel₀ hn
    have hx := congrArg turn (hg z hz)
    rw [map_sub,T.fixed z hz,T.fixed w T.center,map_mul,hf] at hx
    exact hx.symm.trans (hg z hz)
end Kernel
end Koala73.Slices.Orbit
end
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
variable {w y c : K} {T : Descent u f s t P Q R w} {C : Conductor T}
namespace Kernel
variable (G : Kernel C)
theorem scale_linear (c : K) :
    G.scale c = G.scale 0 + Polynomial.C c * (G.scale 1 - G.scale 0) := by
  obtain ⟨z,hz,hn⟩ := exists_mem_ne (lt_of_lt_of_le (by decide) T.mass) w
  obtain ⟨q,hq⟩ := G.loss_gap hz
  have hne : q ≠ 0 := by
    intro h
    rw [h,mul_zero] at hq
    exact hn (T.inj hz T.center (sub_eq_zero.mp hq))
  apply mul_right_cancel₀ hne
  rw [add_mul,mul_assoc,sub_mul,←G.compare_read hz T.center hq,
    ←G.compare_read hz T.center hq,←G.compare_read hz T.center hq]
  simp only [Lift.read,map_zero,map_one,zero_mul,one_mul,add_zero]
  ring
theorem one_gap {D : Polynomial K}
    (he : ∀ z ∈ t, T.g z - T.g w = (G.loss * D) * g z)
    (hz : z ∈ t) (hy : y ∈ t) :
    T.g z - T.g y = G.loss * (D * (g z - g y)) := by
  rw [←sub_sub_sub_cancel_right (T.g z) (T.g y) (T.g w),he z hz,he y hy,←mul_sub,mul_assoc]
theorem remap (H : Minimal G) {D : Polynomial K}
    (he : ∀ z ∈ t, T.g z - T.g w = (G.loss * D) * g z)
    (hz : z ∈ t) (hy : y ∈ t) (hn : z ≠ y) :
    IsCoprime G.B D ∧ IsCoprime G.B (g z - g y) := by
  have hh : T.g z - T.g y = G.loss * (D * (g z - g y)) := G.one_gap he hz hy
  have ha := H.residue_prime hz hy hn hh
  exact ⟨ha.of_isCoprime_of_dvd_right (dvd_mul_right _ _),
    ha.of_isCoprime_of_dvd_right (dvd_mul_left _ _)⟩
theorem toll_limit {D : Polynomial K} (hD : Generator G.loss (turn G.loss) D) :
    G.toll D ≤ G.B.natDegree + 3464 := by
  obtain ⟨_,_,hs,_⟩ := G.fixed_list hD
  have hh := Rect.cutoff2 hs.toPacket
  omega
theorem toll_floor (D : Polynomial K) : degreeOf 0 P ≤ G.B.natDegree + G.toll D := by
  have hh := C.heightH
  have hs := C.size.1
  have hx := G.splitL
  unfold toll fee
  omega
end Kernel
end Koala73.Slices.Orbit
end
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
variable {w y c : K} {B V : Polynomial K} {r : I → K} {F : Decoders}
structure Chord (r : I → K) (g : Decoders) (t : Finset K)
    (B V : Polynomial K) (F : Decoders) (a : ℕ) (w : K) : Prop
    extends Scalar r g t (131071 + B.natDegree - a) where
  anchor : w ∈ t
  zero : g w = 0
  nonzero : B ≠ 0
  sites : NoSites B
  sep : IsCoprime B (turn B)
  width : 1 ≤ B.natDegree
  cap : B.natDegree ≤ 21100
  price : a ≤ B.natDegree + 3464
  slope : IsCoprime B V
  affine : ∀ c, F c = F 0 + Polynomial.C c * (F 1 - F 0)
  safe : ∀ z ∈ t, NoSites (F z)
  height : ∀ z ∈ t, (F z).natDegree = a
  clean : ∀ z ∈ t, IsCoprime B (F z)
  apart : ∀ z ∈ t, ∀ y ∈ t, z ≠ y → IsCoprime B (g z - g y)
  residue : ∀ z ∈ t, B ∣ Polynomial.C (z-w)*V + F z * g z
variable {T : Descent u f s t P Q R w} {C : Conductor T}
namespace Kernel
variable (G : Kernel C)
theorem fine_bdegree : G.B.natDegree ≤ 21100 := by
  have he := G.splitL
  have hs := C.size.1
  have hh := (le_max_left ..).trans (Cut.Further.fine_width T.h)
  omega
theorem chord (H : Minimal G) {D : Polynomial K} (hD : Generator G.loss (turn G.loss) D)
    (hp : Scalar r g t (131071 + G.B.natDegree - G.toll D))
    (he : ∀ z ∈ t, T.g z - T.g w = (G.loss * D) * g z) :
    Chord r g t G.B (G.reduced w T.center).V (fun c => G.scale c * D) (G.toll D) w := by
  have hw : g w = 0 := by
    have ha := he w T.center
    rw [sub_self] at ha
    exact (mul_eq_zero.mp ha.symm).resolve_left (mul_ne_zero G.loss_ne hD.nonzero)
  obtain ⟨z,hz,hn⟩ := exists_mem_ne (lt_of_lt_of_le (by decide) T.mass) w
  have hc := (G.remap H he hz T.center hn).1
  refine ⟨hp,T.center,hw,G.b_ne,G.b_sites,G.b_sep,G.degreeB,G.fine_bdegree,
    G.toll_limit hD,H.slope,?_,?_,?_,?_,?_,?_⟩
  · intro c
    rw [G.scale_linear c,add_mul,mul_assoc,sub_mul]
  · intro x hx i
    rw [Polynomial.eval_mul]
    exact mul_ne_zero (G.scale_sites hx i) (hD.sites i)
  · intro x hx
    have hne : G.scale x ≠ 0 := fun h => G.scale_sites hx (Classical.arbitrary I)
      (by rw [h,Polynomial.eval_zero])
    rw [Polynomial.natDegree_mul hne hD.nonzero,G.scale_degree hx,toll]
  · exact fun x hx => (H.coprime hx).mul_right hc
  · exact fun x hx y hy hne => (G.remap H he hx hy hne).2
  intro x hx
  have hh := G.one_gap he hx T.center
  rw [hw,sub_zero] at hh
  rw [mul_assoc (G.scale x)]
  exact G.read_residue hx T.center hh
end Kernel
end Koala73.Slices.Orbit
end
end
