-- Modified for Koala 71.00. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.LegacyPart131
import ArkLib.Data.CodingTheory.HiddenDerivative.Parameters.FirstOrder.AgreementCounting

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
variable {A B S T : Polynomial K}
structure Generator (A B S : Polynomial K) : Prop where
  live : A ≠ 0
  nonzero : S ≠ 0
  acts : A * S = B * turn S
  least : ∀ T : Polynomial K, T ≠ 0 → A * T = B * turn T → S.natDegree ≤ T.natDegree
theorem generator (ha : A ≠ 0) (ht : T ≠ 0) (he : A * T = B * turn T) :
    ∃ S, Generator A B S := by
  have hx : ∃ n : ℕ, ∃ U : Polynomial K, U ≠ 0 ∧ A * U = B * turn U ∧ U.natDegree = n :=
    ⟨_,T,ht,he,rfl⟩
  obtain ⟨S,hs,hb,hd⟩ := Nat.find_spec hx
  exact ⟨S,ha,hs,hb,fun U hu he => hd.le.trans (Nat.find_min' hx ⟨U,hu,he,rfl⟩)⟩
theorem Generator.ratio (g : Generator A B S) (he : A * T = B * turn T) :
    T * turn S = turn T * S := by
  apply mul_left_cancel₀ g.live
  rw [←mul_assoc,he,mul_left_comm A, g.acts,mul_assoc,mul_left_comm B]
theorem Generator.fixed (g : Generator A B S) (he : A * T = B * turn T) :
    σ (T.leadingCoeff / S.leadingCoeff) = T.leadingCoeff / S.leadingCoeff := by
  have hh := congrArg Polynomial.leadingCoeff (g.ratio he)
  change (T*S.map σ).leadingCoeff = (T.map σ *S).leadingCoeff at hh
  rw [Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_map,Polynomial.leadingCoeff_map] at hh
  have hn := Polynomial.leadingCoeff_ne_zero.mpr g.nonzero
  rw [map_div₀,div_eq_div_iff ((map_ne_zero σ).mpr hn) hn]
  exact hh.symm
theorem Generator.sites (g : Generator A B S) : NoSites S := by
  intro i hi
  obtain ⟨U,hU⟩ := Polynomial.dvd_iff_isRoot.mpr (show S.IsRoot (P1.node i) from hi)
  let M := Polynomial.X - Polynomial.C (P1.node i)
  change S = M * U at hU
  have hm : M ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hf : turn M = M := by
    change (Polynomial.X - Polynomial.C (P1.node i)).map σ = _
    rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
      show σ (P1.node i) = P1.node i from FrobeniusLocator.Native.native_domain_fixed i]
  have he := g.acts
  rw [hU,map_mul,hf,mul_left_comm A,mul_left_comm B] at he
  have hu : U ≠ 0 := right_ne_zero_of_mul (hU ▸ g.nonzero : M * U ≠ 0)
  have hl := g.least U hu (mul_left_cancel₀ hm he)
  rw [hU,Polynomial.natDegree_mul hm hu,show M.natDegree = 1 from
    Polynomial.natDegree_X_sub_C _] at hl
  omega
end Koala73.Slices.Orbit
end
end

section
set_option autoImplicit false
set_option maxHeartbeats 145000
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
variable {A B S T : Polynomial K}
theorem Generator.peel (g : Generator A B S) (ht : T ≠ 0) (he : A * T = B * turn T) :
    ∃ M, turn M = M ∧ (T - S*M).degree < T.degree := by
  let c := T.leadingCoeff / S.leadingCoeff
  have hc : c ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ht)
    (Polynomial.leadingCoeff_ne_zero.mpr g.nonzero)
  let j := T.natDegree - S.natDegree
  let M := Polynomial.C c * Polynomial.X ^ j
  have hm : M ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr hc)
    (pow_ne_zero _ Polynomial.X_ne_zero)
  refine ⟨M,?_,Polynomial.degree_sub_lt_left ?_ ht ?_⟩
  · change (Polynomial.C c * Polynomial.X^j).map σ = _
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
      show σ c = c from g.fixed he]
  · rw [Polynomial.degree_eq_natDegree ht,
      Polynomial.degree_eq_natDegree (mul_ne_zero g.nonzero hm),
      Polynomial.natDegree_mul g.nonzero hm,
      show M.natDegree = j from Polynomial.natDegree_C_mul_X_pow _ _ hc,
      Nat.add_sub_of_le (g.least T ht he)]
  · rw [Polynomial.leadingCoeff_mul,show M.leadingCoeff = c from
      Polynomial.leadingCoeff_C_mul_X_pow _ _,mul_div_cancel₀ _
        (Polynomial.leadingCoeff_ne_zero.mpr g.nonzero)]
theorem Generator.span (g : Generator A B S) (he : A * T = B * turn T) :
    ∃ N : Polynomial K, turn N = N ∧ T = S*N := by
  induction h : T.natDegree using Nat.strong_induction_on generalizing T with
  | ind n ih =>
  by_cases ht : T = 0
  · exact ⟨0,map_zero _,by rw [mul_zero,ht]⟩
  obtain ⟨M,hm,hd⟩ := g.peel ht he
  by_cases hr : T-S*M = 0
  · exact ⟨M,hm,sub_eq_zero.mp hr⟩
  have hh : A * (T-S*M) = B * turn (T-S*M) := by
    rw [mul_sub,map_sub,map_mul,hm,mul_sub,he,←mul_assoc A,g.acts,mul_assoc B (turn S) M]
  obtain ⟨N,hn,hN⟩ := ih (T-S*M).natDegree (((Polynomial.natDegree_lt_natDegree_iff hr).mpr hd).trans_eq h) hh rfl
  exact ⟨N+M,by rw [map_add,hn,hm],by rw [mul_add,←hN,sub_add_cancel]⟩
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
variable {w : K}
structure Tower (u : Words) (f : Decoders) (s t : Finset K) (P Q R : Form3) (w : K) where
  h : Marked u f s P Q R
  sub : t ⊆ s
  mass : 132973481616967378 ≤ t.card
  good : ∀ z ∈ t, Clear P Q z
  center : w ∈ t
  W : ∀ z ∈ t, Lift u f z (value w P)
namespace Tower
variable (T : Tower u f s t P Q R w) {y : K}
def base := T.W w T.center
def step (z : K) (hz : z ∈ t) := (T.W z hz).read w - T.base.read w
theorem inject (hz : z ∈ t) (hy : y ∈ t) (he : T.step z hz = T.step y hy) :
    z = y := by
  have hc := T.good w T.center
  exact (T.W z hz).inject (T.W y hy) T.h hc (T.sub hz) (T.sub hy)
    hc.right.1 (sub_left_inj.mp he)
theorem eqn (hz : z ∈ t) : turn (value w P) * T.step z hz =
    -value w Q * turn (T.step z hz) :=
  (T.W z hz).twisted_diff T.base T.h (T.sub hz) (T.sub T.center)
include T in
theorem scaled : ∃ S, Generator (turn (value w P)) (-value w Q) S := by
  have hh : 1 < t.card := lt_of_lt_of_le (by decide) T.mass
  obtain ⟨z,hz,y,hy,hne⟩ := one_lt_card.mp hh
  have hx : T.step z hz - T.step y hy ≠ 0 :=
    sub_ne_zero.mpr fun h => hne (T.inject hz hy h)
  apply generator (A:=turn (value w P)) (Polynomial.map_ne_zero (T.good w T.center).left.1) hx
  rw [map_sub,mul_sub,mul_sub,T.eqn hz,T.eqn hy]
theorem factor (hz : z ∈ t) (d : K) :
    value w Q * ((T.W z hz).read d - T.base.read d) = value d Q * T.step z hz := by
  have hx := ((T.W z hz).skew_id T.h (T.sub hz) w d).trans
    (T.base.skew_id T.h (T.sub T.center) w d).symm
  rw [step]
  linear_combination hx
end Tower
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
variable {w : K}
structure Descent (u : Words) (f : Decoders) (s t : Finset K) (P Q R : Form3) (w : K)
    extends Tower u f s t P Q R w where
  S : Polynomial K
  initial : Generator (turn (value w P)) (-value w Q) S
  g : Decoders
  fixed : ∀ z ∈ t, turn (g z) = g z
  split : ∀ z, ∀ hz : z ∈ t, toTower.step z hz = S * g z
theorem descend (T : Tower u f s t P Q R w) :
    Nonempty (Descent u f s t P Q R w) := by
  obtain ⟨S,hS⟩ := T.scaled
  have hx (z : K) (hz : z ∈ t) := hS.span (T.eqn hz)
  choose! g hg he using hx
  exact ⟨T,S,hS,g,hg,he⟩
namespace Descent
variable (T : Descent u f s t P Q R w) {y : K}
theorem inj : Set.InjOn T.g (t : Set K) := by
  intro a ha b hb he
  exact T.toTower.inject ha hb (by rw [T.split a ha,T.split b hb,he])
theorem degree (hz : z ∈ t) : (T.g z).natDegree ≤
    131071 + degreeOf 0 P - T.S.natDegree := by
  by_cases hg : T.g z = 0
  · simp [hg]
  have hd := (Polynomial.natDegree_sub_le ..).trans (max_le ((T.W z hz).cap w) (T.base.cap w))
  change (T.toTower.step z hz).natDegree ≤ _ at hd
  rw [T.split z hz,Polynomial.natDegree_mul T.initial.nonzero hg,(T.good w T.center).left.2] at hd
  omega
def received (i : I) : K :=
  (Polynomial.eval (P1.node i) (value w P)*(u 0 i + w*u 1 i) -
    Polynomial.eval (P1.node i) (T.base.read w)) / Polynomial.eval (P1.node i) T.S
theorem at_hit (hz : z ∈ t) (hi : i ∈ zeros u f z) :
    Polynomial.eval (P1.node i) (T.g z) = T.received i := by
  apply (eq_div_iff (T.initial.sites i)).mpr
  have hx := congrArg (Polynomial.eval (P1.node i)) (T.split z hz)
  rw [Tower.step,Polynomial.eval_sub,Polynomial.eval_mul,(T.W z hz).at_hit hi] at hx
  exact (mul_comm ..).trans hx.symm
def word (i : I) := if i ∈ active u f t then T.received i else 0
theorem hit (hz : z ∈ t) (hi : i ∈ zeros u f z) :
    Polynomial.eval (P1.node i) (T.g z) = T.word i := by
  rw [word,if_pos (show i ∈ active u f t from mem_biUnion.mpr ⟨z,hz,hi⟩)]
  exact T.at_hit hz hi
theorem prime (i : I) : σ (T.word i) = T.word i := by
  by_cases hi : i ∈ active u f t
  · obtain ⟨z,hz,hx⟩ := mem_biUnion.mp (show i ∈ t.biUnion (zeros u f) from hi)
    rw [←T.hit hz hx,←eval_turn,T.fixed z hz]
  rw [word,if_neg hi,map_zero]
end Descent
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
variable {w : K}
def marks (r : I → K) (H : Polynomial K) := univ.filter fun i =>
  Polynomial.eval (P1.node i) H = r i
structure Packet (r : I → K) (g : Decoders) (t : Finset K) (d : ℕ) : Prop where
  inj : Set.InjOn g (t : Set K)
  degree : ∀ z ∈ t, (g z).natDegree ≤ d
  mass : ∀ z ∈ t, 176547 ≤ (marks r (g z)).card
  large : 132973481616967378 ≤ t.card
structure Scalar (r : I → K) (g : Decoders) (t : Finset K) (d : ℕ) : Prop
    extends Packet r g t d where
  prime : ∀ i, σ (r i) = r i
  fixed : ∀ z ∈ t, turn (g z) = g z
theorem Descent.scalar (T : Descent u f s t P Q R w) :
    Scalar T.word T.g t (131071 + degreeOf 0 P - T.S.natDegree) := by
  refine ⟨⟨T.inj,fun _ hz => T.degree hz,?_,T.mass⟩,T.prime,T.fixed⟩
  intro z hz
  apply (T.h.family.mass z (T.sub hz)).trans
  exact card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ i,T.hit hz hi⟩)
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
variable {w y c : K} {L : Polynomial K}
theorem Lift.label (W : Lift u f z L) (h : Family u f s) (hz : z ∈ s)
    (hl : L ≠ 0) (hn : NoSites L) (hd : L.natDegree ≤ 22737) :
    L ∣ W.read c ↔ z = c := by
  have hx : L ∣ W.read z := by rw [W.self h hz hd];exact dvd_mul_right _ _
  refine ⟨fun hc => ?_,fun he => he ▸ hx⟩
  by_contra he
  have dv : L ∣ W.V := by
    have hh : L ∣ Polynomial.C (z-c)*W.V := by
      rw [map_sub,sub_mul,←add_sub_add_left_eq_sub _ _ W.U]
      exact dvd_sub hx hc
    have ht := (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr he)).map Polynomial.C
    obtain ⟨a,ha⟩ := (ht.dvd : Polynomial.C (z-c) ∣ 1)
    have hv := dvd_mul_of_dvd_left hh a
    rwa [mul_right_comm,←ha,one_mul] at hv
  have du : L ∣ W.U := by
    rw [←add_sub_cancel_right W.U (Polynomial.C z * W.V)]
    exact dvd_sub hx (dvd_mul_of_dvd_right dv _)
  exact W.bad h hz hl (fun i _ => hn i) du dv
namespace Descent
variable (T : Descent u f s t P Q R w)
theorem gap (hz : z ∈ t) (hy : y ∈ t) (c : K) :
    value w Q * ((T.W z hz).read c - (T.W y hy).read c) =
      value c Q * T.S * (T.g z - T.g y) := by
  have ha := T.toTower.factor hz c
  have hb := T.toTower.factor hy c
  rw [T.split z hz] at ha
  rw [T.split y hy] at hb
  linear_combination ha - hb
theorem pole (hz : z ∈ t) (hy : y ∈ t)
    (hd : value w P ∣ value y Q * T.S * (T.g z - T.g y)) : z = y := by
  have hc := T.good w T.center
  have hh := T.h.family
  have he := smallP T.h w
  rw [←T.gap hz hy y] at hd
  have hl := hc.rel.dvd_of_dvd_mul_left hd
  apply ((T.W z hz).label hh (T.sub hz) hc.left.1 (fun i => (hc.nonvanishing i).1) he).mp
  have ha : value w P ∣ (T.W y hy).read y := by
    rw [(T.W y hy).self hh (T.sub hy) he]
    exact dvd_mul_right _ _
  exact (sub_add_cancel _ _ : (T.W z hz).read y - (T.W y hy).read y +
    (T.W y hy).read y = _ ) ▸ dvd_add hl ha
end Descent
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
variable {w y : K}
structure Conductor (T : Descent u f s t P Q R w) where
  H : Polynomial K
  L : Polynomial K
  U : Polynomial K
  nr : value w P = H * L
  dr : T.S = H * U
  rel : IsCoprime L U
theorem conductor (T : Descent u f s t P Q R w) : Nonempty (Conductor T) := by
  let H := EuclideanDomain.gcd (value w P) T.S
  obtain ⟨L,hL⟩ := EuclideanDomain.gcd_dvd_left (value w P) T.S
  obtain ⟨U,hU⟩ := EuclideanDomain.gcd_dvd_right (value w P) T.S
  change value w P = H * L at hL
  change T.S = H * U at hU
  have hn : H ≠ 0 := left_ne_zero_of_mul (hU ▸ T.initial.nonzero : H * U ≠ 0)
  refine ⟨H,L,U,hL,hU,?_⟩
  let A := EuclideanDomain.gcdA (value w P) T.S
  let B := EuclideanDomain.gcdB (value w P) T.S
  have he : H = value w P * A + T.S * B := EuclideanDomain.gcd_eq_gcd_ab _ _
  refine ⟨A,B,mul_left_cancel₀ hn ?_⟩
  rw [mul_one, mul_add, mul_comm A, mul_comm B, ←mul_assoc, ←mul_assoc H U,
    ←hL,←hU,←he]
namespace Conductor
variable {T : Descent u f s t P Q R w} (C : Conductor T)
theorem h_ne : C.H ≠ 0 := left_ne_zero_of_mul (C.dr ▸ T.initial.nonzero : C.H*C.U ≠ 0)
theorem u_ne : C.U ≠ 0 := right_ne_zero_of_mul (C.dr ▸ T.initial.nonzero : C.H*C.U ≠ 0)
theorem l_ne : C.L ≠ 0 := right_ne_zero_of_mul
  (C.nr ▸ (T.good w T.center).left.1 : C.H*C.L ≠ 0)
theorem eqn : turn C.L * (C.H * C.U) = -value w Q * turn C.U := by
  have he := T.initial.acts
  rw [C.nr,C.dr,map_mul,map_mul,mul_assoc,mul_left_comm (-value w Q)] at he
  exact mul_left_cancel₀ (show turn C.H ≠ 0 from Polynomial.map_ne_zero C.h_ne) he
theorem adj_dvd : turn C.L ∣ value w Q := by
  have hd : turn C.L ∣ -value w Q * turn C.U :=
    C.eqn ▸ dvd_mul_right (turn C.L) (C.H * C.U)
  exact dvd_neg.mp ((C.rel.map turn).dvd_of_dvd_mul_right hd)
theorem adj : IsCoprime C.L (turn C.L) :=
  ((T.good w T.center).rel.of_isCoprime_of_dvd_left (show C.L ∣ value w P from
    ⟨C.H,C.nr.trans (mul_comm ..)⟩)).of_isCoprime_of_dvd_right C.adj_dvd
theorem h_dvd : C.H ∣ turn C.U := by
  have hd : C.H ∣ value w Q * turn C.U := by
    rw [←dvd_neg,←neg_mul,←C.eqn]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  exact ((T.good w T.center).rel.of_isCoprime_of_dvd_left
    (show C.H ∣ value w P from ⟨C.L,C.nr⟩)).dvd_of_dvd_mul_left hd
end Conductor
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
namespace Conductor
variable {w y : K} {T : Descent u f s t P Q R w} (C : Conductor T)
theorem div_gap (hz : z ∈ t) (hy : y ∈ t) (c : K) :
    turn C.L ∣ value c Q * (T.g z - T.g y) := by
  have he := congrArg (fun x => x * turn C.U) (T.gap hz hy c)
  rw [mul_right_comm (value w Q), ←neg_neg (value w Q * _), ←neg_mul, ←C.eqn,
      C.dr] at he
  apply (C.rel.map turn).dvd_of_dvd_mul_right
  refine ⟨-((T.W z hz).read c - (T.W y hy).read c),?_⟩
  apply mul_left_cancel₀ (mul_ne_zero C.h_ne C.u_ne)
  linear_combination -he
theorem gap_unique (hz : z ∈ t) (hy : y ∈ t)
    (hd : C.L ∣ T.g z - T.g y) : z = y := by
  apply T.pole hz hy
  rw [C.nr,C.dr]
  obtain ⟨G,hG⟩ := hd
  rw [hG]
  exact ⟨value y Q * C.U * G,by ring⟩
theorem heightH : C.H.natDegree ≤ C.U.natDegree :=
  (Polynomial.natDegree_le_of_dvd C.h_dvd (Polynomial.map_ne_zero C.u_ne)).trans
    (turn_degree C.U).le
theorem size :
    degreeOf 0 P = C.H.natDegree + C.L.natDegree ∧
    T.S.natDegree = C.H.natDegree + C.U.natDegree := by
  constructor
  · rw [←(T.good w T.center).left.2,C.nr,Polynomial.natDegree_mul C.h_ne C.l_ne]
  rw [C.dr,Polynomial.natDegree_mul C.h_ne C.u_ne]
end Conductor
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
variable {w y : K} {T : Descent u f s t P Q R w}
structure Kernel (C : Conductor T) where
  M : Polynomial K
  B : Polynomial K
  prod : C.L = M * B
  gap : ∀ z ∈ t, M ∣ T.g z - T.g w
  fixed : ∀ c : K, turn B ∣ value c Q
namespace Kernel
variable {C : Conductor T} (G : Kernel C)
theorem m_ne : G.M ≠ 0 :=
  left_ne_zero_of_mul (G.prod ▸ C.l_ne : G.M * G.B ≠ 0)
theorem b_ne : G.B ≠ 0 :=
  right_ne_zero_of_mul (G.prod ▸ C.l_ne : G.M * G.B ≠ 0)
theorem degreeB : 1 ≤ G.B.natDegree := by
  by_contra! hn
  have hh : IsUnit G.B := by
    rw [Polynomial.isUnit_iff_degree_eq_zero,Polynomial.degree_eq_natDegree G.b_ne,
      show G.B.natDegree = 0 by omega]
    rfl
  have hx : t.card ≤ 1 := by
    apply card_le_one.mpr
    intro z hz y hy
    apply C.gap_unique hz hy
    rw [G.prod,←sub_sub_sub_cancel_right (T.g z) (T.g y) (T.g w)]
    have hd := mul_dvd_mul (dvd_refl G.M) (hh.dvd : G.B ∣ 1)
    rw [mul_one] at hd
    exact hd.trans (dvd_sub (G.gap z hz) (G.gap y hy))
  have he := T.mass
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
variable {w y : K} {T : Descent u f s t P Q R w}
namespace Kernel
variable {C : Conductor T} (G : Kernel C)
theorem splitL : C.L.natDegree = G.M.natDegree + G.B.natDegree := by
  rw [G.prod,Polynomial.natDegree_mul G.m_ne G.b_ne]
theorem sites : NoSites G.M := by
  intro i
  have hh := ((T.good w T.center).nonvanishing i).1
  rw [C.nr,G.prod,Polynomial.eval_mul,Polynomial.eval_mul] at hh
  exact left_ne_zero_of_mul (right_ne_zero_of_mul hh)
theorem sep : IsCoprime G.M (turn G.M) := by
  have hd : G.M ∣ C.L := ⟨G.B,G.prod⟩
  exact (C.adj.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right (map_dvd turn hd)
def loss := G.M * turn G.M
theorem loss_ne : G.loss ≠ 0 := mul_ne_zero G.m_ne (Polynomial.map_ne_zero G.m_ne)
theorem loss_sites : NoSites G.loss := by
  intro i
  rw [loss,Polynomial.eval_mul,eval_turn]
  exact mul_ne_zero (G.sites i) ((map_ne_zero σ).mpr (G.sites i))
theorem loss_degree : G.loss.natDegree = 2 * G.M.natDegree := by
  rw [loss,Polynomial.natDegree_mul G.m_ne (show turn G.M ≠ 0 from Polynomial.map_ne_zero G.m_ne),
    turn_degree,two_mul]
theorem loss_gap (hz : z ∈ t) : G.loss ∣ T.g z - T.g w := by
  have hh := map_dvd turn (G.gap z hz)
  rw [map_sub,T.fixed z hz,T.fixed w T.center] at hh
  exact G.sep.mul_dvd (G.gap z hz) hh
def fee := C.U.natDegree + G.M.natDegree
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
variable {w y : K} {T : Descent u f s t P Q R w}
theorem Tower.uniform (T₀ : Tower u f s t P Q R w) (hz : z ∈ t) (c d : K) :
    value w P ∣ value c P * (T₀.W z hz).read d := by
  obtain ⟨L⟩ := common_denom T₀.h (T₀.sub hz) (T₀.good z hz)
    (fun a => divide T₀.h (T₀.sub hz) (T₀.good z hz) a c)
  have hd (a b : K) (V : Lift u f z (value b P)) :
      (value a P * V.read d).natDegree ≤ 176546 :=
    Polynomial.natDegree_mul_le.trans
      ((Nat.add_le_add (smallP T₀.h a)
        ((V.cap d).trans (Nat.add_le_add_left (smallP T₀.h b) 131071))).trans (by decide))
  refine ⟨L.read d,hit_ident T₀.h.family (T₀.sub hz) (hd c w _) (hd w c _) ?_⟩
  intro i hi
  rw [Polynomial.eval_mul,Polynomial.eval_mul,Lift.at_hit _ hi,L.at_hit hi,mul_left_comm]
namespace Conductor
variable (C : Conductor T)
theorem div_left (hz : z ∈ t) (c : K) :
    C.L ∣ value c P * (T.g z - T.g w) := by
  have hv : value w P ∣ value c P * (T.S * (T.g z - T.g w)) := by
    rw [mul_sub,←T.split z hz,←T.split w T.center,Tower.step,Tower.step,
      sub_sub_sub_cancel_right,mul_sub]
    exact dvd_sub (T.toTower.uniform hz c w) (T.toTower.uniform T.center c w)
  rw [C.nr,C.dr,mul_assoc C.H,mul_left_comm (value c P),mul_left_comm (value c P) C.U] at hv
  exact C.rel.dvd_of_dvd_mul_left ((mul_dvd_mul_iff_left C.h_ne).mp hv)
theorem both : ∃ G : Kernel C, ∀ c : K, G.B ∣ value c P := by
  let U : Set (Polynomial K) := insert C.L {F | ∃ z ∈ t, F = T.g z - T.g w}
  let J := Ideal.span U
  let M := Submodule.IsPrincipal.generator J
  have hx (V : Polynomial K) (hV : V ∈ U) : M ∣ V :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd J).mp (Ideal.subset_span hV)
  obtain ⟨B,hB⟩ := hx C.L (Set.mem_insert ..)
  have hm : M ≠ 0 := left_ne_zero_of_mul (hB ▸ C.l_ne : M * B ≠ 0)
  have hdiv (psi : Polynomial K →+* Polynomial K) (N : Polynomial K)
      (hn : psi M ≠ 0) (hs : ∀ z ∈ t, psi C.L ∣ N * psi (T.g z - T.g w)) :
      psi B ∣ N := by
    have hstep (F : Polynomial K) (hF : F ∈ J) : psi C.L ∣ N * psi F := by
      induction hF using Submodule.span_induction with
      | mem V hv =>
        rcases Set.mem_insert_iff.mp hv with rfl | ⟨z,hz,rfl⟩
        · exact dvd_mul_left _ _
        exact hs z hz
      | zero => rw [map_zero,mul_zero];exact dvd_zero _
      | add x y _ _ hx hy => rw [map_add,mul_add];exact dvd_add hx hy
      | smul a x _ ih =>
        rw [smul_eq_mul,map_mul,mul_left_comm]
        exact dvd_mul_of_dvd_right ih _
    have hh := hstep M ((Submodule.IsPrincipal.mem_iff_generator_dvd J).mpr dvd_rfl)
    rw [hB,map_mul,mul_comm N] at hh
    exact (mul_dvd_mul_iff_left hn).mp hh
  have hr (c : K) : turn B ∣ value c Q := by
    refine hdiv turn (value c Q) (Polynomial.map_ne_zero hm) (fun z hz => ?_)
    rw [map_sub,T.fixed z hz,T.fixed w T.center]
    exact C.div_gap hz T.center c
  refine ⟨⟨M,B,hB,fun z hz => hx _ (Set.mem_insert_of_mem _ ⟨z,hz,rfl⟩),hr⟩,fun c => ?_⟩
  exact hdiv (RingHom.id _) _ hm (fun z hz => C.div_left hz c)
end Conductor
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
variable {w : K} {T : Descent u f s t P Q R w} {C : Conductor T}
namespace Kernel
variable (G : Kernel C)
theorem bdegree : G.B.natDegree ≤ 22737 := by
  have he := G.splitL
  have hs := C.size.1
  have hh := (le_max_left ..).trans (Cut.small_width T.h)
  omega
theorem b_sites : NoSites G.B := by
  intro i
  have hh := ((T.good w T.center).nonvanishing i).1
  rw [C.nr,G.prod,Polynomial.eval_mul,Polynomial.eval_mul] at hh
  exact right_ne_zero_of_mul (right_ne_zero_of_mul hh)
theorem b_sep : IsCoprime G.B (turn G.B) := by
  have hd : G.B ∣ C.L := ⟨G.M,G.prod.trans (mul_comm ..)⟩
  exact (C.adj.of_isCoprime_of_dvd_left hd).of_isCoprime_of_dvd_right (map_dvd turn hd)
end Kernel
end Koala73.Slices.Orbit
end
end
