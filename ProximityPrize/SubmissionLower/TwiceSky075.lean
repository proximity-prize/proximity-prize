-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.TwiceSky074
set_option linter.all false
set_option Elab.async false

namespace Twice
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- QuartzSharedFixed -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
structure Fixed (h : Input r g t B V F a w) (E : ℕ) where
  f : Decoders
  Γ : Finset K
  P : Panel
  q : I → ℕ
  out : Output B V F g f w t
  sub : Γ ⊆ t
  grid : GridData (frame r B V F w) (raw f) Γ
  solves : Solves (raw f) Γ P
  irr : Irreducible P
  jet : jdeg P = 4
  slope_deg : degreeOf 1 P = 1
  cubic : degreeOf 0 (slope P) = 3
  seed : degreeOf 3 P + 4 ≤ E
  max : ∀ i, q i ≤ 5
  exact_order : Exact (frame r B V F w) P q
  ordered : d₀+3*(ht P-4*d₀) < cnt q 3+cnt q 5+cnt q 4+cnt q 4
  high : 5902 < cnt q 4
  height_lower : cnt q 4 + B.natDegree ≤ ht P-4*d₀
  range : 205367*1476+2052*min (ht P-4*d₀) 270125 <
    cnt q 3*1476+cnt q 4*1452+cnt q 5*1428
  moment : 2*cnt q 3+cnt q 4+3*cnt q 5 ≤ 3*d₀+3*(ht P-4*d₀)
  flow : 3*cnt q 3+cnt q 4+4*cnt q 5 ≤ 4*d₀+5*(ht P-4*d₀)
  height : 32000 < ht P-4*d₀
  cost : 3*d₀+2*(ht P-4*d₀)+3*a+B.natDegree < 2*cnt q 3+cnt q 4+2*cnt q 5
  joint : 8*d₀+5*(ht P-4*d₀)+6*a+2*B.natDegree <
    2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5
  match_all : ∀ z ∈ t, ∀ y ∈ t, wedge B V F w P z y = 0
  moments : EqualMoments h P
  frequent : Forced.Frequent (frame r B V F w) (raw f) Γ q E
  D : Standard P
  z : K
  chosen : z ∈ Γ
  U : Root P (label z)
  sameQ : U.Q = D.Q
  sameN : U.N = D.N (label z)
  nonzero : U.I₀ ≠ 0
  force : U.flow ≠ 0
  tip_ne : sample (raw f z) (label z) (tip P) ≠ 0
  denominator : Sheet.lift B ∣ D.Q
  Δ : Finset K
  subset : Δ ⊆ Γ
  reduction : Γ.card ≤ Δ.card + 501*E
  pairs : ∀ y ∈ Δ, Paired h D U y
  lower : 2130706434 ≤ E
  size : 342472*E < Γ.card
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzFixedCubic -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
namespace Four
variable {d : Poly} {f g : K → Poly} {S : Finset K} {A B C D : Poly}
def L₂ (A B f g : Poly) := A*f+B*g
def L₃ (A B C f g : Poly) := A*f^2+B*f*g+C*g^2
def L₄ (A B C D f g : Poly) := A*f^3+B*f^2*g+C*f*g^2+D*g^3
structure Spread (d : Poly) (f g : K → Poly) (S : Finset K) : Prop where
  unit : ∀ i ∈ S, IsCoprime d (f i)
  prime : ∀ i ∈ S, ∀ j ∈ S, j ≠ i → IsCoprime d (f i*g j-f j*g i)
theorem Spread.mono (hs : Spread d f g S) (i : K) : Spread d f g (S.erase i) :=
  ⟨fun j h => hs.unit j (mem_of_mem_erase h),fun j h k e =>
    hs.prime j (mem_of_mem_erase h) k (mem_of_mem_erase e)⟩
theorem two (hs : Spread d f g S) (hl : 2 ≤ S.card)
    (hh : ∀ i ∈ S, d ∣ L₂ A B (f i) (g i)) : d ∣ A ∧ d ∣ B := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (S.erase i).card by rw [card_erase_of_mem hi]; omega)
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  constructor
  · apply (hs.prime i hi j hj hne).dvd_of_dvd_mul_left
    convert dvd_sub (dvd_mul_of_dvd_left (hh i hi) (g j))
      (dvd_mul_of_dvd_left (hh j hj) (g i)) using 1
    unfold L₂; ring
  · apply (hs.prime i hi j hj hne).dvd_of_dvd_mul_left
    convert dvd_sub (dvd_mul_of_dvd_left (hh j hj) (f i))
      (dvd_mul_of_dvd_left (hh i hi) (f j)) using 1
    unfold L₂; ring
theorem three (hs : Spread d f g S) (hl : 3 ≤ S.card)
    (hh : ∀ i ∈ S, d ∣ L₃ A B C (f i) (g i)) : d ∣ B ∧ d ∣ C := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have h (j) (hj : j ∈ S.erase i) :
      d ∣ L₂ (B*f i+C*g i) (C*f i) (f j) (g j) := by
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    apply (hs.prime i hi j hj hne).dvd_of_dvd_mul_left
    convert dvd_sub (dvd_mul_of_dvd_left (hh j hj) (f i^2))
      (dvd_mul_of_dvd_left (hh i hi) (f j^2)) using 1
    unfold L₂ L₃; ring
  obtain ⟨h₁,h₂⟩ := two (hs.mono i) (by rw [card_erase_of_mem hi]; omega) h
  have hc := (hs.unit i hi).dvd_of_dvd_mul_right h₂
  exact ⟨(hs.unit i hi).dvd_of_dvd_mul_right ((dvd_add_left (dvd_mul_of_dvd_left hc _)).mp h₁),hc⟩
theorem four (hs : Spread d f g S) (hl : 4 ≤ S.card)
    (hh : ∀ i ∈ S, d ∣ L₄ A B C D (f i) (g i)) : d ∣ C := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have h (j) (hj : j ∈ S.erase i) :
      d ∣ L₃ (B*f i^2+C*f i*g i+D*g i^2) (C*f i^2+D*f i*g i) (D*f i^2)
        (f j) (g j) := by
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    apply (hs.prime i hi j hj hne).dvd_of_dvd_mul_left
    convert dvd_sub (dvd_mul_of_dvd_left (hh j hj) (f i^3))
      (dvd_mul_of_dvd_left (hh i hi) (f j^3)) using 1
    unfold L₃ L₄; ring
  obtain ⟨h₁,h₂⟩ := three (hs.mono i) (by rw [card_erase_of_mem hi]; omega) h
  have hd := (hs.unit i hi).pow_right.dvd_of_dvd_mul_right h₂
  apply (hs.unit i hi).pow_right.dvd_of_dvd_mul_right
  exact (dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)).mp h₁
end Four
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzFixedIdentity -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
namespace Link
variable {P : Panel} {z y : K} (J : Link P z y) {a b : ℕ}
def control (b k : Poly) (U : Root P (label z)) (f d : Poly) :=
  Four.L₄ (6*b^2*sample 0 (label z) (slope P)) (-6*b*sample 0 (label z) (mixed P))
    (3*U.R*U.N) (-U.R*k) f d
theorem cubic {k : Poly} (hk : J.W.Q = J.b*k) (hf : J.form 0 0 = 0)
    (ht : J.tangent 0 0 = 0) :
    J.Y₀.R*control J.b k J.W J.f J.d =
      J.b^2*J.W.R*(6*J.g^3*sample 0 (label y) (slope P)) := by
  have he := J.expanded 0 0
  rw [hf,ht,mul_zero,add_zero,mul_zero,eq_comm,mul_eq_zero] at he
  replace he := he.resolve_left J.W.q_ne
  have ha : J.up 0-J.down 0 = k*J.d := by
    apply mul_left_cancel₀ J.bn
    rw [J.agree,hk,J.drift_zero,mul_assoc]
  unfold tangent at ht
  unfold initial at he
  have hd : J.down 0 = J.up 0-k*J.d := by linear_combination -ha
  rw [hd,J.up_zero,J.drift_zero] at ht he
  unfold control Four.L₄
  linear_combination he - 3*J.d*ht
end Link
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzFixedSpread -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
def drift (y : K) : Poly :=
  Sheet.lift (F C₀.z)*datum B V w y - Sheet.lift (F y)*datum B V w C₀.z
def factor (y : K) : Poly := sample 0 (label y) (crown C₀.P) / C₀.D.Q
theorem factor_eq (T : Root C₀.P (label y)) (ht : T.Q = C₀.U.Q) : C₀.factor y = T.R := by
  rw [factor,← T.lead,ht,C₀.sameQ]
  exact mul_div_cancel_right₀ _ C₀.D.nonzero
theorem factor_ne (hy : y ∈ C₀.Δ) : C₀.factor y ≠ 0 := by
  obtain ⟨_,_,T,_,ht,_⟩ := C₀.pairs y hy
  rw [C₀.factor_eq T ht]
  exact T.r_ne
theorem spread {d : Poly} (hd : d ∣ Sheet.lift B) {S : Finset K} (hs : S ⊆ C₀.Δ) (n : ℕ) :
    Four.Spread (d^n) (fun y => Sheet.lift (F y)) C₀.drift S := by
  have hc (y : K) (hy : y ∈ t) : IsCoprime d (Sheet.lift (F y)) :=
    ((h.clean y hy).map Sheet.lift).of_isCoprime_of_dvd_left hd
  refine ⟨fun y hy => (hc y (C₀.pairs y (hs hy)).1).pow_left,?_⟩
  intro i hi j hj hne
  have ha := (datum_pair h hne).of_isCoprime_of_dvd_left hd
  have hh := ((hc C₀.z (C₀.sub C₀.chosen)).mul_right ha).pow_left (m := n)
  convert hh using 1
  unfold drift
  ring
theorem cubic_at {k : Poly} (hk : C₀.U.Q = Sheet.lift B*k) (hy : y ∈ C₀.Δ) :
    Sheet.lift B^2*C₀.U.R ∣
      C₀.factor y*Link.control (Sheet.lift B) k C₀.U (Sheet.lift (F y)) (C₀.drift y) := by
  obtain ⟨_,_,T,_,hs,hw,hf,ht⟩ := C₀.pairs y hy
  rw [C₀.factor_eq T hs]
  exact ⟨_,(Link.join h hs hw).cubic hk hf ht⟩
end Fixed
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzFixedOrder -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
theorem forced_power {b r f l : Poly} {x : L}
    (he : f ≠ 0) (hf : f.rootMultiplicity x < b.rootMultiplicity x) (hd : b*r ∣ f*l) :
    (Polynomial.X-Polynomial.C x)^(r.rootMultiplicity x+1) ∣ l := by
  by_cases hn : l = 0
  · rw [hn]; exact dvd_zero _
  have hh := Polynomial.rootMultiplicity_le_rootMultiplicity_of_dvd (mul_ne_zero he hn) hd x
  rw [Polynomial.rootMultiplicity_mul (ne_zero_of_dvd_ne_zero (mul_ne_zero he hn) hd),
      Polynomial.rootMultiplicity_mul (mul_ne_zero he hn)] at hh
  rw [← Polynomial.le_rootMultiplicity_iff hn]
  omega
theorem control_prime {d : Poly} (hd : d ∣ Sheet.lift B) :
    IsCoprime d (3*C₀.U.N) := by
  have hc : d ∣ C₀.U.Q := hd.trans (C₀.sameQ.symm ▸ C₀.denominator)
  have hn := C₀.U.primitive.isCoprime.of_isCoprime_of_dvd_left hc
  have h₃ : IsUnit (3 : Poly) := by
    have hs : (3 : L) ≠ 0 := by
      change ((3 : ℕ) : L) ≠ 0
      rw [Ne,CharP.cast_eq_zero_iff L K1.p]; decide
    rw [← show Polynomial.C (3 : L) = 3 from map_ofNat _ _]
    exact (isUnit_iff_ne_zero.mpr hs).map Polynomial.C
  exact ((isCoprime_zero_left.mpr h₃).of_isCoprime_of_dvd_left (dvd_zero _)).mul_right hn
theorem limit_at {x : L} (hx : x ∈ (Sheet.lift B).roots.toFinset) :
    (C₀.Δ.filter fun y => (C₀.factor y).rootMultiplicity x <
      (Sheet.lift B^2).rootMultiplicity x).card ≤ 3 := by
  let d := Polynomial.X-Polynomial.C x
  have hb : Sheet.lift B ≠ 0 := (map_ne_zero_iff _ lift_inj).mpr h.nonzero
  have hd : d ∣ Sheet.lift B :=
    Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hb).mp (Multiset.mem_toFinset.mp hx))
  let S := C₀.Δ.filter fun y => (C₀.factor y).rootMultiplicity x <
      (Sheet.lift B^2).rootMultiplicity x
  obtain ⟨k,hk⟩ : Sheet.lift B ∣ C₀.U.Q := by rw [C₀.sameQ]; exact C₀.denominator
  have hl (y : K) (hy : y ∈ S) :
      d^(C₀.U.R.rootMultiplicity x+1) ∣ Link.control (Sheet.lift B) k C₀.U
        (Sheet.lift (F y)) (C₀.drift y) := by
    obtain ⟨hy,hf⟩ := mem_filter.mp hy
    exact forced_power (C₀.factor_ne hy) hf (C₀.cubic_at hk hy)
  by_contra hm
  have he : 4 ≤ S.card := Nat.succ_le_of_lt (lt_of_not_ge hm)
  have hc := Four.four (C₀.spread hd (S := S) (filter_subset ..) _) he hl
  apply Polynomial.pow_rootMultiplicity_not_dvd C₀.U.r_ne x
  apply (C₀.control_prime hd).pow_left.dvd_of_dvd_mul_right
  convert hc using 1
  ring
end Fixed
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzFixedSquare -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
def Ω := C₀.Δ.filter fun y => Sheet.lift B^2 ∣ C₀.factor y
theorem many_squares : C₀.Δ.card ≤ C₀.Ω.card + 3*B.natDegree := by
  let S := (Sheet.lift B).roots.toFinset
  let T (x : L) := C₀.Δ.filter fun y => (C₀.factor y).rootMultiplicity x <
      (Sheet.lift B^2).rootMultiplicity x
  have hb : Sheet.lift B ≠ 0 := (map_ne_zero_iff _ lift_inj).mpr h.nonzero
  have he : C₀.Δ ⊆ C₀.Ω ∪ S.biUnion T := by
    intro y hy
    rw [mem_union]
    by_cases hs : y ∈ S.biUnion T
    · exact Or.inr hs
    refine Or.inl (mem_filter.mpr ⟨hy,?_⟩)
    rw [IsAlgClosed.dvd_iff_roots_le_roots (pow_ne_zero _ hb) (C₀.factor_ne hy),
      Multiset.le_iff_count]
    intro x
    rw [Polynomial.count_roots,Polynomial.count_roots]
    by_cases hx : x ∈ S
    · exact le_of_not_gt (fun hh => hs
        (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hy,hh⟩⟩))
    · have hh : ¬ (Sheet.lift B^2).IsRoot x := by
        intro he
        apply hx
        refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hb).mpr ?_)
        rw [Polynomial.IsRoot.def,Polynomial.eval_pow] at he
        exact sq_eq_zero_iff.mp he
      rw [Polynomial.rootMultiplicity_eq_zero hh]
      exact Nat.zero_le _
  have hS : S.card ≤ B.natDegree :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (lift_degree B).le)
  refine (card_le_card he).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
  exact card_biUnion_le.trans ((sum_le_sum (fun x hx => C₀.limit_at hx)).trans
    (by rw [sum_const,smul_eq_mul,mul_comm]; exact Nat.mul_le_mul_left _ hS))
theorem paid (hy : y ∈ C₀.Ω) :
    ∃ (T : Root C₀.P (label y)), T.Q = C₀.U.Q ∧ T.N = C₀.D.N (label y) ∧ Sheet.lift B^2 ∣ T.R := by
  obtain ⟨hy,hb⟩ := mem_filter.mp hy
  obtain ⟨_,_,T,hN,hQ,_⟩ := C₀.pairs y hy
  rw [C₀.factor_eq T hQ] at hb
  exact ⟨T,hQ,hN,hb⟩
theorem square_cost : C₀.Γ.card ≤ C₀.Ω.card + 502*E := by
  have h₁ := C₀.many_squares
  have h₂ := C₀.reduction
  have h₃ := C₀.lower
  have h₄ := h.cap
  omega
end Fixed
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzFixedAll -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
namespace Four
variable {d : Poly} {f g : K → Poly} {S : Finset K} {A B C D : Poly}
theorem all_three (hs : Spread d f g S) (hl : 3 ≤ S.card)
    (hh : ∀ i ∈ S, d ∣ L₃ A B C (f i) (g i)) : d ∣ A ∧ d ∣ B ∧ d ∣ C := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have h (j) (hj : j ∈ S.erase i) :
      d ∣ L₂ (B*f i+C*g i) (C*f i) (f j) (g j) := by
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    apply (hs.prime i hi j hj hne).dvd_of_dvd_mul_left
    convert dvd_sub (dvd_mul_of_dvd_left (hh j hj) (f i^2))
      (dvd_mul_of_dvd_left (hh i hi) (f j^2)) using 1
    unfold L₂ L₃; ring
  obtain ⟨h₁,h₂⟩ := two (hs.mono i) (by rw [card_erase_of_mem hi]; omega) h
  have hc := (hs.unit i hi).dvd_of_dvd_mul_right h₂
  have hb := (hs.unit i hi).dvd_of_dvd_mul_right ((dvd_add_left (dvd_mul_of_dvd_left hc _)).mp h₁)
  refine ⟨?_,hb,hc⟩
  exact (hs.unit i hi).pow_right.dvd_of_dvd_mul_right ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb _) _)).mp
    ((dvd_add_left (dvd_mul_of_dvd_left hc _)).mp (hh i hi)))
theorem complete (hs : Spread d f g S) (hl : 4 ≤ S.card)
    (hh : ∀ i ∈ S, d ∣ L₄ A B C D (f i) (g i)) : d ∣ A ∧ d ∣ B ∧ d ∣ C ∧ d ∣ D := by
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < S.card by omega)
  have h (j) (hj : j ∈ S.erase i) :
      d ∣ L₃ (B*f i^2+C*f i*g i+D*g i^2) (C*f i^2+D*f i*g i) (D*f i^2)
        (f j) (g j) := by
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    apply (hs.prime i hi j hj hne).dvd_of_dvd_mul_left
    convert dvd_sub (dvd_mul_of_dvd_left (hh j hj) (f i^3))
      (dvd_mul_of_dvd_left (hh i hi) (f j^3)) using 1
    unfold L₃ L₄; ring
  obtain ⟨h₀,h₁,h₂⟩ := all_three (hs.mono i) (by rw [card_erase_of_mem hi]; omega) h
  have hd := (hs.unit i hi).pow_right.dvd_of_dvd_mul_right h₂
  have hc := (hs.unit i hi).pow_right.dvd_of_dvd_mul_right
    ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)).mp h₁)
  have hb := (hs.unit i hi).pow_right.dvd_of_dvd_mul_right
    ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hc _) _)).mp
      ((dvd_add_left (dvd_mul_of_dvd_left hd _)).mp h₀))
  refine ⟨?_,hb,hc,hd⟩
  exact (hs.unit i hi).pow_right.dvd_of_dvd_mul_right
    ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hb _) _)).mp
      ((dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hc _) _)).mp
        ((dvd_add_left (dvd_mul_of_dvd_left hd _)).mp (hh i hi))))
end Four
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzFixedPhase -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
def phase (y : K) : Poly :=
  6*C₀.D.Q^2*sample 0 (label y) (slope C₀.P) - 6*C₀.D.Q*C₀.D.N (label y) *
    sample 0 (label y) (mixed C₀.P) + 2*C₀.factor y*C₀.D.N (label y)^3
theorem phase_eq (T : Root C₀.P (label y)) (ht : T.Q = C₀.U.Q)
    (hn : T.N = C₀.D.N (label y)) : C₀.phase y = T.I₀ := by
  rw [phase,Root.I₀,C₀.factor_eq T ht,hn,ht,C₀.sameQ]
theorem scale (hy : y ∈ C₀.Δ) :
    Sheet.lift (F y)^3*C₀.factor y*C₀.U.I₀ =
      Sheet.lift (F C₀.z)^3*C₀.U.R*C₀.phase y := by
  obtain ⟨_,_,T,hN,hs,hw,hf,_⟩ := C₀.pairs y hy
  rw [C₀.factor_eq T hs,C₀.phase_eq T hs hN]
  exact (Link.join h hs hw).phase_of_form C₀.jet.le C₀.slope_deg.le hf
theorem phase_ne (hy : y ∈ C₀.Δ) : C₀.phase y ≠ 0 := by
  have he : Sheet.lift (F y) ≠ 0 := by
    intro he
    have hh := lift_clean (h.safe y (C₀.pairs y hy).1) 0
    rw [he,Polynomial.eval_zero] at hh
    exact hh rfl
  have hs := mul_ne_zero (mul_ne_zero (pow_ne_zero 3 he) (C₀.factor_ne hy)) C₀.nonzero
  rw [C₀.scale hy] at hs
  exact right_ne_zero_of_mul hs
theorem phase_cubic {k : Poly} (hk : C₀.U.Q = Sheet.lift B*k) (hy : y ∈ C₀.Δ) :
    Sheet.lift B^2*C₀.U.I₀ ∣
      C₀.phase y*Link.control (Sheet.lift B) k C₀.U (Sheet.lift (F y)) (C₀.drift y) := by
  refine ⟨6*Sheet.lift (F y)^3*sample 0 (label y) (slope C₀.P),?_⟩
  apply mul_left_cancel₀ (C₀.factor_ne hy)
  have hs := C₀.scale hy
  obtain ⟨_,_,T,hN,ht,hw,hf,ht'⟩ := C₀.pairs y hy
  have he := (Link.join h ht hw).cubic (k := k) hk hf ht'
  change T.R*Link.control (Sheet.lift B) k C₀.U (Sheet.lift (F y)) (C₀.drift y) =
    Sheet.lift B^2*C₀.U.R*(6*Sheet.lift (F C₀.z)^3*sample 0 (label y) (slope C₀.P)) at he
  rw [← C₀.factor_eq T ht] at he
  linear_combination C₀.phase y * he - 6*Sheet.lift B^2*sample 0 (label y) (slope C₀.P)*hs
end Fixed
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzFixedPhases -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
theorem phase_limit {x : L} (hx : x ∈ (Sheet.lift B).roots.toFinset) :
    (C₀.Δ.filter fun y => (C₀.phase y).rootMultiplicity x <
      (Sheet.lift B^2).rootMultiplicity x).card ≤ 3 := by
  let d := Polynomial.X-Polynomial.C x
  have hb : Sheet.lift B ≠ 0 := (map_ne_zero_iff _ lift_inj).mpr h.nonzero
  have hd : d ∣ Sheet.lift B :=
    Polynomial.dvd_iff_isRoot.mpr ((Polynomial.mem_roots hb).mp (Multiset.mem_toFinset.mp hx))
  let S := C₀.Δ.filter fun y => (C₀.phase y).rootMultiplicity x <
      (Sheet.lift B^2).rootMultiplicity x
  obtain ⟨k,hk⟩ : Sheet.lift B ∣ C₀.U.Q := by rw [C₀.sameQ]; exact C₀.denominator
  have hl (y : K) (hy : y ∈ S) :
      d^(C₀.U.I₀.rootMultiplicity x+1) ∣ Link.control (Sheet.lift B) k C₀.U
        (Sheet.lift (F y)) (C₀.drift y) := by
    obtain ⟨hy,hf⟩ := mem_filter.mp hy
    exact forced_power (C₀.phase_ne hy) hf (C₀.phase_cubic hk hy)
  by_contra hm
  have he : 4 ≤ S.card := Nat.succ_le_of_lt (lt_of_not_ge hm)
  obtain ⟨h₀,h₁,h₂,_⟩ := Four.complete (C₀.spread hd (S := S) (filter_subset ..) _) he hl
  have hr : d^(C₀.U.I₀.rootMultiplicity x+1) ∣ C₀.U.R := by
    apply (C₀.control_prime hd).pow_left.dvd_of_dvd_mul_right
    convert h₂ using 1
    ring
  apply Polynomial.pow_rootMultiplicity_not_dvd C₀.nonzero x
  convert dvd_add (dvd_add (dvd_mul_of_dvd_left h₀ (k^2))
      (dvd_mul_of_dvd_left h₁ (k*C₀.U.N))) (dvd_mul_of_dvd_left hr (2*C₀.U.N^3)) using 1
  rw [Root.I₀,hk]
  ring
def Φ := C₀.Δ.filter fun y => Sheet.lift B^2 ∣ C₀.phase y
theorem many_phases : C₀.Δ.card ≤ C₀.Φ.card + 3*B.natDegree := by
  let S := (Sheet.lift B).roots.toFinset
  let T (x : L) := C₀.Δ.filter fun y => (C₀.phase y).rootMultiplicity x <
      (Sheet.lift B^2).rootMultiplicity x
  have hb : Sheet.lift B ≠ 0 := (map_ne_zero_iff _ lift_inj).mpr h.nonzero
  have he : C₀.Δ ⊆ C₀.Φ ∪ S.biUnion T := by
    intro y hy
    rw [mem_union]
    by_cases hs : y ∈ S.biUnion T
    · exact Or.inr hs
    refine Or.inl (mem_filter.mpr ⟨hy,?_⟩)
    rw [IsAlgClosed.dvd_iff_roots_le_roots (pow_ne_zero _ hb) (C₀.phase_ne hy),
      Multiset.le_iff_count]
    intro x
    rw [Polynomial.count_roots,Polynomial.count_roots]
    by_cases hx : x ∈ S
    · exact le_of_not_gt (fun hh => hs
        (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hy,hh⟩⟩))
    · have hh : ¬ (Sheet.lift B^2).IsRoot x := by
        intro he
        apply hx
        refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hb).mpr ?_)
        rw [Polynomial.IsRoot.def,Polynomial.eval_pow] at he
        exact sq_eq_zero_iff.mp he
      rw [Polynomial.rootMultiplicity_eq_zero hh]
      exact Nat.zero_le _
  have hS : S.card ≤ B.natDegree :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (lift_degree B).le)
  refine (card_le_card he).trans ((card_union_le ..).trans (Nat.add_le_add_left ?_ _))
  exact card_biUnion_le.trans ((sum_le_sum (fun x hx => C₀.phase_limit hx)).trans
    (by rw [sum_const,smul_eq_mul,mul_comm]; exact Nat.mul_le_mul_left _ hS))
end Fixed
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzFixedDebit -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
theorem debit {R : Poly} {n : ℕ} (hn : R ≠ 0) (hd : Sheet.lift B^n ∣ R)
    (m : I → ℕ) (hm : ∀ i, Link.knot (frame r B V F w i)^m i ∣ R)
    (hs : Function.Injective fun i => (frame r B V F w i).α)
    (hc : (i : I) → (Sheet.lift B).eval (frame r B V F w i).α ≠ 0) :
    (∑ i, m i) + n*B.natDegree ≤ R.natDegree := by
  obtain ⟨S,he⟩ := hd
  have hS := right_ne_zero_of_mul (he.symm.trans_ne hn)
  have ho := left_ne_zero_of_mul (he.symm.trans_ne hn)
  have hm' (i : I) : Link.knot (frame r B V F w i)^m i ∣ S := by
    have h₁ : IsCoprime (Link.knot (frame r B V F w i)) (Sheet.lift B) :=
      (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
        (fun hd => hc i (Polynomial.dvd_iff_isRoot.mp hd))
    exact h₁.pow.dvd_of_dvd_mul_left (he ▸ hm i)
  have ht := divisibility_bound hs hS m hm'
  rw [he,Polynomial.natDegree_mul ho hS,Polynomial.natDegree_pow,lift_degree]
  omega
theorem secure :
    ∃ y ∈ C₀.Δ, ∃ (T : Root C₀.P (label y)), T.Q = C₀.U.Q ∧ Sheet.lift B^2 ∣ T.R ∧
      Sheet.lift B^2 ∣ T.I₀ ∧ T.I₀ ≠ 0 := by
  have hu : C₀.Ω ∪ C₀.Φ ⊆ C₀.Δ := union_subset (filter_subset ..) (filter_subset ..)
  have hi : 0 < (C₀.Ω ∩ C₀.Φ).card := by
    have h₀ := card_le_card hu
    have h₁ := card_union_add_card_inter C₀.Ω C₀.Φ
    have h₂ := C₀.many_squares
    have h₃ := C₀.many_phases
    have h₄ := C₀.reduction
    have h₅ := C₀.lower
    have h₆ := C₀.size
    have h₇ := h.cap
    omega
  obtain ⟨y,hy⟩ := card_pos.mp hi
  obtain ⟨hy₁,hy₂⟩ := mem_inter.mp hy
  obtain ⟨T,hT,hN,hd⟩ := C₀.paid hy₁
  obtain ⟨hy,hp⟩ := mem_filter.mp hy₂
  have hn := C₀.phase_ne hy
  rw [C₀.phase_eq T hT hN] at hp hn
  exact ⟨y,hy,T,hT,hd,hp,hn⟩
theorem height_paid : cnt C₀.q 4 + 2*B.natDegree + Link.radius C₀.U ≤ ht C₀.P-4*d₀ := by
  obtain ⟨y,hy,T,hT,hd,_,_⟩ := C₀.secure
  have hs : ∑ i, (if 4 ≤ C₀.q i then 1 else 0) = cnt C₀.q 4 := by
    simp only [cnt,Finset.card_filter]
  have hc (i : I) : Link.knot (frame r B V F w i)^(if 4 ≤ C₀.q i then 1 else 0) ∣ T.R := by
    split
    · rename_i hi
      rw [pow_one]
      exact T.trace₄ _ C₀.jet.le C₀.slope_deg.le ((pow_dvd_pow _ hi).trans (C₀.exact_order.vanish i))
    · rw [pow_zero]
      exact one_dvd _
  have h₀ := debit T.r_ne hd _ hc C₀.grid.injective (lift_clean h.sites)
  rw [hs] at h₀
  have hz := C₀.sub C₀.chosen
  have hy' := (C₀.pairs y hy).1
  have h₁ := Link.join_size h hT (C₀.match_all C₀.z hz y hy') hz hy'
  have hf : Sheet.lift (F y) ≠ 0 := by
    intro he
    have hh := lift_clean (h.safe y hy') 0
    rw [he,Polynomial.eval_zero] at hh
    exact hh rfl
  have he : (Sheet.lift (F y)).natDegree = a := by rw [lift_degree,h.height _ hy']
  exact (Nat.add_le_add_right h₀ _).trans (Link.radius_right h₁ hf he)
theorem triple_height : cnt C₀.q 4 + 3*B.natDegree ≤ ht C₀.P-4*d₀ := by
  have h₀ := Polynomial.natDegree_le_of_dvd C₀.denominator C₀.D.nonzero
  rw [lift_degree,← C₀.sameQ] at h₀
  have h₁ := (Link.radius_eq C₀.U).2
  have h₂ := C₀.height_paid
  omega
end Fixed
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzFixedMoment -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
namespace Fixed
variable {h : Input r g t B V F a w} (C₀ : Fixed h E)
open Root
theorem local_test {A : I → Frame} {q : I → ℕ} (W : Root P (label z))
    (hh : Exact A P q) (hu : jdeg P = 4) (hv : degreeOf 1 P ≤ 1) :
    ∀ i, Link.knot (A i)^Root.stars (q i) ∣ W.test := by
  intro i
  by_cases h₅ : 5 ≤ q i
  · have he : stars (q i) = 6 := by unfold stars; split_ifs <;> omega
    rw [he]
    exact W.test_six (A i) hu.le hv ((pow_dvd_pow _ h₅).trans (hh.vanish i))
  by_cases h₄ : 4 ≤ q i
  · have he : stars (q i) = 3 := by unfold stars; split_ifs <;> omega
    rw [he]
    exact W.test₄ (A i) hu.le hv ((pow_dvd_pow _ h₄).trans (hh.vanish i))
  by_cases h₃ : 3 ≤ q i
  · have he : stars (q i) = 2 := by unfold stars; split_ifs; omega
    rw [he]
    exact W.test₃ (A i) hu.le hv ((pow_dvd_pow _ h₃).trans (hh.vanish i))
  · have he : stars (q i) = 0 := by unfold stars; split_ifs; omega
    rw [he,pow_zero]
    exact one_dvd _
theorem moment_paid :
    2*cnt C₀.q 3 + cnt C₀.q 4 + 3*cnt C₀.q 5 + 6*B.natDegree ≤
    3*d₀ + 3*(ht C₀.P-4*d₀) := by
  obtain ⟨y,hy,T,hT,hd,hp,hn⟩ := C₀.secure
  have hh : Sheet.lift B ^ 6 ∣ T.test := by
    rw [show 6=2*2+2 by decide,pow_add,pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd hd _) hp
  unfold cnt
  rw [← Root.star_sum]
  exact (debit (T.test_ne hn) hh _ (local_test T C₀.exact_order C₀.jet C₀.slope_deg.le)
    C₀.grid.injective (lift_clean h.sites)).trans (T.degree_test (quartic_ht C₀.jet))
theorem local_flow {A : Frame} {n : ℕ} (W : Root P (label z)) (T : Root P (label y))
    (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hh : xVar^n ∣ A.shift P) (hg : ¬ W.Good A → ¬ T.Good A) :
    Link.knot A ^ charge n ∣ T.R^4 * Link.force W := by
  have hd (h₀ : 4 ≤ n) := (pow_dvd_pow _ h₀).trans hh
  have hr (h₀ : 4 ≤ n) : Link.knot A ∣ T.R := T.trace₄ A hu hv (hd h₀)
  by_cases h₅ : 5 ≤ n
  · have he : charge n = 8 := by unfold charge; split_ifs <;> omega
    rw [he]
    by_cases h₀ : W.Good A
    · rw [show 8=4+4 by decide,pow_add]
      exact mul_dvd_mul (pow_dvd_pow_of_dvd (hr (by omega)) _)
        (Link.force_good W hu hv h₀ (hd (by omega)))
    have ht := T.irregular A hu hv (A.tip_dvd₅ hv ((pow_dvd_pow _ h₅).trans hh)) (hg h₀)
    rw [show 8=2*4 by decide,pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ht _) _
  by_cases h₄ : 4 ≤ n
  · have he : charge n = 4 := by unfold charge; split_ifs <;> omega
    rw [he]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hr h₄) _) _
  by_cases h₃ : 3 ≤ n
  · have he : charge n = 3 := by unfold charge; split_ifs; omega
    rw [he]
    have ht := (pow_dvd_pow _ h₃).trans hh
    by_cases h₀ : W.Good A
    · exact dvd_mul_of_dvd_right (Link.force_good W hu hv h₀ ht) _
    have hx := T.irregular A hu hv (A.tip_dvd₃ hv ht) (hg h₀)
    rw [pow_one] at hx
    exact (pow_dvd_pow _ (by decide : 3 ≤ 4)).trans
      (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hx _) _)
  · have he : charge n = 0 := by unfold charge; split_ifs; omega
    rw [he,pow_zero]
    exact one_dvd _
theorem flow_paid :
    3*cnt C₀.q 3 + cnt C₀.q 4 + 4*cnt C₀.q 5 + 8*B.natDegree ≤
    4*d₀ + 5*(ht C₀.P-4*d₀) := by
  obtain ⟨y,hy,T,hT,hd,_,_⟩ := C₀.secure
  have hz := C₀.sub C₀.chosen
  have hy' := (C₀.pairs y hy).1
  have hw := C₀.match_all C₀.z hz y hy'
  have h₁ := Link.join_size h hT hw hz hy'
  have hf : Sheet.lift (F y) ≠ 0 := by
    intro he
    have hh := lift_clean (h.safe y hy') 0
    rw [he,Polynomial.eval_zero] at hh
    exact hh rfl
  have he : (Sheet.lift (F y)).natDegree = a := by rw [lift_degree,h.height _ hy']
  have ht : T.R.natDegree + Link.radius C₀.U ≤ ht C₀.P-4*d₀ :=
    Link.radius_right h₁ hf he
  have hq := C₀.force
  rw [Link.force_eq C₀.U C₀.jet.le C₀.slope_deg.le] at hq
  have hn := mul_ne_zero (pow_ne_zero 4 T.r_ne) (right_ne_zero_of_mul hq)
  have hh : Sheet.lift B ^ 8 ∣ T.R^4 * Link.force C₀.U := by
    rw [show 8=2*4 by decide,pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd _) _
  unfold cnt
  rw [← Root.charge_sum]
  refine (debit hn hh _ ?_ C₀.grid.injective (lift_clean h.sites)).trans ?_
  · intro i
    refine local_flow C₀.U T C₀.jet.le C₀.slope_deg.le (C₀.exact_order.vanish i) ?_
    have hl : IsCoprime (Link.knot (frame r B V F w i)) (Sheet.lift (F y)) :=
      (Polynomial.irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
        (fun hd => lift_clean (h.safe y hy') i (Polynomial.dvd_iff_isRoot.mp hd))
    have hb := Link.back (Link.at_join h hT hw i) (Link.base_at h hT hw i) hl
    exact hb
  · exact (Link.deg_mul (Link.deg_pow (le_refl _) 4)
      (Link.force_degree C₀.U C₀.jet C₀.slope_deg.le)).trans (by omega)
end Fixed
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzProjectGap -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Projection
open Module Miss
variable {P Q R : Panel} {d : Exp} {m n l r k : ℕ}
abbrev Window (l r : ℕ) := Fin 5 × Fin 2 × Fin l × Fin r
def exp (k : ℕ) (i : Window l r) : Exp :=
  vector i.1.val i.2.1.val i.2.2.1.val (k+i.2.2.2.val)
def block (P : Panel) (l r k : ℕ) : Polynomial.degreeLT L k →ₗ[L] (Window l r → L) where
  toFun a i := (zp a.val * P).coeff (exp k i)
  map_add' a b := by
    funext i
    simp only [Submodule.coe_add,map_add,add_mul,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Pi.add_apply]
  map_smul' c a := by
    funext i
    simp only [Submodule.coe_smul_of_tower,RingHom.id_apply,Pi.smul_apply]
    rw [← Polynomial.C_mul',map_mul,zp_C,mul_assoc,C_mul',coeff_smul]
theorem gap (P : Panel) (hk : 5*(2*(l*r)) < k) :
    ∃ A : Polynomial L, A ≠ 0 ∧ A.natDegree < k ∧
      ∀ i : Window l r, (zp A * P).coeff (exp k i) = 0 := by
  have hd : finrank L (Window l r → L) < finrank L (Polynomial.degreeLT L k) := by
    rw [(Polynomial.degreeLTEquiv L k).finrank_eq,finrank_pi,finrank_pi]
    simpa only [Window,Fintype.card_prod,Fintype.card_fin] using hk
  obtain ⟨a,ha,hna⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := block P l r k) hd)
  have hn : a.val ≠ 0 := fun hh => hna (Subtype.ext hh)
  exact ⟨a.val,hn,(Polynomial.natDegree_lt_iff_degree_lt hn).mpr
    (Polynomial.mem_degreeLT.mp a.property),fun i => congrFun (LinearMap.mem_ker.mp ha) i⟩
theorem zp_ne {A : Polynomial L} (ha : A ≠ 0) : zp A ≠ 0 := by
  intro he
  apply ha
  apply Polynomial.funext
  intro z
  have hx := insert_zp 0 0 z A
  rw [he,map_zero] at hx
  rw [Polynomial.eval_zero]
  exact Polynomial.C_eq_zero.mp hx.symm
theorem zp_caps (A : Polynomial L) :
    jdeg (zp A) = 0 ∧ degreeOf 1 (zp A) = 0 ∧ ht (zp A) = 0 := by
  refine ⟨zp_jdeg _,Nat.eq_zero_of_le_zero ((degree1 _).trans (zp_jdeg A).le),?_⟩
  exact zp_wt _ (by decide) _
theorem blank (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1) (hl : ht P < l)
    {A : Polynomial L} (hc : ∀ i : Window l r, (zp A * P).coeff (exp k i) = 0)
    (hd : d ∈ (zp A * P).support) : d 3 < k ∨ k+r ≤ d 3 := by
  by_contra! he
  obtain ⟨h₀,h₁,h₂⟩ := zp_caps A
  have h₃ := (le_degreeOf_of_mem_support 0 hd).trans ((degree0 _).trans
    (show jdeg (zp A*P) ≤ 4 from (weightedTotalDegree_mul_le ..).trans
      (show jdeg (zp A)+jdeg P ≤ 4 by omega)))
  have h₄ := (le_degreeOf_of_mem_support 1 hd).trans ((degreeOf_mul_le ..).trans
    (show degreeOf 1 (zp A)+degreeOf 1 P ≤ 1 by omega))
  have h₅ := (height_index hd).trans_lt ((weightedTotalDegree_mul_le ..).trans_lt
    (show ht (zp A)+ht P < l by omega))
  unfold grade at h₅
  let i : Window l r :=
    (⟨d 0,by omega⟩,⟨d 1,by omega⟩,⟨d 2,by omega⟩,⟨d 3-k,by omega⟩)
  have ei : exp k i = d := by
    dsimp only [exp,i]
    rw [Nat.add_sub_of_le he.1,← vector_repr d]
  exact (mem_support_iff.mp hd) (ei ▸ hc i)
end Projection
end Pressure
end Quartz71
end
end

/- QuartzProjectCut -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Projection
open Module Miss
variable {P Q R : Panel} {d : Exp} {m n l r k : ℕ}
def part (P : Panel) (s : Exp → Prop) : Panel :=
  ∑ d ∈ P.support.filter s, monomial d (P.coeff d)
theorem slice_mem {s : Exp → Prop} (hd : d ∈ (part P s).support) : d ∈ P.support ∧ s d := by
  obtain ⟨e,he,hm⟩ := mem_biUnion.mp (support_sum hd)
  rw [support_monomial] at hm
  split at hm
  · exact (notMem_empty _ hm).elim
  · rw [mem_singleton.mp hm]
    exact mem_filter.mp he
theorem parts (P : Panel) (s : Exp → Prop) :
    P = part P s + part P (fun d => ¬ s d) := by
  rw [part,part,sum_filter_add_sum_filter_not]
  exact P.as_sum
theorem zdiv : zVar^n ∣ P ↔ ∀ d ∈ P.support, n ≤ d 3 := by
  constructor
  · rintro ⟨Q,rfl⟩ d hd
    obtain ⟨a,ha,b,_,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
    rw [zVar,X_pow_eq_monomial,support_monomial,ite_eq_right one_ne_zero,mem_singleton] at ha
    rw [ha,Finsupp.add_apply,Finsupp.single_eq_same]
    exact Nat.le_add_right ..
  · intro h
    rw [P.as_sum]
    refine Finset.dvd_sum fun d hd => ?_
    rw [monomial4]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (pow_dvd_pow _ (h d hd)) _) _
theorem zsmall (hk : 0 < k) :
    degreeOf 3 (part P (fun d => d 3 < k)) < k := by
  have h : degreeOf 3 (part P (fun d => d 3 < k)) ≤ k-1 := by
    apply degreeOf_le_iff.mpr
    intro d hd
    have hd' : d 3 < k := (slice_mem hd).2
    omega
  omega
theorem sub_caps (hs : Q.support ⊆ P.support) :
    ht Q ≤ ht P ∧ jdeg Q ≤ jdeg P ∧ degreeOf 1 Q ≤ degreeOf 1 P ∧
    degreeOf 3 Q ≤ degreeOf 3 P := by
  exact ⟨ht_le.mpr fun _ hd => height_index (hs hd),jdeg_le.mpr fun _ hd => jdeg_index (hs hd),
    degreeOf_le_iff.mpr fun _ hd => le_degreeOf_of_mem_support _ (hs hd),
    degreeOf_le_iff.mpr fun _ hd => le_degreeOf_of_mem_support _ (hs hd)⟩
theorem cut (hk : 0 < k) (hb : ∀ d ∈ P.support, d 3 < k ∨ k+r ≤ d 3) :
    ∃ R Q, P = R + zVar^(k+r)*Q ∧ degreeOf 3 R < k ∧
    R.support ⊆ P.support ∧ (zVar^(k+r)*Q).support ⊆ P.support := by
  let s := fun d : Exp => d 3 < k
  have hh : zVar^(k+r) ∣ part P (fun d => ¬ s d) := by
    refine zdiv.mpr fun d hd => ?_
    exact (hb d (slice_mem hd).1).resolve_left (slice_mem hd).2
  obtain ⟨Q,hQ⟩ := hh
  refine ⟨part P s,Q,?_,zsmall hk,fun _ hd => (slice_mem hd).1,?_⟩
  · rw [← hQ]
    exact parts _ _
  rw [← hQ]
  exact fun _ hd => (slice_mem hd).1
end Projection
end Pressure
end Quartz71
end
end

/- QuartzProjectContact -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Projection
open Module Miss
variable {P Q R : Panel} {d : Exp} {m n l r k : ℕ}
theorem seed_scale (P : Panel) : degreeOf 3 (scale P) ≤ degreeOf 3 P := by
  rw [← weightedTotalDegree_piSingle]
  unfold scale
  apply wt_subst
  intro d hd
  let w : Fin 4 → ℕ := Pi.single 3 1
  have hs : weightedTotalDegree w (xVar*uVar) ≤ 0 := by
    refine (weightedTotalDegree_mul_le ..).trans ?_
    rw [wt_var,wt_var]
    decide
  have hv : weightedTotalDegree w (uVar+xVar*vVar) ≤ 0 := by
    refine (wt_add ..).trans (max_le ?_ ((weightedTotalDegree_mul_le ..).trans ?_))
    · rw [wt_var]; decide
    · rw [wt_var,wt_var]; decide
  change d 0*weightedTotalDegree w (xVar*uVar) + d 1*weightedTotalDegree w (uVar+xVar*vVar) +
    d 2*weightedTotalDegree w xVar + d 3*weightedTotalDegree w zVar ≤ degreeOf 3 P
  rw [Nat.eq_zero_of_le_zero hs,Nat.eq_zero_of_le_zero hv,wt_var,wt_var]
  simpa [w] using (le_degreeOf_of_mem_support 3 hd)
theorem divide_split (hn : xVar^n ∣ P+zVar^k*Q) (he : degreeOf 3 P < k) :
    xVar^n ∣ Q := by
  have hh : xVar^n ∣ zVar^k*Q := by
    refine divide_iff.mpr fun d hd => ?_
    have hm : d ∉ P.support := fun hh => he.not_ge
      ((zdiv.mp (dvd_mul_right ..) _ hd).trans (le_degreeOf_of_mem_support 3 hh))
    apply divide_iff.mp hn
    rw [add_comm]
    exact support_sdiff_support_subset_support_add _ _ (mem_sdiff.mpr ⟨hd,hm⟩)
  have hz : ¬ xVar^(0+1) ∣ zVar^k := by
    rw [pow_one]
    intro hd
    have h := deg_dvd 2 hd (pow_ne_zero k (X_ne_zero _))
    rw [xVar,zVar,degreeOf_X_self,degreeOf_pow_eq _ _ _ (X_ne_zero _)] at h
    simp [degreeOf_X] at h
  exact divide_product (n := 0) (m := n) (by rw [pow_zero]; exact one_dvd _) hz hh
theorem inherits {b : Polynomial L} (h : zp b * P = R + zVar^(k+4)*Q)
    (he : degreeOf 3 R < k) (hj : jdeg R ≤ 4) (A : Frame)
    (hd : xVar^n ∣ A.shift P) : xVar^n ∣ A.shift Q := by
  have hh := congrArg A.shift h
  rw [map_mul,map_add,map_mul,map_pow,A.shift_z] at hh
  have hl := dvd_mul_of_dvd_right hd (A.shift (zp b))
  rw [hh] at hl
  refine divide_split hl ?_
  rw [A.shift_scale]
  exact (seed_scale _).trans_lt ((A.move_seed _).trans_lt (by omega))
end Projection
end Pressure
end Quartz71
end
end

/- QuartzProjectLaw -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Projection
open Module Miss
variable {P Q R : Panel} {d : Exp} {m n l r k : ℕ}
structure Companion (P : Panel) where
  Q : Panel
  independent : ¬ P ∣ Q
  jet : jdeg Q ≤ 4
  slope : degreeOf 1 Q ≤ 1
  seed : degreeOf 3 Q < degreeOf 3 P
  height : ht Q ≤ ht P
  contact : ∀ (A : Frame) (n : ℕ), xVar^n ∣ A.shift P → xVar^n ∣ A.shift Q
theorem companion (hn : P ≠ 0) (hu : jdeg P ≤ 4) (hv : degreeOf 1 P ≤ 1)
    (hh : ht P < 900001) (he : 40000004 ≤ degreeOf 3 P) :
    Nonempty (Companion P) := by
  obtain ⟨b,hb,hl,hg⟩ := gap P (l := 900001) (r := 4) (k := 40000000) (by decide)
  have h₀ : zp b * P ≠ 0 := mul_ne_zero (zp_ne hb) hn
  have hd : ∀ d ∈ (zp b*P).support, d 3 < 40000000 ∨ 40000000+4 ≤ d 3 := fun _ => blank hu hv hh hg
  obtain ⟨R,Q,hq,hR,h₁,h₂⟩ := cut (by decide : 0 < 40000000) hd
  obtain ⟨hr,hr',hrv,hrs⟩ := sub_caps h₁
  obtain ⟨htt,hj,hv',hs⟩ := sub_caps h₂
  obtain ⟨h₃,h₄,h₅⟩ := zp_caps b
  have hj' : jdeg (zp b * P) = jdeg P := by
    rw [jdeg,weightedTotalDegree_mul _ _ _ (zp_ne hb) hn,show weightedTotalDegree _ (zp b) = 0 from h₃,zero_add]
    rfl
  have ht' : ht (zp b * P) = ht P := by
    rw [ht,weightedTotalDegree_mul _ _ _ (zp_ne hb) hn,show weightedTotalDegree _ (zp b) = 0 from h₅,zero_add]
    rfl
  have hQ : Q ≠ 0 := by
    intro hz
    rw [hz,mul_zero,add_zero] at hq
    rw [← hq,degreeOf_mul_eq (zp_ne hb) hn] at hR
    omega
  have hd' : degreeOf 3 Q < degreeOf 3 P := by
    rw [degreeOf_mul_eq (pow_ne_zero _ (X_ne_zero _)) hQ,degreeOf_mul_eq (zp_ne hb) hn,
      degreeOf_pow_eq _ _ _ (X_ne_zero _),degreeOf_X_self] at hs
    have hs' := zp_degree b
    omega
  have hpn : zVar^(40000000+4)*Q ≠ 0 := mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) hQ
  refine ⟨⟨Q,fun hd => hd'.not_ge (deg_dvd 3 hd hQ),?_,?_,hd',?_,?_⟩⟩
  · have hs : jdeg Q ≤ jdeg (zVar^(40000000+4)*Q) := by
      rw [jdeg,jdeg,weightedTotalDegree_mul _ _ _ (pow_ne_zero _ (X_ne_zero _)) hQ]
      exact Nat.le_add_left _ _
    exact hs.trans (hj.trans (hj'.le.trans hu))
  · exact (deg_dvd 1 (dvd_mul_left ..) hpn).trans
      (hv'.trans ((degreeOf_mul_le ..).trans (by omega)))
  · have hs : ht Q ≤ ht (zVar^(40000000+4)*Q) := by
      rw [ht,ht,weightedTotalDegree_mul _ _ _ (pow_ne_zero _ (X_ne_zero _)) hQ]
      exact Nat.le_add_left _ _
    exact hs.trans (htt.trans ht'.le)
  · exact fun A _ => inherits hq hR (hr'.trans (hj'.le.trans hu)) A
end Projection
end Pressure
end Quartz71
end
end

/- QuartzIntersect -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical Polynomial
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {H J : Law} {i : Fin 4} {d : Exp4} {x y u v s q D E : ℕ}
theorem Input.pair (h : Input r g t B V F a w) (hΓ : Γ ⊆ t) (hir : Irreducible H)
    (hv : degreeOf 1 H = 1) (hw : degreeOf 1 J ≤ 1) (hnd : ¬ H ∣ J)
    (hx : jetDegree H ≤ x) (hy : jetDegree J ≤ y)
    (hp : 1 ≤ x) (hq : 1 ≤ y) (hD : x + y - 1 ≤ D) (hlo : 2 ≤ D) (hhi : D ≤ 448)
    (hm : degreeOf 2 H + degreeOf 2 J < p) (he : seedDegree H + seedDegree J ≤ E)
    (hH : Counts g Γ H) (hJ : Counts g Γ J) :
    10000 * Γ.card ≤ 10000 * D + 10000 * E + 89000 * (D-1) * E :=
  h.value_small hΓ (eliminate_ne hir hv hnd) ((eliminate_degree0 hx hy hp hq).trans hD)
    (eliminate_omit hv.le hw) ((eliminate_degree H J 2).trans_lt hm)
    ((eliminate_height H J).trans he) hlo hhi (eliminate_counts hH hJ)
theorem Input.critical (h : Input r g t B V F a w) (hΓ : Γ ⊆ t) (hir : Irreducible H)
    (hv : degreeOf 1 H = 1) (hp : 0 < degreeOf i H) (hq : degreeOf i H < p)
    (hx : jetDegree H ≤ x) (hlo : 2 ≤ x) (hhi : x ≤ 224)
    (hm : 2 * degreeOf 2 H < p) (he : seedDegree H ≤ E)
    (hH : Counts g Γ H) (hJ : Counts g Γ (pderiv i H)) :
    10000 * Γ.card ≤ 10000 * (2*x-1) + 10000 * (2*E) + 89000 * (2*x-2) * (2*E) := by
  rw [show 2*x-2 = (2*x-1)-1 by omega]
  refine h.pair hΓ hir hv ((degreeOf_pderiv_le ..).trans hv.le) (pderiv_proper hp hq)
    hx ((jetDegree_pderiv ..).trans hx) (by omega) (by omega) (by omega)
    (by omega) (by omega) ?_ ?_ hH hJ
  · have := degreeOf_pderiv_le i 2 H
    omega
  · have h' : seedDegree (pderiv i H) ≤ seedDegree H :=
      Nat.add_le_add (degreeOf_pderiv_le ..) (Nat.mul_le_mul_left _ (degreeOf_pderiv_le ..))
    omega
theorem Input.critical_small (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hir : Irreducible H) (hv : degreeOf 1 H = 1)
    (hp : 0 < degreeOf i H) (hq : degreeOf i H < p)
    (hx : jetDegree H ≤ 6) (hm : degreeOf 2 H ≤ 30000) (he : degreeOf 3 H ≤ 30)
    (hH : Counts g Γ H) (hJ : Counts g Γ (pderiv i H)) :
    Γ.card ≤ 12*10^12 := by
  have h' := h.critical hΓ hir hv hp hq hx (by decide) (by decide)
    (by unfold Soft.Twist.p; omega) (E := 30000 + p * 30)
    (Nat.add_le_add hm (Nat.mul_le_mul_left _ he)) hH hJ
  unfold Soft.Twist.p at h'
  omega
theorem Input.critical_slope (h : Input r g t B V F a w) (hΓ : Γ ⊆ t)
    (hv : degreeOf 1 H = 1) (hx : jetDegree H ≤ x) (hlo : 2 ≤ D)
    (hhi : D ≤ 448) (hx' : x ≤ D+1) (hm : degreeOf 2 H < p) (he : seedDegree H ≤ E)
    (hJ : Counts g Γ (pderiv 1 H)) :
    10000 * Γ.card ≤ 10000 * D + 10000 * E + 89000 * (D-1) * E := by
  refine h.value_small hΓ (pderiv_ne (i := 1) (by omega) (by rw [hv]; decide))
    ((slope_degree H).trans (by omega)) (slope_omit hv.le)
    ((degreeOf_pderiv_le ..).trans_lt hm) ?_ hlo hhi hJ
  exact (Nat.add_le_add (degreeOf_pderiv_le ..)
    (Nat.mul_le_mul_left _ (degreeOf_pderiv_le ..))).trans he
end Quartz71
end
end

/- QuartzProjectShort -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {H : Law} {f : Decoders}
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
theorem short_price (h : Input r g t B V F a w) (ho : Output B V F g f w t)
    (hΓ : Γ ⊆ t) (hh : Irreducible H) (hv : degreeOf 1 H = 1)
    (hw : 0 < degreeOf 3 H) (hu : jetDegree H ≤ 4)
    (ha : degreeOf 2 H ≤ 450000) (hs : seedDegree H ≤ E)
    (he : 2130706434 ≤ E) (hc : Counts g Γ H)
    (hn : P ≠ 0) (hv' : degreeOf 1 P ≤ 1)
    (hj : jdeg P ≤ 4) (hm : degreeOf 3 P < 1000000000)
    (hf : Solves (raw f) Γ P) : Γ.card ≤ 110*E := by
  have ht := bank_transfer h ho
  have hb := ht.toBase
  have hl := hb.base_linear
  let J := (bank B V F w).map2.lift (jdeg P+degreeOf 1 P) P
  have hd : degreeOf 3 J ≤ 1000000004 :=
    (hb.out_seed ht.degreeB ht.degreeF ht.degreeG _ P).trans (by omega)
  have hvJ := (place_deg₁ J).trans ((hl.slope _ P).trans hv')
  have huJ := (place_jdeg J).trans ((hl.jet _ P).trans hj)
  have hsJ := (place_seed J).trans hd
  have hnd : ¬ H ∣ place J := by
    intro hd
    obtain ⟨Q,hQ⟩ := hd
    have hn' : place J ≠ 0 := place_ne (hb.lift_ne hn le_rfl)
    have hs' : degreeOf 3 H ≤ degreeOf 3 (place J) := by
      rw [hQ] at hn' ⊢
      rw [degreeOf_mul_eq hh.ne_zero (right_ne_zero_of_mul hn')]
      exact Nat.le_add_right ..
    rw [place_deg₃] at hs'
    omega
  have hd' : degreeOf 2 H + degreeOf 2 (place J) < p := by
    unfold seedDegree at hsJ
    unfold Soft.Twist.p
    omega
  have hc' := h.pair hΓ hh hv hvJ hnd hu huJ (D := 7) (E := 2*E)
    (by decide) (by decide) (by decide) (by decide) (by decide) hd'
    (by omega) hc (place_count (ht.back hΓ hf))
  omega
def Tall (h : Input r g t B V F a w) (E : ℕ) : Prop :=
  ∀ C : Fixed h E, 1000000000 ≤ degreeOf 3 C.P → False
theorem Fixed.long {h : Input r g t B V F a w} (C : Fixed h E)
    (hs : 1000000000 ≤ degreeOf 3 C.P) : Nonempty (Projection.Companion C.P) := by
  refine Projection.companion C.irr.ne_zero C.jet.le C.slope_deg.le ?_ (by omega)
  have ht := C.ordered
  have ht₁ := cnt_le C.q 3
  have ht₂ := cnt_le C.q 4
  have ht₃ := cnt_le C.q 5
  unfold sites d₀ at *
  omega
end Shared
end Axis
end Pressure
end Quartz71
end
end

/- QuartzProjectTall -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Quartz71
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices.Orbit Koala73.Slices
open Finset MvPolynomial
open K1_14 (L liftPoly)
open Soft.Twist (p σ)
open scoped Classical
namespace Pressure
namespace Axis
open Sheet
namespace Shared
variable {H : Law} {f : Decoders}
variable {r : I → K} {g F : Decoders} {t Γ : Finset K} {B V : Polynomial K} {a : ℕ} {w : K}
variable {P : Panel} {q : I → ℕ} {z y : K} {E : ℕ}
theorem center_tall (h : Input r g t B V F a w) (hE : 2130706434 ≤ E)
    (hc : Tall h E) (ho : Output B V F g f w t) (hΓ : Γ ⊆ t)
    (hg : GridData (frame r B V F w) (raw f) Γ) (hp : Solves (raw f) Γ P)
    (hi : Irreducible P) (hu : jdeg P = 4) (hv : degreeOf 1 P = 1)
    (hb : degreeOf 0 (slope P) = 3) (he : degreeOf 3 P + 4 ≤ E)
    (htall : 1000000000 ≤ degreeOf 3 P)
    (hq : ∀ i, q i ≤ 5) (hh : Exact (frame r B V F w) P q) (C : Centered P)
    (ht : d₀+3*(Pressure.ht P-4*d₀) < cnt q 3+cnt q 5+cnt q 4+cnt q 4) :
    Γ.card ≤ 342472*E := by
  rcases index_or_price hg hi hu hv hb he hE hp hq hh ht with hcost|⟨hn,hx,_,hz⟩
  · exact hcost.trans (Nat.mul_le_mul_right _ (by decide))
  by_cases hl : cnt q 3*1476+cnt q 4*1452+cnt q 5*1428 ≤
      205367*1476+2052*min (Pressure.ht P-4*d₀) 270125
  · exact (hg.wide_sharp hi hu hv hh hp hE (by omega) hq hl).trans
      (Nat.mul_le_mul_right _ (by decide))
  by_cases hbad : Γ.card ≤ 342472*E
  · exact hbad
  have hw : ∀ z ∈ t, ∀ y ∈ t, wedge B V F w P z y = 0 := by
    by_contra! hneg
    obtain ⟨z,hz',y,hy',hw⟩ := hneg
    have hm := wedge_cap h hh hu.le hv.le hz' hy' hw
    exact hbad
      (Miss.Stage.moving h ho hΓ hg hi hu hv hh hp he hE hq ht hx hm)
  rcases fixed_cap h hΓ hg hh (show degreeOf 3 P ≤ E by omega) hE hu.le hv.le hb hw
    with hsmall|hnx
  · omega
  by_cases hrow : 2*cnt q 3+cnt q 4+2*cnt q 5 ≤
      3*d₀+2*(Pressure.ht P-4*d₀)+3*a+B.natDegree
  · exact price h ho hΓ hg hi hu hv hh hp he hE hq ht hnx hrow
  have hc' : EqualMoments h P := fun h₁ h₂ hw U T hs =>
    compatible h hh hg hu hv.le hrow hw h₁ h₂ U T hs
  rcases Forced.pressure hg hh hi hu hv hb he hE hp hq ht (lt_of_not_ge hl) hn.le hx hz
    with hs|⟨h₁,h₂,h₃,hf⟩
  · exact hs
  obtain ⟨D⟩ := standard C
  obtain ⟨z,hz,U,hU,hN,hI,hf',htip⟩ := chosen D hg hh hi hu hv hb he hE hp ht
    (lt_of_not_ge hl) hx hf
  by_cases hjoint : 2*cnt q 2+3*cnt q 3+3*cnt q 4+4*cnt q 5 ≤
      8*d₀+5*(Pressure.ht P-4*d₀)+6*a+2*B.natDegree
  · exact joint_price h ho hΓ hg hi hu hv hh hp he hE hq ht hnx hjoint
  have hlim : Pressure.ht P-4*d₀ ≤ 305835 := by
    have ht₁ := cnt_le q 3
    have ht₂ := cnt_le q 4
    have ht₃ := cnt_le q 5
    unfold sites d₀ at *
    omega
  obtain ⟨hd,Δ,hΔ,hs,hy⟩ := many h hΓ hg hu hv hb he hE hh hlim hjoint hw hc' D hz U hU hN hf'
    (lt_of_not_ge hbad)
  exact False.elim <| hc ⟨f,Γ,P,q,ho,hΓ,hg,hp,hi,hu,hv,hb,he,hq,hh,ht,hn,hnx,lt_of_not_ge hl,h₁,h₂,h₃,
    lt_of_not_ge hrow,lt_of_not_ge hjoint,hw,hc',hf,D,z,hz,U,hU,hN,hI,hf',htip,hd,Δ,hΔ,hs,hy,hE,
    lt_of_not_ge hbad⟩ htall
end Shared
end Axis
end Pressure
end Quartz71
end
end
end Twice
