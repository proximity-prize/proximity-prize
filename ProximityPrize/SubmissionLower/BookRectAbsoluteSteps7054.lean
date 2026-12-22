import ProximityPrize.SubmissionLower.BookRectAbsoluteCoeff7054
import ProximityPrize.SubmissionLower.BookFullClipped7054

set_option autoImplicit false
set_option Elab.async false

section RectAbsoluteSteps7054

set_option maxHeartbeats 670000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat
namespace Rect
namespace Ladder
local instance denseRingAbsoluteSteps : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e q : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}

open Absolute


lemma in_mark (q : Jets5) (z : Poly4) (p : Fin 4 → BaseField) :
    q ∈ liftIdeal (point z p) ↔ MvPolynomial.eval (lifted z p) q = 0 := by
  obtain ⟨f,rfl⟩ := (pack BaseField).surjective q
  rw [mem_pack,packed_evaluation]
  rfl

lemma mark_move {D : Op} (h : allowed D) {γ : K} {q : Jets5}
    (h₀ : q ∈ liftIdeal (mark M F γ))
    (hp : ∀ i : Fin 5, pderiv i q ∈ liftIdeal (mark M F γ)) : D q ∈ liftIdeal (mark M F γ) := by
  rcases h with rfl | ⟨i,rfl⟩
  · simp only [mark,in_mark] at h₀ hp ⊢
    have ht := dX_eval (lifted parameter (jetPoint M F γ)) q
    simp only [h₀,Koala7000.StaticDiff.dX_zero,hp,zero_mul,Finset.sum_const_zero,add_zero] at ht
    exact ht.symm
  exact hp i

lemma word_commutes {D : Op} (hd : allowed D) (w : List (Fin 5)) (f : Jets5) :
    iterateD w (D f) = D (iterateD w f) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [iterateD,iterateD,ih];exact hd.goodOp i _

lemma dense.flow {D : Op} (hd : allowed D) (hqe : q ≤ e)
    (hf : f ∈ dense M F A C b e q m) (hn : n+e ≤ m) :
    act D f ∈ dense M F A C b e q n := by
  refine ⟨act_size hf.1 hd,?_⟩
  intro γ hγ w hw
  rw [packed_act,word_commutes hd]
  apply mark_move hd (hf.2 _ hγ w (by omega))
  intro t
  have hs := stepWt_le hqe t
  exact hf.2 _ hγ (t::w) (by simp only [wordWt,List.map_cons,List.sum_cons];unfold wordWt at hw;omega)

def Strong (R₀ : Ramp) (e m : ℕ) :=
  ∀ D : Op, allowed D → ∀ i, i+e ≤ m → ∀ f ∈ R₀.floor i, act D f ∈ R₀.floor (i+e)

lemma weightedRamp.strong (hqe : q ≤ e) (hx : ¬baseOf (dense M F A C b e q m) ⊥) :
    Strong (weightedRamp M F A C b e q m hx) e m := by
  intro D hd i hi f hf
  exact dense.flow (m:=m-i) hd hqe hf (n:=m-(i+e)) (by omega)

lemma Strong.repeated {D : Op} (h : Strong R₀ e m) (hd : allowed D)
    (hf : f ∈ R₀.floor k) (hl : k+e*l ≤ m) :
    (act D)^[l] f ∈ R₀.floor (k+e*l) := by
  induction l with
  | zero => simpa
  | succ l ih =>
    rw [Function.iterate_succ_apply',Nat.mul_succ,←add_assoc]
    rw [Nat.mul_succ] at hl
    exact h _ hd _ (by omega) _ (ih (by omega))

lemma act_repeat (D : Op) (l : ℕ) (f : Poly5) :
    pack BaseField ((act D)^[l] f) = D^[l] (pack BaseField f) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply',packed_act,ih,Function.iterate_succ_apply']


end Ladder
end Rect

end
end Koala7054

end RectAbsoluteSteps7054

section RectRide7054

set_option maxHeartbeats 640000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat
namespace Rect
namespace Ladder
local instance denseRingRide : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e q : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}


open Contact
variable {d₀ w g a₀ b₀ i₀ j₀ : ℕ}

variable {U : System}

open Absolute
open Koala7000.StaticDiff (dX dX_polyJetPoint_0 dX_polyJetPoint_1 dX_pow dX_C dX_zero)
variable {γ : K} {q z : Jets5}

def ride (q : Jets5) : Jets5 :=
  pderivX q + MvPolynomial.X 1 * pderiv 0 q + 2 * (MvPolynomial.X 2 * pderiv 1 q)

lemma drive {q : Jets5} (hq : q ∈ liftIdeal (mark M F γ)) (he : pderiv 2 q = 0) :
    ride q ∈ liftIdeal (mark M F γ) := by
  let u := lifted parameter (jetPoint M F γ)
  rw [mark,in_mark] at hq ⊢
  have ht := Absolute.dX_eval u q
  have hi (i : Fin 4) : u i.castSucc = jetPoint M F γ i := by
    simp [u]
  have h₀ : dX (u 0) = u 1 := by
    erw [hi 0,hi 1]
    exact dX_polyJetPoint_0 (K1_14.liftPoly (F.scalar γ))
  have h₁ : dX (u 1) = 2 * u 2 := by
    erw [hi 1,hi 2]
    exact dX_polyJetPoint_1 (K1_14.liftPoly (F.scalar γ))
  have h₃ : dX (u 3) = 0 := by
    erw [hi 3]
    exact dX_C _
  have h₄ : dX (u 4) = 0 := by
    have ht' : u 4 = u 3 ^ p7000 := by
      have hu4 : u 4 = MvPolynomial.eval (jetPoint M F γ) parameter := by
        change u (Fin.last 4) = _
        unfold u
        rw [lifted,Fin.lastCases_last]
      have hu3 : u 3 = jetPoint M F γ 3 := hi 3
      rw [hu4,hu3,parameter,map_pow,MvPolynomial.eval_X]
    rw [ht',dX_pow,h₃,mul_zero]
  change MvPolynomial.eval u q = 0 at hq
  rw [hq,dX_zero,Fin.sum_univ_five,h₀,h₁,h₃,h₄,he,map_zero] at ht
  change MvPolynomial.eval u (ride q) = 0
  rw [ride,map_add,map_add,map_mul,MvPolynomial.eval_X,map_mul,map_ofNat,map_mul,MvPolynomial.eval_X,ht]
  ring


lemma ride_e (he : pderiv 2 q = 0) : pderiv 2 (ride q) = 2 * pderiv 1 q := by
  rw [ride,map_add,map_add,←changeX_apply,commuteX 2 q,he,map_zero]
  rw [pderiv_mul,pderiv_mul,pderiv_mul,commute5 2 0 q,commute5 2 1 q,he]
  have h2 : (pderiv 2) (2:Jets5) = 0 := by rw [←one_add_one_eq_two,map_add];simp
  simp [pderiv_X,h2]

lemma ride_proper (hp : W.IsPrime) (hw : liftIdeal W = Ideal.span {q})
    (he : pderiv 2 q = 0) (hz : pderiv 1 q ∉ liftIdeal W) :
    ride q ∉ liftIdeal W := by
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  intro h
  have h1 : pderiv 2 (ride q) ∈ liftIdeal W := by
    rw [hw] at h ⊢
    obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp h
    rw [hz,pderiv_mul,he]
    simp [Ideal.mem_span_singleton]
  rw [ride_e he] at h1
  have hc : (2:Jets5) ∉ liftIdeal W := by
    simpa using (small_cast5 (liftIdeal W) (n:=2) (by decide) (by decide))
  exact (hP.mem_or_mem h1).elim hc hz

end Ladder
end Rect

end
end Koala7054

end RectRide7054

section RectUnbox7054

set_option maxHeartbeats 610000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat
namespace Rect
namespace Ladder
local instance denseRingUnbox : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e q : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}


open Contact
variable {d₀ w g a₀ b₀ i₀ j₀ : ℕ}

variable {U : System}

open Koala7000.Bezout3Cap (emb45Exp emb45Exp_apply_castSucc emb45Exp_apply_last)
open Absolute
abbrev Index5 := Fin 5 →₀ ℕ
abbrev Index4 := Fin 4 →₀ ℕ

def slab4 (z : Index5) : Index4 :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin 4 => z i.castSucc)

lemma slab4_eq (z : Index5) :
    emb45Exp (slab4 z) + Finsupp.single 4 (z 4) = z := by
  ext i
  induction i using Fin.lastCases with
  | last =>
    rw [show Fin.last 4 = 4 by rfl,Finsupp.add_apply,emb45Exp_apply_last,
      Finsupp.single_eq_same,zero_add]
  | cast j =>
    rw [Finsupp.add_apply,emb45Exp_apply_castSucc,
      Finsupp.single_eq_of_ne (show j.castSucc ≠ (4:Fin 5) from Fin.castSucc_ne_last j),add_zero]
    simp [slab4]

lemma split5 (z : Index5) (c : BaseField) :
    (pack BaseField).symm (MvPolynomial.monomial z c) =
      Polynomial.C (MvPolynomial.monomial (slab4 z) c) * Polynomial.X ^ (z 4) := by
  apply (pack BaseField).injective
  rw [AlgEquiv.apply_symm_apply,map_mul,map_pow,pack_C,pack_X,
    MvPolynomial.rename_monomial,MvPolynomial.X_pow_eq_monomial,MvPolynomial.monomial_mul,
    mul_one]
  exact congrArg (fun r => MvPolynomial.monomial r c) (slab4_eq z).symm

def inBounds (d₀ w a₀ b₀ : ℕ) (z : Index5) :=
  z 0 + z 1 + z 2 ≤ d₀ ∧ z 1 + 2*z 2 ≤ w ∧ z 3 ≤ a₀ ∧ z 4 ≤ b₀

lemma single5 {z : Index5} (h : inBounds d₀ w a₀ b₀ z) (c : BaseField) :
    Size ((pack BaseField).symm (MvPolynomial.monomial z c)) (cutBox d₀ w a₀) b₀ := by
  rw [split5]
  constructor
  · exact (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_X_pow _).le.trans h.2.2.2)
  intro j
  rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
  simp only [Finsupp.single_apply]
  split
  · intro t ht
    have htz : t = slab4 z := by
      by_contra he
      exact MvPolynomial.mem_support_iff.mp ht (by simp [he,Ne.symm he])
    subst t
    have hs (i : Fin 4) : slab4 z i = z i.castSucc := by simp [slab4]
    change slab4 z 3 ≤ a₀ ∧ slab4 z 2 ≤ w/2 ∧
      slab4 z 1 + slab4 z 2 ≤ w ∧ slab4 z 1 + 2 * slab4 z 2 ≤ w ∧
      slab4 z 0 + slab4 z 1 + slab4 z 2 ≤ d₀
    simp only [hs]
    change z 3 ≤ a₀ ∧ z 2 ≤ w/2 ∧ z 1+z 2 ≤ w ∧ z 1 + 2*z 2 ≤ w ∧ z 0+z 1+z 2 ≤ d₀
    unfold inBounds at h
    omega
  · exact hasCap4_zero _

lemma unbox (h : ∀ t ∈ y.support, inBounds d₀ w a₀ b₀ t) :
    Size ((pack BaseField).symm y) (cutBox d₀ w a₀) b₀ := by
  rw [y.as_sum,map_sum]
  suffices ∀ S : Finset Index5, S ⊆ y.support →
      Size (∑ z ∈ S, (pack BaseField).symm (MvPolynomial.monomial z (y.coeff z)))
        (cutBox d₀ w a₀) b₀ from this _ (Finset.Subset.refl _)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    rw [Finset.sum_empty]
    exact ⟨by simp,by intro j;simpa using hasCap4_zero (cutBox d₀ w a₀)⟩
  | @insert z S hz ih =>
    intro hh
    rw [Finset.sum_insert hz]
    exact sum_size (single5 (h _ (hh (mem_insert_self _ _))) _) (ih ((subset_insert _ _).trans hh))


end Ladder
end Rect

end
end Koala7054

end RectUnbox7054

section RectRideDegree7054

set_option maxHeartbeats 660000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat
namespace Rect
namespace Ladder
local instance denseRingRideDegree : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e q : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}


open Contact
variable {d₀ w g a₀ b₀ i₀ j₀ : ℕ}

variable {U : System}

open Absolute
open Koala7000.StaticDiff (dX dX_polyJetPoint_0 dX_polyJetPoint_1 dX_pow dX_C dX_zero)
variable {γ : K} {q z : Jets5}

open Koala7000.StaticSurface (sup_weight_mul_field)
variable {φ : Index5 → ℕ}

def additive5 (φ : Index5 → ℕ) := ∀ a b, φ (a+b) = φ a + φ b
def peak5 (φ : Index5 → ℕ) (x : Jets5) := x.support.sup φ

lemma peak5.pow (ha : additive5 φ) (hx : x ≠ 0) (j : ℕ) :
    peak5 φ (x^j) = j*peak5 φ x := by
  induction j with
  | zero =>
    have hh : φ 0 = 0 := by have h := ha 0 0;rw [zero_add] at h;omega
    simp [peak5,hh]
  | succ j ih =>
    rw [pow_succ,Nat.succ_mul,←ih]
    exact sup_weight_mul_field φ ha (pow_ne_zero j hx) hx

lemma peak5.prod (ha : additive5 φ) (hx : x ≠ 0) (hy : y ≠ 0) :
    peak5 φ (x*y) = peak5 φ x + peak5 φ y :=
  sup_weight_mul_field φ ha hx hy

lemma peak5.self {r : Index5} (hr : r ∈ x.support) : φ r ≤ peak5 φ x :=
  Finset.le_sup (f:=φ) hr

lemma peak5.step (ha : additive5 φ) (v : ℕ) (i j : Fin 5)
    (hs : φ (Finsupp.single i 1) ≤ φ (Finsupp.single j 1) + v)
    {r : Index5} (hr : r ∈ (MvPolynomial.X i * pderiv j x).support) :
    φ r ≤ peak5 φ x + v := by
  obtain ⟨a,ha',b,hb,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hr)
  have hp : a = Finsupp.single i 1 := by simpa [MvPolynomial.X,MvPolynomial.support_monomial] using ha'
  rw [mem_support_iff,coeff_pderiv] at hb
  have hk := peak5.self (φ:=φ) (mem_support_iff.mpr (left_ne_zero_of_mul hb))
  rw [ha] at hk
  rw [ha,hp]
  omega

lemma peak5.ride (ha : additive5 φ) (v : ℕ)
    (h1 : φ (Finsupp.single 1 1) ≤ φ (Finsupp.single 0 1) + v)
    (h2 : φ (Finsupp.single 2 1) ≤ φ (Finsupp.single 1 1) + v) :
    peak5 φ (Ladder.ride x) ≤ peak5 φ x + v := by
  apply Finset.sup_le
  intro r hr
  rw [Ladder.ride,two_mul] at hr
  rcases mem_union.mp (support_add hr) with h|h
  · rcases mem_union.mp (support_add h) with h|h
    · exact (peak5.self (support_pderivX_subset _ h)).trans (Nat.le_add_right _ _)
    · exact peak5.step ha v _ _ h1 h
  · rcases mem_union.mp (support_add h) with h|h <;> exact peak5.step ha v _ _ h2 h

lemma peak5.trade {v : ℕ} (ha : additive5 φ) (h1 : φ (Finsupp.single 1 1) ≤ φ (Finsupp.single 0 1) + v)
    (h2 : φ (Finsupp.single 2 1) ≤ φ (Finsupp.single 1 1) + v)
    (hx : x ≠ 0) (hr : Ladder.ride x ≠ 0) (hz : z ≠ 0)
    (hv : v ≤ peak5 φ x) (hm : 2*m ≤ n) :
    peak5 φ (Ladder.ride x^m*z) ≤ peak5 φ (x^n*z) := by
  rw [peak5.prod ha (pow_ne_zero _ hr) hz,peak5.prod ha (pow_ne_zero _ hx) hz,
    peak5.pow ha hr,peak5.pow ha hx]
  apply Nat.add_le_add_right
  calc
    _ ≤ m * (peak5 φ x + peak5 φ x) := Nat.mul_le_mul_left _ ((peak5.ride ha _ h1 h2).trans
      (Nat.add_le_add_left hv _))
    _ = (2*m)*peak5 φ x := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hm


end Ladder
end Rect

end
end Koala7054

end RectRideDegree7054

section RectRideSize7054

set_option maxHeartbeats 650000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)
open Koala7000.StaticDiff (b7000 T7000 cpConst)
open Koala7014.CascadePair (coord5)
open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

open MvPolynomial Koala7044.Five Koala7044.Seed Koala7049.Lift
open scoped ENat
namespace Rect
namespace Ladder
local instance denseRingRideSize : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e q : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}


open Contact
variable {d₀ w g a₀ b₀ i₀ j₀ : ℕ}

variable {U : System}

open Absolute
open Koala7000.StaticDiff (dX dX_polyJetPoint_0 dX_polyJetPoint_1 dX_pow dX_C dX_zero)
variable {γ : K} {q z : Jets5}

open Koala7000.StaticSurface (sup_weight_mul_field)
variable {φ : Index5 → ℕ}

lemma sizeTrade (hf : Size f (cutBox d₀ w a₀) b₀)
    (hh : pack BaseField f = x^n*z) (hx : x ≠ 0) (hz : z ≠ 0)
    (hr : ride x ≠ 0) (hd : pderiv 1 x ≠ 0) (hm : 2*m ≤ n) :
    Size ((pack BaseField).symm ((ride x)^m*z)) (cutBox d₀ w a₀) b₀ := by
  have ht (φ : Index5 → ℕ) (v r : ℕ) (ha : additive5 φ)
      (h1 : φ (Finsupp.single 1 1) ≤ φ (Finsupp.single 0 1) + v)
      (h2 : φ (Finsupp.single 2 1) ≤ φ (Finsupp.single 1 1) + v)
      (hv : v ≤ peak5 φ x) (hc : ∀ l ∈ (pack BaseField f).support, φ l ≤ r) :
      ∀ l ∈ ((ride x)^m*z).support, φ l ≤ r := by
    intro l hl
    have hf' : peak5 φ (x^n*z) ≤ r := by rw [←hh];exact Finset.sup_le hc
    exact (peak5.self hl).trans ((peak5.trade ha h1 h2 hx hr hz hv hm).trans hf')
  apply unbox
  intro l hl
  constructor
  · exact ht (fun i => i 0 + i 1 + i 2) 0 d₀
      (by intro u v; simp only [Finsupp.add_apply];omega)
      (by simp [Finsupp.single_apply]) (by simp [Finsupp.single_apply]) (Nat.zero_le _) (fun _ h => (box5 hf h).1) l hl
  refine ⟨?_,?_,?_⟩
  · apply ht (fun i => i 1 + 2*i 2) 1 w
      (by intro u v; simp only [Finsupp.add_apply];omega)
      (by simp [Finsupp.single_apply]) (by simp [Finsupp.single_apply]) _ (fun _ h => (box5 hf h).2.2.1) l hl
    obtain ⟨i,hi,hp⟩ := nonempty_d hd
    exact (Nat.succ_le_of_lt hp).trans ((Nat.le_add_right _ _).trans (peak5.self (φ:=fun i => i 1 + 2*i 2) hi))
  · exact ht (fun i => i 3) 0 a₀ (by intro u v; simp only [Finsupp.add_apply])
      (by simp [Finsupp.single_apply]) (by simp [Finsupp.single_apply]) (Nat.zero_le _) (fun _ h => (box5 hf h).2.2.2.1) l hl
  · exact ht (fun i => i 4) 0 b₀ (by intro u v; simp only [Finsupp.add_apply])
      (by simp [Finsupp.single_apply]) (by simp [Finsupp.single_apply]) (Nat.zero_le _) (fun _ h => (box5 hf h).2.2.2.2) l hl


end Ladder
end Rect

end
end Koala7054

end RectRideSize7054
