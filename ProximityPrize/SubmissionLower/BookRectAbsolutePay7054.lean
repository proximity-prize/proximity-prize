import ProximityPrize.SubmissionLower.BookRectAbsoluteSteps7054

set_option autoImplicit false
set_option Elab.async false

section RectAbsolutePay7054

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
local instance denseRingAbsolutePay : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}

open Absolute


variable {v u₀ : ℕ} {q : Jets5} {g : Poly5} {t' : Op}

lemma Deep.aTest (h : Deep R₀ e u₀ m) (y : Strong R₀ e m) (hqe : u₀ ≤ e)
    (hb : baseOf (R₀.floor m) V) (hf : f ∈ R₀.floor k) (t : Fin 5) {D : Op} (ha : allowed D) :
    test t D (liftIdeal V) u₀ e (m+1-k) (pack BaseField f) := by
  intro u
  by_cases hi : k+e*u ≤ m
  · have h1 := h.full hqe le_rfl hb (y.repeated ha hf hi) t
    rw [act_repeat,← Nat.sub_sub] at h1
    exact h1
  rw [show m+1-k-e*u = 0 by omega]
  exact van.start

lemma Warrants.absolute (h : Warrants W [f,r,s,g] n)
    (hx : Axes (liftIdeal W) x y) (ht : Axis (liftIdeal W) t p)
    (hz : Extra (liftIdeal W) t t' q) (hu : 0 < u₀) (he : 0 < e)
    (hf : test t t' (liftIdeal W) u₀ e l (pack BaseField f))
    (hr : test t t' (liftIdeal W) u₀ e m (pack BaseField r))
    (hs : test t t' (liftIdeal W) u₀ e d (pack BaseField s))
    (hg : test t t' (liftIdeal W) u₀ e v (pack BaseField g))
    (hn : v+d+m+l ≤ 16000) (hw : 10001*u₀*u₀*e*e*j ≤ 10000*(l*m*d*v)) : j ≤ n := by
  have hp := h.path.stop
  apply h.length hp
  have ht4 : Ideal.ofList [f,r,s,g] = Ideal.span {f,r,s,g} := by
    rw [of_four,Rect.quad,trio_span,←Ideal.span_union]
    congr 1;ext z;simp;tauto
  rw [ht4,pack_length _ hp,liftIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_insert_eq,
    Set.image_insert_eq,Set.image_singleton]
  by_cases hj : 0 < j
  · have hpos : 0 < 10000*(l*m*d*v) := (show 0 < 10001*u₀*u₀*e*e*j by positivity).trans_le hw
    have h₁ : 0 < l := Nat.pos_of_ne_zero fun hl => by simp [hl] at hpos
    have h₂ : 0 < m := Nat.pos_of_ne_zero fun hm => by simp [hm] at hpos
    have h₃ : 0 < d := Nat.pos_of_ne_zero fun hd => by simp [hd] at hpos
    have h₄ : 0 < v := Nat.pos_of_ne_zero fun hv => by simp [hv] at hpos
    exact quad_length hx ht hz hu he hf h₁ hr h₂ hs h₃ hg h₄ (four_correction hn hu he hw hj)
  simp [Nat.eq_zero_of_not_pos hj]


lemma Deep.unconditional (h : Deep R₀ e u₀ m) (y₀ : Strong R₀ e m) (hu : 0 < u₀) (hqe : u₀ ≤ e)
    (h₀ : RecordAt R₀ W a b f r s) (hv : g ∈ R₀.floor n)
    (hb : baseOf (R₀.floor m) W) (hL : Warrants W [f,r,s,g] l)
    (hw : d5 W = 1) (hx : ∃ x y, Axes (liftIdeal W) x y) (hmax : m < 4000)
    (hpay : 10001*u₀*u₀*e*e*j ≤ 10000*((m+1)*(m+1-a)*(m+1-b)*(m+1-n))) : j ≤ l := by
  obtain ⟨x,y,hxy⟩ := hx
  obtain ⟨t,hti,p,ht⟩ := Absolute.first hxy.prime hw.le
  obtain ⟨D,ha,q,hq⟩ := Absolute.second hxy.prime hw.le hti
  exact hL.absolute hxy ht hq hu (by omega) (h.aTest y₀ hqe hb h₀.head t ha)
    (h.aTest y₀ hqe hb h₀.mid t ha) (h.aTest y₀ hqe hb h₀.tail t ha)
    (h.aTest y₀ hqe hb hv t ha) (by omega) hpay


end Ladder
end Rect

end
end Koala7054

end RectAbsolutePay7054

section RectAbsoluteCount7054

set_option maxHeartbeats 710000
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

open Koala7044.Five Koala7044.Seed
open K1_13_6 (GeoField)
open K1_13_6_2 (GeoJets5)
open K1_13_6_2_4 (Exponent DimLE)
open K1_13_6_2_4_1 (Grade Form Represents gradedHilbert squarefree squarefree_degree unitGrade)
open Low48BentCycle (Family slot diagonalExponents mixedDegree mixedDegree_eq diagonal_hilbert gradedIdeal)
open Koala7000.Bezout3Cap (lastSlotSet ext5 emb45Exp emb45Exp_apply_last zero_mem_nsmul_lastSlotSet
  dimLE4_bot)
open scoped BigOperators Pointwise ENat

namespace Rect


open Koala7000.Bezout3Cap (DimLE4)
open Koala7000.StaticDiff (dimLE4_iff_hilbert_le natDegree_affineHilbertPolynomial_ext5_eq)
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014 IsolatedCurve22J_7014 Kcost1)
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {D : Bounds} {f r s : Poly5} {m g : ℕ} {W : Ideal Poly5} {L : Cap4}


variable {V : Ideal Poly5} {Δ A : Finset K} {κ : ℚ} {a : Poly5}

open MvPolynomial Koala7049.Lift
namespace Ladder


open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (exists_clear_denom_toPoly3Z toPoly3Z_aeval_X3 isPrime_map_toPoly3Z)
open Koala7000.StaticDiff (finrank_le_curveDeg4_var)
open Koala7014.IsolatedJet22J (lamMode1)
variable {C : Ideal Poly4} {n : ℕ}


open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
variable {c : Cap4} {l : List Poly5} {I : Ideal Poly3Z} {Q : Ideal Poly4}


variable {D' : Bounds} {w : ℕ}
local instance stemAbsoluteCount : CommRing Poly5 := inferInstance


variable {R : Ledger}

variable {B : Bills}

open Koala7000.StaticDiff (Cstat)
variable {d b : ℕ}

variable {g₀ : Ideal Poly5 → Poly5} {z : ℕ}

open Koala6978.Jet4.AlgGeo (cycleWeight)
open Koala6979.Solve15 (branches branch_mem)
variable {i : Fin 5} {S : Finset (Fin 5)} {P I : Ideal Poly5}

variable {p : Load}

variable {U : System} {T : Finset (Ideal Poly5)}

open Koala6979.Solve15 (cut cut_le here local_upper)
variable {l' : List Poly5} {J : Ideal Poly5}

variable {G : List (Move × System)}

variable {s₀ : List Move} {steps : Ideal Poly5 → List Move} {price : Ideal Poly5 → ℚ}

variable {g₁ g₂ g₃ : Move} {kind : Ideal Poly5 → Prop}


variable {R₀ : Ramp} {j k t : ℕ}


variable {π : Pilot R₀ n} {levels : List ℕ}


variable {α β N e : ℕ} {x y q : Jets5} {t₀ : Fin 5}
variable {T₀ : Tables} {γ : K}
structure FullCap (R₀ : Ramp) (e m n d b : ℕ) (T₀ : Tables) where
  small : m < 4000
  positive : 0 < e
  four : d ≤ n
  three : b ≤ n
  step : n ≤ m
  line : b+T₀.B.flat.w ≤ n+1
  cost3 : 10001*e*T₀.B.surface.w ≤ 10000*((n+1)*(n+1-d)*(n+1-b))
  cost4 : 10001*e*e*T₀.endFee.w ≤ 10000*((m+1)*(m+1-d)*(m+1-b)*(m+1-n))
  flow : Strong R₀ e m

lemma FullCap.primary (h : FullCap R₀ e m n d b T₀)
    (hh : Deep R₀ e 1 m) (hw : Port π m W)
    (ha : OpenAt R₀ 4 d W) (hb : OpenAt R₀ 3 b W) (hp : BelowPoint W) :
    strongAt T₀.B π W := by
  obtain ⟨a,k,f,r,s,_,_,hr,hL⟩ := hw.choose hp
  have h1 := hr.first.le ha le_rfl
  have h2 := hr.second.le hb le_rfl
  have ht := h.step
  have hl := h.line
  have hm := h.small
  constructor
  · intro hv
    have he : k ≤ n := h2.trans h.three
    refine le_trans (show T₀.B.flat.w ≤ n-k+1 by omega) (hL.line hv (by unfold p7000;omega) ?_)
    intro y hy
    apply hh.square h.step hw.here (k:=k) _ (by omega)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl
    · exact R₀.rises (Nat.zero_le _) hr.head
    · exact R₀.rises hr.order hr.mid
    · exact hr.tail
  · intro hv
    apply hh.bill3 (by decide) (by have := h.positive; omega) hr h.step hw.here hL hv (by omega)
    simpa using h.cost3.trans (by gcongr)


lemma FullCap.secondary (h : FullCap R₀ e m n d b T₀)
    (hh : Deep R₀ e 1 m) (hw : Quay π m W)
    (ha : OpenAt R₀ 4 d W) (hb : OpenAt R₀ 3 b W) (hp : BelowPoint W)
    (hx : ∃ x y, Axes (liftIdeal W) x y) : T₀.endFee.w ≤ times4 π W := by
  obtain ⟨a,i,f,r,s,g,_,hr,hg,hL⟩ := hw.choose hp
  have h1 := hr.first.le ha le_rfl
  have h2 := hr.second.le hb le_rfl
  apply hh.unconditional h.flow (by decide) (by have := h.positive; omega) hr hg hw.here hL hw.dim hx h.small
  simpa using h.cost4.trans (by gcongr)

lemma FullCap.at_mark (h : FullCap R₀ e m n d b T₀)
    (hh : Deep R₀ e 1 m) (hA : A ⊆ Γ)
    (ha : OpenAt R₀ 4 d (mark M F γ)) (hb : OpenAt R₀ 3 b (mark M F γ))
    (ht : baseOf (R₀.floor m) (mark M F γ)) :
    CountsAt π m T₀ A M F γ := by
  refine ⟨⟨point_prime _ _,dim_point _ _,ht,ha.raise h.four le_rfl,
    hb.raise (h.three.trans h.step) le_rfl,h.step⟩,?_,?_⟩
  · exact fun W hw hl _ => h.primary hh hw (ha.along hl) (hb.along hl) ⟨_,_,hl⟩
  exact fun W hw hl _ => h.secondary hh hw (ha.along hl) (hb.along hl) ⟨_,_,hl⟩

theorem FullCap.count (h : FullCap R₀ e m n d b T₀) (hh : Deep R₀ e 1 m)
    (book : DirectEdition R₀ M T₀)
    (rule : IsolatedJet22JSpec7014) (hm : RangeOK M)
    (hA : A ⊆ Γ) (hs : Δ ⊆ A)
    (hf : ∀ γ ∈ Δ, baseOf (R₀.floor m) (mark M F γ))
    (ha : ∀ γ ∈ Δ, OpenAt R₀ 4 d (mark M F γ))
    (hb : ∀ γ ∈ Δ, OpenAt R₀ 3 b (mark M F γ)) :
    (Δ.card:ℚ) ≤ T₀.total := by
  obtain ⟨π⟩ := R₀.pilot n
  exact book.charge (π:=π) rule hm hA hs fun γ hγ =>
    h.at_mark hh hA (ha γ hγ) (hb γ hγ) (hf γ hγ)



end Ladder
end Rect

end
end Koala7054

end RectAbsoluteCount7054

section RectTowerBase7054

set_option maxHeartbeats 710000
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
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


namespace Tower
open Absolute
variable {r s : Jets5} {v w j₀ d : ℕ} {D : Op}


structure Layer (W : Ideal Jets5) where
  part : ℕ → Ideal Jets5
  zero : part 0 = ⊤
  down : ∀ {n m}, m ≤ n → part n ≤ part m
  mul : ∀ {n m f g}, f ∈ part n → g ∈ part m → f*g ∈ part (n+m)
  sat : ∀ {n f g}, f*g ∈ part n → g ∉ W → f ∈ part n

def start (hp : W.IsPrime) : Layer W where
  part n := if n = 0 then ⊤ else W
  zero := by simp
  down := by
    intro n m h
    split_ifs <;> first | exact le_rfl | exact le_top | omega
  mul := by
    intro n m f g hf hg
    by_cases h : n = 0
    · subst n; rw [zero_add]; exact Ideal.mul_mem_left _ _ hg
    rw [ite_eq_right h] at hf
    rw [ite_eq_right (show n+m ≠ 0 by omega)]
    exact W.mul_mem_right _ hf
  sat := by
    intro n f g hfg hg
    split_ifs at hfg ⊢
    · exact Submodule.mem_top
    exact (hp.mem_or_mem hfg).resolve_right hg

variable {I : Layer W}

def stage (I : Layer W) (D : Op) (c n : ℕ) (f : Jets5) : Prop :=
  ∀ i : ℕ, D^[i] f ∈ I.part (n-c*i)

lemma stage.mono (hf : stage I D c n f) (hm : m ≤ n) : stage I D c m f :=
  fun i => I.down (Nat.sub_le_sub_right hm _) (hf i)

lemma stage.basic (I : Layer W) (D : Op) (c : ℕ) (f : Jets5) : stage I D c 0 f := by
  intro i
  rw [Nat.zero_sub,I.zero]; exact Submodule.mem_top

lemma stage.down (h : stage I D c n f) : stage I D c (n-c) (D f) := by
  intro u
  have h' := h (u+1)
  rw [Function.iterate_succ_apply,Nat.mul_succ,add_comm (c*u),←Nat.sub_sub] at h'
  exact h'

lemma stage.mul (hf : stage I D c n f) (hq : stage I D c m q) :
    stage I D c (n+m) (f*q) := by
  intro i
  induction i generalizing n m f q with
  | zero =>
    simpa only [Function.iterate_zero_apply,mul_zero,Nat.sub_zero] using I.mul (hf 0) (hq 0)
  | succ i ih =>
    rw [Function.iterate_succ_apply,Derivation.leibniz,smul_eq_mul,smul_eq_mul,absIterAdd D,
        Nat.mul_succ]
    exact Ideal.add_mem _ (I.down (by omega) (ih hf hq.down)) (I.down (by omega) (ih hq hf.down))

def push (I : Layer W) (D : Op) (c : ℕ) : Layer W where
  part n :=
    { carrier := {f | stage I D c n f}
      zero_mem' := by intro i;rw [Function.iterate_fixed (map_zero D)];exact Ideal.zero_mem _
      add_mem' := by
        intro f g hf hg i
        rw [absIterAdd D]
        exact Ideal.add_mem _ (hf i) (hg i)
      smul_mem' := by
        intro q f hf
        rw [smul_eq_mul]
        exact (stage.mul (stage.basic _ _ _ q) (show stage I D c n f from hf)).mono (by omega) }
  zero := top_unique (fun f _ => stage.basic _ _ _ f)
  down := fun {_ _} h _ hf => stage.mono hf h
  mul := fun {_ _ _ _} hf hg => stage.mul hf hg
  sat := by
    intro n f g hfg hg i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have he : ∀ j < i, D^[j] f ∈ I.part (n-c*i) :=
        fun j hj => I.down (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hj.le) n) (ih j hj)
      have h1 := absFirst D i he g
      exact I.sat (((I.part (n-c*i)).sub_mem_iff_right (hfg i)).mp h1) hg


end Tower
end Rect

end
end Koala7054

end RectTowerBase7054

section RectTowerStep7054

set_option maxHeartbeats 710000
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
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


namespace Tower
open Absolute
variable {r s : Jets5} {v w j₀ d : ℕ} {D : Op}

variable {I : Layer W}

lemma push_iff : f ∈ (push I D c).part n ↔ stage I D c n f := Iff.rfl

lemma cancel (hp : W.IsPrime) (hc : 0 < c) (hn : n ≤ p7000)
    (hq : ∀ k, q ∈ I.part k) (hd : D q ∉ W)
    (hf : f*q ∈ (push I D c).part n) : f ∈ (push I D c).part (n-c) := by
  apply push_iff.mpr
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases he : n-c-c*i = 0
    · rw [he,I.zero];exact Submodule.mem_top
    have hl : ∀ j < i, D^[j] f ∈ I.part (n-c-c*i) :=
      fun j hj => I.down (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hj.le) (n-c)) (ih j hj)
    have hm := absTerm D i hl (hq _)
    have h := push_iff.mp hf (i+1)
    rw [Nat.mul_succ,add_comm (c*i),← Nat.sub_sub] at h
    have hv := I.sat (((I.part (n-c-c*i)).sub_mem_iff_right h).mp hm) hd
    rw [mul_comm ((i:Jets5)+1)] at hv
    have hi : i+1 < p7000 := by
      have : i+1 ≤ c*(i+1) := Nat.le_mul_of_pos_left _ hc
      rw [Nat.mul_succ] at this;omega
    rw [←Nat.cast_succ] at hv
    exact I.sat hv (small_cast5 W (Nat.succ_pos i) hi)

lemma step (hp : W.IsPrime) (hc : 0 < c) (hn : n ≤ p7000)
    (hq : ∀ k, q ∈ I.part k) (hd : D q ∉ W) :
    localLength ((push I D c).part (n-c)) W hp + localLength (I.part n) W hp ≤
      localLength ((push I D c).part n) W hp := by
  rw [length_cyclic ((push I D c).part n) _ hp q]
  apply add_le_add (length_mono hp ?_) (length_mono hp ?_)
  · intro f hf
    rw [Submodule.mem_colon_singleton,smul_eq_mul] at hf
    exact cancel hp hc hn hq hd hf
  apply sup_le
  · intro f hf
    simpa only [mul_zero,Nat.sub_zero,Function.iterate_zero_apply] using (push_iff.mp hf) 0
  rw [Ideal.span_singleton_le_iff_mem]
  exact hq n

def Paid (hp : W.IsPrime) (I : Layer W) (d a : ℕ) :=
  ∀ n : ℕ, 0 < n → n ≤ p7000 → ↑(n^d : ℕ) ≤ ↑a * localLength (I.part n) W hp

lemma ready (hp : W.IsPrime) : Paid hp (start hp) 0 1 := by
  intro n hn _
  have h : (start hp).part n = W := by simp [start,hn.ne']
  simp [h,length_vertex]


end Tower
end Rect

end
end Koala7054

end RectTowerStep7054

section RectTowerPaid7054

set_option maxHeartbeats 710000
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
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


namespace Tower
open Absolute
variable {r s : Jets5} {v w j₀ d : ℕ} {D : Op}

variable {I : Layer W}

lemma difference (n c d : ℕ) : n^(d+1) ≤ (n-c)^(d+1)+(d+1)*c*n^d := by
  induction d with
  | zero => simpa using (show n ≤ n-c+c by omega)
  | succ d ih =>
    have h : (n-c)^(d+1)*n ≤ (n-c)^(d+1)*((n-c)+c) :=
      Nat.mul_le_mul_left _ (by omega)
    have ht : (n-c)^(d+1)*c ≤ n^(d+1)*c :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.sub_le n c) _)
    rw [pow_succ n (d+1)]
    apply (Nat.mul_le_mul_right n ih).trans
    rw [add_mul]
    apply (Nat.add_le_add_right h _).trans
    rw [mul_add]
    apply (Nat.add_le_add_right (Nat.add_le_add_left ht _) _).trans
    exact le_of_eq (by ring)

lemma Paid.lift {hp : W.IsPrime} (h : Paid hp I d a) (hc : 0 < c)
    (hq : ∀ k, q ∈ I.part k) (hd : D q ∉ W) :
    Paid hp (push I D c) (d+1) ((d+1)*c*a) := by
  intro n hn hle
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h1 := step hp hc hle hq hd
    apply le_trans _ (mul_le_mul_of_nonneg_left h1 zero_le)
    rw [mul_add]
    have hv : ↑(n^(d+1) : ℕ) ≤ (↑((n-c)^(d+1) : ℕ) : ℕ∞) + ↑((d+1)*c*n^d : ℕ) := by
      rw [←Nat.cast_add];exact Nat.cast_le.mpr (difference n c d)
    apply hv.trans
    refine add_le_add ?_ ?_
    · by_cases hz : n-c = 0
      · simp [hz]
      exact ih _ (by omega : n-c < n) (by omega) (by omega)
    rw [Nat.cast_mul,Nat.cast_mul ((d+1)*c) a,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h _ hn hle) zero_le

lemma unlimited (hp : W.IsPrime) (hq : q ∈ W) (k : ℕ) : q ∈ (start hp).part k := by
  simp only [start]
  split
  · exact Submodule.mem_top
  exact hq

lemma preserve (hq : ∀ k, q ∈ I.part k) (hd : D q = 0) (c k : ℕ) :
    q ∈ (push I D c).part k := by
  apply push_iff.mpr
  intro i
  cases i with
  | zero => exact hq _
  | succ i =>
    rw [Function.iterate_succ_apply,hd,Function.iterate_fixed (map_zero D)]
    exact Ideal.zero_mem _


end Tower
end Rect

end
end Koala7054

end RectTowerPaid7054

section RectTowerUpper7054

set_option maxHeartbeats 710000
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
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


namespace Tower
open Absolute
variable {r s : Jets5} {v w j₀ d : ℕ} {D : Op}

variable {I : Layer W}

lemma part_colon (hf : f ∈ I.part l) :
    I.part (n-l) ≤ (I.part n).colon {f} := by
  intro q hq
  rw [Submodule.mem_colon_singleton,smul_eq_mul]
  exact I.down (by omega) (I.mul hq hf)

variable {J : Ideal Jets5}


def measure (hp : W.IsPrime) (I : Layer W) (J : Ideal Jets5) (n : ℕ) : ℕ∞ :=
  localLength ((I.part n) ⊔ J) W hp

lemma measure.zero (hp : W.IsPrime) : measure hp I J 0 = 0 := by
  have := hp
  rw [measure,I.zero,top_sup_eq]
  unfold localLength
  rw [Module.length_quotient,Ideal.map_top]
  simp

lemma measure.step (hp : W.IsPrime) (hf : f ∈ I.part l) (J : Ideal Jets5) (n : ℕ) :
    measure hp I J n ≤ measure hp I J (n-l) +
      measure hp I (J ⊔ Ideal.span {f}) n := by
  unfold measure
  rw [length_cyclic _ _ hp f,sup_assoc]
  apply add_le_add_left
  apply length_mono
  refine sup_le ?_ ?_
  · intro q hq
    exact Submodule.mem_colon_singleton.mpr (Ideal.mem_sup_left
      (Submodule.mem_colon_singleton.mp ((part_colon hf) hq)))
  · exact le_sup_right.trans Ideal.le_colon

lemma one_upper (hp : W.IsPrime) (J : Ideal Jets5)
    (hf : f ∈ I.part l) (hl : 0 < l) (n : ℕ) :
    ↑l * measure hp I J n ≤
      ↑(n+l) * localLength (J ⊔ Ideal.span {f}) W hp := by
  have hb (x : ℕ) : 1 * measure hp I (J ⊔ Ideal.span {f}) x ≤
      ↑((x+0)^0 : ℕ) * localLength (J ⊔ Ideal.span {f}) W hp := by
    simp only [pow_zero,Nat.cast_one,one_mul,measure]
    exact length_mono hp le_sup_right
  simpa using integrate (measure.zero _) hl (measure.step hp hf J)
    (p:=0) _ _ (fun x => leap₁ x _) hb n

lemma two_upper (hp : W.IsPrime) (J : Ideal Jets5)
    (hf : f ∈ I.part l) (hl : 0 < l)
    (hq : q ∈ I.part m) (hm : 0 < m) (n : ℕ) :
    ↑(2*l*m) * measure hp I J n ≤
      ↑((n+m+l)^2) * localLength (J ⊔ Ideal.span {f} ⊔ Ideal.span {q}) W hp := by
  have hb (x : ℕ) : ↑m * measure hp I (J ⊔ Ideal.span {f}) x ≤
      ↑((x+m)^1) * localLength (J ⊔ Ideal.span {f} ⊔ Ideal.span {q}) W hp := by
    rw [pow_one]
    exact one_upper hp _ hq hm _
  simpa only [Nat.cast_mul] using integrate (measure.zero _) hl (measure.step hp hf J)
    (p:=1) _ _ (fun x => leap₂ x _) hb n

lemma three_upper (hp : W.IsPrime) (J : Ideal Jets5) {r : Jets5} {d : ℕ}
    (hf : f ∈ I.part l) (hl : 0 < l)
    (hq : q ∈ I.part m) (hm : 0 < m)
    (hr : r ∈ I.part d) (hd : 0 < d) (n : ℕ) :
    ↑(6*l*m*d) * measure hp I J n ≤
      ↑((n+d+m+l)^3) * localLength (J ⊔ Ideal.span {f} ⊔ Ideal.span {q} ⊔ Ideal.span {r}) W hp := by
  have hb := two_upper hp (J ⊔ Ideal.span {f}) hq hm hr hd
  simp_rw [Nat.add_assoc] at hb
  have h := integrate (measure.zero _) hl (measure.step hp hf J)
    (p:=2) _ _ (fun x => leap₃ x _) hb n
  rw [←Nat.cast_mul,show (2+1)*l*(2*m*d)=6*l*m*d by ring,←Nat.add_assoc n d m] at h
  exact h



end Tower
end Rect

end
end Koala7054

end RectTowerUpper7054

section RectTowerFive7054

set_option maxHeartbeats 710000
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
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


namespace Tower
open Absolute
variable {r s : Jets5} {v w j₀ d : ℕ} {D : Op}

variable {I : Layer W}

lemma four_upper (hp : W.IsPrime) (J : Ideal Jets5) {g : Jets5} {e : ℕ}
    (hf : f ∈ I.part l) (hl : 0 < l)
    (hq : q ∈ I.part m) (hm : 0 < m)
    (hr : r ∈ I.part d) (hd : 0 < d)
    (hg : g ∈ I.part e) (he : 0 < e) (n : ℕ) :
    ↑(24*l*m*d*e) * measure hp I J n ≤
      ↑((n+e+d+m+l)^4) * localLength
        (J ⊔ Ideal.span {f} ⊔ Ideal.span {q} ⊔ Ideal.span {r} ⊔ Ideal.span {g}) W hp := by
  have hb := three_upper hp (J ⊔ Ideal.span {f}) hq hm hr hd hg he
  simp_rw [Nat.add_assoc] at hb
  have h := integrate (measure.zero _) hl (measure.step hp hf J)
    (p:=3) _ _ (fun x => Absolute.leap₄ x _) hb n
  rw [←Nat.cast_mul,show (3+1)*l*(6*m*d*e)=24*l*m*d*e by ring] at h
  simpa only [Nat.add_assoc] using h

lemma leap₅ (x y : ℕ) : x^(4+1)+(4+1)*y*x^4 ≤ (x+y)^(4+1) := by
  rw [show (x+y)^(4+1) = x^(4+1)+(4+1)*y*x^4 + (10*x^3*y^2+10*x^2*y^3+5*x*y^4+y^5) by ring]
  exact Nat.le_add_right _ _

lemma five_upper (hp : W.IsPrime) {g : Jets5} {e : ℕ}
    (hf : f ∈ I.part l) (hl : 0 < l)
    (hq : q ∈ I.part m) (hm : 0 < m)
    (hr : r ∈ I.part d) (hd : 0 < d)
    (hg : g ∈ I.part e) (he : 0 < e)
    (hs : s ∈ I.part a) (ha : 0 < a) (n : ℕ) :
    ↑(120*l*m*d*e*a) * localLength (I.part n) W hp ≤
      ↑((n+a+e+d+m+l)^5 : ℕ) * localLength (Ideal.span {f,q,r,g,s}) W hp := by
  have hb := four_upper hp (⊥ ⊔ Ideal.span {f}) hq hm hr hd hg he hs ha
  simp_rw [Nat.add_assoc] at hb
  have h := integrate (measure.zero _) hl (measure.step hp hf ⊥)
    (p:=4) _ _ (fun x => leap₅ x _) hb n
  have heq : Ideal.span {f} ⊔ Ideal.span {q} ⊔ Ideal.span {r} ⊔ Ideal.span {g} ⊔ Ideal.span {s} =
      Ideal.span {f,q,r,g,s} := by
    rw [←Ideal.span_union,←Ideal.span_union,←Ideal.span_union,←Ideal.span_union]
    congr 1
    ext x;simp;tauto
  rw [←Nat.cast_mul,show (4+1)*l*(24*m*d*e*a)=120*l*m*d*e*a by ring,
    measure,sup_bot_eq,bot_sup_eq,heq] at h
  simpa only [Nat.add_assoc] using h


end Tower
end Rect

end
end Koala7054

end RectTowerFive7054

section RectTowerCompare7054

set_option maxHeartbeats 710000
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
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


namespace Tower
open Absolute
variable {r s : Jets5} {v w j₀ d : ℕ} {D : Op}

variable {I : Layer W}
variable {e : ℕ}
lemma corr3 (hn : d+m+l ≤ 16000)
    {w : ℕ} (ha : 0 < a) (he : 0 < e) (hw : 10001*a*e*e*w ≤ 10000*(l*m*d)) (hp : 0 < w) :
    (6*a*e*e)*(p7000+d+m+l)^3*(w-1) < p7000^3*(6*l*m*d) := by
  have h1 : p7000+d+m+l ≤ p7000+16000 := by omega
  have h2 : (p7000+d+m+l)^3 * 10000 ≤ p7000^3 * 10001 :=
    (Nat.mul_le_mul_right 10000 (Nat.pow_le_pow_left h1 3)).trans (by decide +kernel)
  apply Nat.lt_of_mul_lt_mul_right (a := 10000)
  calc
    _ = 6*((p7000+d+m+l)^3*10000)*(a*e*e*(w-1)) := by ring
    _ ≤ 6*(p7000^3*10001)*(a*e*e*(w-1)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
    _ = 6*p7000^3*(10001*a*e*e*(w-1)) := by ring
    _ < 6*p7000^3*(10001*a*e*e*w) := by
      apply Nat.mul_lt_mul_of_pos_left _ (by decide)
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ ≤ 6*p7000^3*(10000*(l*m*d)) := Nat.mul_le_mul_left _ hw
    _ = _ := by ring

lemma corr5 (hn : a+v+d+m+l ≤ 20000)
    {w : ℕ} (ha : 0 < a) (he : 0 < e) (hw : 10001*a*e*e*e*w ≤ 10000*(l*m*d*v)) (hp : 0 < w) :
    (120*a*a*e*e*e)*(p7000+a+v+d+m+l)^5*(w-1) < p7000^5*(120*l*m*d*v*a) := by
  have h1 : p7000+a+v+d+m+l ≤ p7000+20000 := by omega
  have h2 : (p7000+a+v+d+m+l)^5 * 10000 ≤ p7000^5 * 10001 :=
    (Nat.mul_le_mul_right 10000 (Nat.pow_le_pow_left h1 5)).trans (by decide +kernel)
  apply Nat.lt_of_mul_lt_mul_right (a := 10000)
  calc
    _ = (120*a)*((p7000+a+v+d+m+l)^5*10000)*(a*e*e*e*(w-1)) := by ring
    _ ≤ (120*a)*(p7000^5*10001)*(a*e*e*e*(w-1)) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
    _ = (120*a)*p7000^5*(10001*a*e*e*e*(w-1)) := by ring
    _ < (120*a)*p7000^5*(10001*a*e*e*e*w) := by
      apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    _ ≤ (120*a)*p7000^5*(10000*(l*m*d*v)) := Nat.mul_le_mul_left _ hw
    _ = _ := by ring


lemma Paid.fee3 {hp : W.IsPrime} (h : Paid hp I 3 (6*a*e*e)) (ha : 0 < a) (he : 0 < e)
    (hf : f ∈ I.part l) (hl : 0 < l)
    (hq : q ∈ I.part m) (hm : 0 < m)
    (hr : r ∈ I.part d) (hd : 0 < d) (hn : d+m+l ≤ 16000)
    (hw : 10001*a*e*e*w ≤ 10000*(l*m*d)) (hz : 0 < w) :
    (w : ℕ∞) ≤ localLength (Ideal.span {f,q,r}) W hp := by
  have hu := three_upper hp ⊥ hf hl hq hm hr hd p7000
  have heq : Ideal.span {f} ⊔ Ideal.span {q} ⊔ Ideal.span {r} = Ideal.span {f,q,r} := by
    rw [←Ideal.span_union,←Ideal.span_union];congr 1;ext x;simp;tauto
  rw [measure,sup_bot_eq,bot_sup_eq,heq] at hu
  exact length_compare (h _ (by decide) le_rfl) hu (corr3 hn ha he hw hz)

lemma Paid.fee5 {hp : W.IsPrime} (h : Paid hp I 5 (120*a*a*e*e*e)) (ha : 0 < a) (he : 0 < e)
    {g : Jets5}
    (hf : f ∈ I.part l) (hl : 0 < l)
    (hq : q ∈ I.part m) (hm : 0 < m)
    (hr : r ∈ I.part d) (hd : 0 < d)
    (hg : g ∈ I.part v) (hv : 0 < v)
    (hs : s ∈ I.part a) (hn : a+v+d+m+l ≤ 20000)
    (hw : 10001*a*e*e*e*w ≤ 10000*(l*m*d*v)) (hz : 0 < w) :
    (w : ℕ∞) ≤ localLength (Ideal.span {f,q,r,g,s}) W hp :=
  length_compare (h _ (by decide) le_rfl) (five_upper hp hf hl hq hm hr hd hg hv hs ha p7000)
    (corr5 hn ha he hw hz)


end Tower
end Rect

end
end Koala7054

end RectTowerCompare7054

section RectTowerFour7054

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
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


namespace Tower
open Absolute
variable {r s : Jets5} {v w j₀ d : ℕ} {D : Op}

variable {I : Layer W}
namespace Four
open K1_14 (L)
abbrev QuadL := MvPolynomial (Fin 4) L

lemma exponents {r : QuadL} (h : ∀ i, pderiv i r = 0)
    {d : Fin 4 →₀ ℕ} (hd : d ∈ r.support) : ∃ s : Fin 4 →₀ ℕ, p7000 • s = d := by
  let _ := charL
  refine ⟨Finsupp.equivFunOnFinite.symm (fun i => d i / p7000),?_⟩
  ext i
  have he : p7000 ∣ d i := by
    by_cases hi : d i = 0
    · simp [hi]
    let u := d - Finsupp.single i 1
    have hu : u + Finsupp.single i 1 = d := by
      ext j
      by_cases he : j = i
      · subst j;simp only [u,Finsupp.add_apply,Finsupp.tsub_apply,Finsupp.single_eq_same];omega
      simp [u,Ne.symm he]
    have hs : u i + 1 = d i := by
      simp only [u,Finsupp.tsub_apply,Finsupp.single_eq_same];omega
    have hz := coeff_pderiv (i:=i) r u
    rw [hu,← Nat.cast_succ,Nat.succ_eq_add_one,hs,h,AddMonoidAlgebra.coeff_zero] at hz
    exact (CharP.cast_eq_zero_iff L p7000 (d i)).mp
      ((mul_eq_zero.mp hz.symm).resolve_left (mem_support_iff.mp hd))
  rw [Finsupp.smul_apply,smul_eq_mul]
  exact Nat.mul_div_cancel' he

lemma radical {r : QuadL} (h : ∀ i, pderiv i r = 0) : ∃ z : QuadL, z^p7000 = r := by
  let _ := charL
  have hp : Fact p7000.Prime := by unfold p7000;infer_instance
  have he (d : Fin 4 →₀ ℕ) (hd : d ∈ r.support) :
      ∃ z : QuadL, z^p7000 = monomial d (r.coeff d) := by
    obtain ⟨s,hs⟩ := exponents h hd
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (r.coeff d) hp.out.pos
    exact ⟨monomial s a,by rw [monomial_pow,ha,hs]⟩
  choose! z hz using he
  refine ⟨∑ d ∈ r.support, z d,?_⟩
  rw [sum_pow_char]
  exact (sum_congr rfl hz).trans (as_sum _).symm

lemma degree_pow (r : QuadL) (hr : r ≠ 0) (n : ℕ) :
    (r^n).totalDegree = n * r.totalDegree := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,totalDegree_mul_of_isDomain (pow_ne_zero _ hr) hr,ih,Nat.succ_mul]



lemma minimal {I : Ideal QuadL} (hp : I.IsPrime) {r : QuadL} (hr : r ≠ 0) (hi : r ∈ I) :
    ∃ z ∈ I, ∃ i : Fin 4, pderiv i z ∉ I := by
  induction r using WellFounded.induction (_root_.measure (fun u : QuadL => u.totalDegree)).wf with
  | h r ih =>
    have ht : 0 < r.totalDegree := by
      by_contra! hh
      have hq := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hh)
      have h : r.coeff 0 ≠ 0 := fun hz => hr (hq.trans (by rw [hz,map_zero]))
      have he : IsUnit r := hq.symm ▸ ((isUnit_iff_ne_zero.mpr h).map MvPolynomial.C)
      exact hp.ne_top (Ideal.eq_top_of_isUnit_mem I hi he)
    by_cases hv : ∀ i, pderiv i r = 0
    · obtain ⟨s,hs⟩ := radical hv
      have hne : s ≠ 0 := fun hz => hr (hs.symm.trans (by rw [hz,zero_pow (by decide : p7000 ≠ 0)]))
      have hlt : s.totalDegree < r.totalDegree := by
        have hz := degree_pow s hne p7000
        rw [hs] at hz
        have hp : p7000 = 2130706433 := rfl
        rw [hp] at hz;omega
      exact ih s hlt hne (hp.mem_of_pow_mem p7000 (hs.symm ▸ hi))
    push Not at hv
    obtain ⟨i,he⟩ := hv
    by_cases h : pderiv i r ∈ I
    · have hle : (pderiv i r).totalDegree ≤ r.totalDegree - 1 := by
        simpa only [weightedTotalDegree_one,Pi.one_apply] using
          weightedTotalDegree_pderiv_le_sub (1 : Fin 4 → ℕ) i r
      exact ih _ (hle.trans_lt (Nat.sub_lt ht (by decide))) he h
    exact ⟨r,hi,i,h⟩

lemma drop4 (hp : W.IsPrime) (hw : (affineHilbertPolynomial W).natDegree ≤ 2)
    (z : Fin 4 → (Jets5 ⧸ W)) : ¬ AlgebraicIndependent L z := by
  have : IsDomain (Jets5 ⧸ W) := Ideal.Quotient.isDomain _
  intro hi
  have h := hi.cardinalMk_le_trdeg
  rw [← trdeg_add_eq L BaseField,trdegL,Ladder.trdeg hp,Cardinal.mk_fin] at h
  have h' : (4 : Cardinal) ≤ 1 + (2 : Cardinal) := h.trans (by exact add_le_add le_rfl (by exact_mod_cast hw))
  norm_num at h'



variable {z : Fin 4 → Jets5}

lemma constant (hd : allowed D) (hz : ∀ j, D (z j) = 0) (r : QuadL) :
    D (aeval z r) = 0 := by
  induction r using MvPolynomial.induction_on with
  | C a => rw [aeval_C,kills _ hd]
  | add f g hf hg => rw [map_add,map_add,hf,hg,add_zero]
  | mul_X f i hf => rw [map_mul,aeval_X,Derivation.leibniz,hf,hz,smul_zero,smul_zero,add_zero]

lemma deriv (hd : allowed D) (i : Fin 4) (hz : ∀ j, D (z j) = if i = j then 1 else 0)
    (r : QuadL) : D (aeval z r) = aeval z (pderiv i r) := by
  induction r using MvPolynomial.induction_on with
  | C a => rw [aeval_C,kills _ hd,pderiv_C,map_zero]
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | mul_X f j hf =>
    rw [map_mul,aeval_X,Derivation.leibniz,hf,hz,Derivation.leibniz]
    simp only [smul_eq_mul,map_add,map_mul,aeval_X,pderiv_X,Pi.single_apply]
    by_cases h : i = j <;> simp [h,Ne.symm]

lemma free (hp : W.IsPrime) (hw : (affineHilbertPolynomial W).natDegree ≤ 2)
    (z : Fin 4 → Jets5) : ∃ r : QuadL, aeval z r ∈ W ∧ ∃ i : Fin 4, aeval z (pderiv i r) ∉ W := by
  let φ := (Ideal.Quotient.mkₐ L W).comp (aeval (R:=L) z)
  have he : φ = aeval (fun i => Ideal.Quotient.mk W (z i)) := by
    ext i; simp [φ]
  have hn := drop4 hp hw (fun i => Ideal.Quotient.mk W (z i))
  rw [algebraicIndependent_iff,←he] at hn
  push Not at hn
  obtain ⟨r,hr,hne⟩ := hn
  have ht : aeval z r ∈ W := Ideal.Quotient.eq_zero_iff_mem.mp hr
  exact minimal (Ideal.comap_isPrime (aeval (R:=L) z).toRingHom W) hne ht



end Four

end Tower
end Rect

end
end Koala7054

end RectTowerFour7054

section RectTowerRank7054

set_option maxHeartbeats 750000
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
variable {W : Ideal Jets5} {x y : Jets5} {i j : ℕ}


variable {t : Fin 5} {a b c n l k m : ℕ} {f q : Jets5}


namespace Tower
open Absolute
variable {r s : Jets5} {v w j₀ d : ℕ} {D : Op}

variable {I : Layer W}
namespace Four
lemma first (hp : W.IsPrime) (hw : (affineHilbertPolynomial W).natDegree ≤ 2) :
    ∃ t : Fin 5, t.val < 4 ∧ ∃ q ∈ W, basic 4 q = 0 ∧ basic t q ∉ W := by
  let z : Fin 4 → Jets5 := fun i => MvPolynomial.X (Fin.castLE (by decide : 4 ≤ 5) i)
  obtain ⟨r,hr,i,hi⟩ := free hp hw z
  let t : Fin 5 := Fin.castLE (by decide : 4 ≤ 5) i
  have ht : ∀ j, basic t (z j) = if i = j then 1 else 0 := by
    intro j; simp [z,t,basic_X]
  have empty (k : Fin 5) (hk : 4 ≤ k.val) : pderiv k (aeval z r) = 0 := by
    apply Four.constant (D:=basic k) (.inr ⟨_,rfl⟩)
    intro j
    have he : k ≠ Fin.castLE (by decide : 4 ≤ 5) j := by intro h;rw [h] at hk;exact not_le_of_gt j.isLt hk
    simp [z,basic_X,he]
  refine ⟨t,i.isLt,_,hr,empty 4 (by decide),?_⟩
  rw [deriv (.inr ⟨_,rfl⟩) i ht]
  exact hi

lemma second (hp : W.IsPrime) (hw : (affineHilbertPolynomial W).natDegree ≤ 2) (ht : t.val < 4) :
    ∃ D, allowed D ∧ ∃ q ∈ W, basic 4 q = 0 ∧ basic t q = 0 ∧ D q ∉ W := by
  let b : Fin 4 := ⟨t.val,ht⟩
  let a : Fin 3 → Fin 5 := fun i => (b.succAbove i).castSucc
  have hin : Function.Injective a := fun _ _ h => Fin.succAbove_right_injective (Fin.castSucc_injective 4 h)
  have ht' (i) : t ≠ a i := by
    have : b.castSucc ≠ (b.succAbove i).castSucc :=
      fun h => Fin.succAbove_ne b i (Fin.castSucc_injective 4 h.symm)
    exact this
  let z : Fin 4 → Jets5 := Fin.cons time fun i => MvPolynomial.X (a i)
  let D : Fin 4 → Op := Fin.cons changeX fun i => basic (a i)
  obtain ⟨r,hr,i,hi⟩ := free hp hw z
  have ho : allowed (D i) := by
    induction i using Fin.cases with
    | zero => exact .inl rfl
    | succ k => simpa [D] using (show allowed (basic (a k)) from .inr ⟨_,rfl⟩)
  have he (k : Fin 5) (h₀ : ∀ j, k ≠ a j) : pderiv k (aeval z r) = 0 := by
    apply Four.constant (D:=basic k) (.inr ⟨_,rfl⟩)
    intro j
    induction j using Fin.cases <;> simp [z,basic_X,basic_time,h₀]
  have hD : ∀ j, D i (z j) = if i = j then 1 else 0 := by
    intro j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp [D,z,basic_X,basic_time,time_time,hin.eq_iff,changeX_apply (MvPolynomial.X _),pderivX_X]
    exact Ne.symm (Fin.succ_ne_zero _)
  refine ⟨D i,ho,_,hr,he 4 (fun j => (Fin.castSucc_ne_last (b.succAbove j)).symm),he t ht',?_⟩
  rw [deriv ho _ hD]
  exact hi

end Four


end Tower
end Rect

end
end Koala7054

end RectTowerRank7054
