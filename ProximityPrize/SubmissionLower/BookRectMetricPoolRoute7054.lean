import ProximityPrize.SubmissionLower.BookRectMetricBook7054

set_option autoImplicit false
set_option Elab.async false

section RectMetricPoolRoute7054

set_option maxHeartbeats 870000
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

namespace Ladder
local instance : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

variable {S : Ledger} {R₁ : Ramp}

variable {U : Pool} {ρ : Pilot (U.atV W) n}


open Koala6979.Solve15 (branches branch_mem cut cut_le here local_upper)
variable {G : List (Move × System)} {levels : List ℕ} {l' : List Poly5}

namespace Pool

def localPilot (U : Pool) (W : Ideal Poly5) (n : ℕ) : Pilot (U.atV W) n :=
  Classical.choice ((U.atV W).pilot n)

def act (U : Pool) : Move := fun W => (U.localPilot W 0).move W

lemma fits {i' : Fin 5} (hs : ∀ V, rows (U.atV V) D i') : moveFits D U.act i' :=
  fun V => hs V _ _ ((U.localPilot V 0).mem V)

def level (U : Pool) (W : Ideal Poly5) (d j : ℕ) :=
  ∀ V, V.IsPrime → V ≤ W → d5 V = d → ¬U.finish j V ∧ U.finish j W

def path (U : Pool) (W : Ideal Poly5) : List ℕ → Prop
  | [] => True
  | j::ls => U.level W (d5 W + ls.length + 1) j ∧ U.path W ls

def series (U : Pool) (W : Ideal Poly5) (levels : List ℕ) :=
  levels.map fun j => (U.act,restrictTo W ((U.atV W).floor j))

lemma series.based (U : Pool) (W : Ideal Poly5) (levels : List ℕ) :
    Ladder.based (U.series W levels) W := by
  intro z hz
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
  exact fun _ h => h.2

lemma path.route (h : U.path W levels) (hp : W.IsPrime) (hv : V.IsPrime) (hl : V ≤ W)
    (hd : d5 V = d5 W + levels.length) : Route W (U.series W levels) V := by
  induction levels generalizing V with
  | nil =>
    refine ⟨hp,le_antisymm hl ?_⟩
    by_contra hn
    have := strict_dim hv hp (lt_of_le_not_ge hl hn)
    simp at hd
    omega
  | cons j t ih =>
    rw [path] at h
    rw [List.length_cons,←Nat.add_assoc] at hd
    obtain ⟨ho,he⟩ := h.1 V hv hl hd
    have hn : U.act V ∉ V := (U.localPilot V 0).off V ⟨j,ho⟩
    have hf : U.act V ∈ (U.atV W).floor j := U.grow hl _ ((U.localPilot V 0).early ho)
    refine ⟨hv,hp,hl,⟨hf,he _ hf⟩,hn,?_⟩
    intro U₀ hw
    obtain ⟨hw,hx⟩ := branch_mem.mp hw
    have := next_dim hv hn hw
    exact ih h.2 hw.isPrime hx (by omega)

end Pool

end Ladder
end Rect

end
end Koala7054

end RectMetricPoolRoute7054

section RectMetricPoolPath7054

set_option maxHeartbeats 870000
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

namespace Ladder
local instance : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

variable {S : Ledger} {R₁ : Ramp}

variable {U : Pool} {ρ : Pilot (U.atV W) n}


open Koala6979.Solve15 (branches branch_mem cut cut_le here local_upper)
variable {G : List (Move × System)} {levels : List ℕ} {l' : List Poly5}

namespace Pool

lemma path.pass (h : U.path W levels) (hp : W.IsPrime) (hd : d5 W + levels.length = 5) :
    Pass W ((U.series W levels).map Prod.fst) ⊥ :=
  (h.route hp (show (⊥:Ideal Poly5).IsPrime by infer_instance) bot_le
    (ambient_dim.trans hd.symm)).pass (series.based U W levels)

lemma path.take (h : U.path W levels) (hp : W.IsPrime)
    (hd : d5 W + levels.length = 5) (hb : BelowPoint W) :
    ∃ l, picked l (U.series W levels) ∧ Warrants W l (visit W ((U.series W levels).map Prod.fst) ⊥) := by
  have hr := h.route hp (show (⊥:Ideal Poly5).IsPrime by infer_instance) bot_le
    (ambient_dim.trans hd.symm)
  obtain ⟨l,hl,hm⟩ := uniform_choice (series.based U W levels) (T:={⊥}) (by simpa using hr)
  obtain ⟨he,hh⟩ := hm _ (mem_singleton_self _)
  exact ⟨l,hl,he,hh,hb⟩

lemma uncons (h : picked l' (U.series W (j::levels))) :
    ∃ f t, l' = f::t ∧ f ∈ (U.atV W).floor j ∧ picked t (U.series W levels) := by
  cases h with
  | cons hx ht => exact ⟨_,_,rfl,hx.1,ht⟩

lemma empty (h : picked l' (U.series W [])) : l' = [] := by cases h; rfl

lemma finish.weaken (h : U.finish k W) (hj : j ≤ k) : U.finish j W :=
  base_weaken h hj

def noStop (U : Pool) (W : Ideal Poly5) (d j : ℕ) :=
  ∀ V, V.IsPrime → V ≤ W → d5 V = d → ¬U.finish j V

lemma noStop.level (hh : U.noStop W d j) (h : U.finish k W) (hj : j ≤ k) :
    U.level W d j := fun V hv hl hd => ⟨hh V hv hl hd,h.weaken hj⟩

lemma noStop.start (U : Pool) (W : Ideal Poly5) : U.noStop W 5 0 :=
  fun V hv _ hd hb => by have := Ramp.cap_bot hb hv;omega

lemma noStop.good (ha : ∀ V, V ≤ W → Good (U.atV V) d b V) :
    U.noStop W 4 d ∧ U.noStop W 3 b :=
  ⟨fun V hv hl hd => (ha V hl).1 V hv le_rfl hd.ge,
    fun V hv hl hd => (ha V hl).2 V hv le_rfl hd.ge⟩

structure Inputs (R₀ : Ramp) (a b : ℕ) (f r s : Poly5) : Prop where
  head : f ∈ R₀.floor 0
  mid : r ∈ R₀.floor a
  tail : s ∈ R₀.floor b

end Pool

end Ladder
end Rect

end
end Koala7054

end RectMetricPoolPath7054

section RectMetricPoolTriple7054

set_option maxHeartbeats 1180000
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
local instance : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}
open Absolute Tower
variable {g p₀ q₀ : Poly5} {γ : K}

lemma Deep.bill3Fixed {q₀ : ℕ} (h : Deep R₀ e q₀ m) (hq : 0 < q₀) (hqe : q₀ ≤ e)
    (h₀ : Pool.Inputs R₀ a b f r s) (hn : n ≤ m)
    (hb : baseOf (R₀.floor n) W) (hL : Warrants W [f,r,s] l)
    (hw : transverse3 W) (hmax : n < 4000)
    (hpay : 10001*q₀*q₀*e*j ≤ 10000*((n+1)*(n+1-a)*(n+1-b))) : j ≤ l := by
  obtain ⟨⟨x,y,hxy⟩,t,_,p,ht⟩ := hw
  have he : 0 < e := by omega
  exact hL.dense hxy ht hq he (h.full hqe hn hb h₀.head t) (h.full hqe hn hb h₀.mid t)
    (h.full hqe hn hb h₀.tail t) (by omega) hpay



lemma Deep.flatFixed {q₀ : ℕ} (h : Deep R₀ e q₀ m) (hy : Strong R₀ e m) (hq : 0 < q₀) (hqe : q₀ ≤ e)
    (h₀ : Pool.Inputs R₀ a b f r s) (hn : n ≤ m)
    (hb : baseOf (R₀.floor n) W) (hL : Warrants W [f,r,s] l)
    (hv : movingAt (liftIdeal W) 4) (hw : d5 W = 2) (hmax : n < 4000)
    (hpay : 10001*q₀*e*e*j ≤ 10000*((n+1)*(n+1-a)*(n+1-b))) : j ≤ l := by
  by_cases hj : 0 < j
  swap
  · omega
  have he : 0 < e := by omega
  have hp := hL.path.stop
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  obtain ⟨z,hz,hD⟩ := hv
  obtain ⟨u,hu,v,hv,he₁,h₂⟩ := Tower.Four.first hP hw.le
  obtain ⟨D,hD',q,hq',hqv,hqu,hqD⟩ := Tower.Four.second hP hw.le hu
  have h₁ : Paid hP (Ladder.seed hP q₀) 1 (1*q₀*1) :=
    (Tower.ready hP).lift hq (unlimited hP hz) (show basic 4 z ∉ liftIdeal W from hD)
  have hv' := h₁.lift he (preserve (unlimited hP hv) he₁ q₀) h₂
  have hq'' := hv'.lift he (preserve (preserve (unlimited hP hq') hqv q₀) hqu e) hqD
  rw [show (1+1+1)*e*((1+1)*e*(1*q₀*1))=6*q₀*e*e by ring] at hq''
  have ht : At (W:=W) (push (push (Ladder.seed hP q₀) (basic u) e) D e) R₀ n :=
    At.push (W:=W) (D:=D) (At.push (h.seed hP hn hb) hy hn (D:=basic u) (.inr ⟨_,rfl⟩)) hy hn hD'
  have hpos : 0 < 10000*((n+1)*(n+1-a)*(n+1-b)) :=
    (show 0 < 10001*q₀*e*e*j by positivity).trans_le hpay
  have ha : 0 < n+1-a := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  have hbb : 0 < n+1-b := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  apply hL.length hp
  rw [of_three,trio_span,pack_length _ hp,liftIdeal,Ideal.map_span,Set.image_insert_eq,
    Set.image_insert_eq,Set.image_singleton]
  exact hq''.fee3 hq he (ht h₀.head (by omega)) (Nat.succ_pos n)
    (ht h₀.mid (by omega)) ha (ht h₀.tail (by omega)) hbb (by omega) hpay hj



lemma Deep.columnFixed {q₀ : ℕ} (h : Deep R₀ e q₀ m) (hy : Strong R₀ e m) (hq : 0 < q₀) (hqe : q₀ ≤ e)
    (h₀ : Pool.Inputs R₀ a b f r s) (hn : n ≤ m)
    (hb : baseOf (R₀.floor n) W) (hL : Warrants W [f,r,s] l)
    (hv : movingAt (liftIdeal W) 3) (hw : d5 W = 2) (hmax : n < 4000)
    (hpay : 10001*q₀*e*e*j ≤ 10000*((n+1)*(n+1-a)*(n+1-b))) : j ≤ l := by
  by_cases hj : 0 < j
  swap
  · omega
  have he : 0 < e := by omega
  have hp := hL.path.stop
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  obtain ⟨z,hz,hD⟩ := hv
  obtain ⟨u,⟨v,hv,he₁,h₂⟩,D,hD',q,hq',hqv,hqu,hqD⟩ := Tower.Four.others hP hw.le 3
  have h₁ : Paid hP (Ladder.labelStart hP q₀) 1 (1*q₀*1) :=
    (Tower.ready hP).lift hq (unlimited hP hz) (show basic 3 z ∉ liftIdeal W from hD)
  have hv' := h₁.lift he (preserve (unlimited hP hv) he₁ q₀) h₂
  have hq'' := hv'.lift he (preserve (preserve (unlimited hP hq') hqv q₀) hqu e) hqD
  rw [show (1+1+1)*e*((1+1)*e*(1*q₀*1))=6*q₀*e*e by ring] at hq''
  have ht : At (W:=W) (push (push (Ladder.labelStart hP q₀) (basic u) e) D e) R₀ n :=
    At.push (W:=W) (D:=D) (At.push (h.labelStart hP hn hb) hy hn (D:=basic u) (.inr ⟨_,rfl⟩)) hy hn hD'
  have hpos : 0 < 10000*((n+1)*(n+1-a)*(n+1-b)) :=
    (show 0 < 10001*q₀*e*e*j by positivity).trans_le hpay
  have ha : 0 < n+1-a := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  have hbb : 0 < n+1-b := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  apply hL.length hp
  rw [of_three,trio_span,pack_length _ hp,liftIdeal,Ideal.map_span,Set.image_insert_eq,
    Set.image_insert_eq,Set.image_singleton]
  exact hq''.fee3 hq he (ht h₀.head (by omega)) (Nat.succ_pos n)
    (ht h₀.mid (by omega)) ha (ht h₀.tail (by omega)) hbb (by omega) hpay hj





end Ladder
end Rect

end
end Koala7054

end RectMetricPoolTriple7054

section RectMetricPoolFinal7054

set_option maxHeartbeats 1180000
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
local instance : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}
open Absolute Tower
variable {g p₀ q₀ : Poly5} {γ : K}

lemma Strong.broadFixed (hy : Strong R₀ e m) (he : 0 < e)
    (h₀ : Pool.Inputs R₀ a b f r s) (hg : g ∈ R₀.floor n)
    (hb : baseOf (R₀.floor m) W) (hL : Warrants W [f,r,s,g] l)
    (hd : d5 W = 1) (hmax : m < 4000)
    (hpay : 10001*e*e*e*e*j ≤ 10000*((m+1)*(m+1-a)*(m+1-b)*(m+1-n))) : j ≤ l := by
  by_cases hj : 0 < j
  swap
  · omega
  have hp := hL.path.stop
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  obtain ⟨I,hI,ht⟩ := plain_four hP hd hb hy he
  have hpos : 0 < 10000*((m+1)*(m+1-a)*(m+1-b)*(m+1-n)) :=
    (show 0 < 10001*e*e*e*e*j by positivity).trans_le hpay
  have ha : 0 < m+1-a := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  have hbb : 0 < m+1-b := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  have hn : 0 < m+1-n := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  apply hL.length hp
  have ht4 : Ideal.ofList [f,r,s,g] = Ideal.span {f,r,s,g} := by
    rw [of_four,Rect.quad,trio_span,←Ideal.span_union]
    congr 1;ext z;simp;tauto
  rw [ht4,pack_length _ hp,liftIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_insert_eq,
    Set.image_insert_eq,Set.image_singleton]
  exact hI.fee4 he (ht h₀.head (by omega)) (Nat.succ_pos m)
    (ht h₀.mid (by omega)) ha (ht h₀.tail (by omega)) hbb (ht hg (by omega)) hn
    (by omega) hpay hj



lemma Deep.unconditionalFixed {q₁ : ℕ} (h : Deep R₀ e q₁ m) (y₀ : Strong R₀ e m) (hq₁ : 0 < q₁) (hqe : q₁ ≤ e)
    (h₀ : Pool.Inputs R₀ a b f r s) (hv : g ∈ R₀.floor n)
    (hb : baseOf (R₀.floor m) W) (hL : Warrants W [f,r,s,g] l)
    (hw : d5 W = 1) (hx : ∃ x y, Axes (liftIdeal W) x y) (hmax : m < 4000)
    (hpay : 10001*q₁*q₁*e*e*j ≤ 10000*((m+1)*(m+1-a)*(m+1-b)*(m+1-n))) : j ≤ l := by
  obtain ⟨x,y,hxy⟩ := hx
  obtain ⟨t,hti,p,ht⟩ := Absolute.first hxy.prime hw.le
  obtain ⟨D,ha,q,hq⟩ := Absolute.second hxy.prime hw.le hti
  have he : 0 < e := by omega
  exact hL.absolute hxy ht hq hq₁ he (h.aTest y₀ hqe hb h₀.head t ha)
    (h.aTest y₀ hqe hb h₀.mid t ha) (h.aTest y₀ hqe hb h₀.tail t ha)
    (h.aTest y₀ hqe hb hv t ha) (by omega) hpay



lemma Deep.fiveFixed {q₁ : ℕ} (h : Deep R₀ e q₁ m) (hy : Strong R₀ e m) (hq₁ : 0 < q₁) (hqe : q₁ ≤ e)
    (hqs : q₁ ≤ 4000)
    (h₀ : Pool.Inputs R₀ a b f r s)
    (hp₀ : p₀ ∈ R₀.floor n) (hq₀ : q₀ ∈ R₀.floor m)
    (hb : baseOf (R₀.floor m) (mark M F γ))
    (hL : Warrants (mark M F γ) [f,r,s,p₀,q₀] l) (hmax : m < 4000)
    (hpay : 10001*q₁*e*e*e*j ≤ 10000*((m+1)*(m+1-a)*(m+1-b)*(m+1-n))) : j ≤ l := by
  by_cases hj : 0 < j
  swap
  · omega
  have he : 0 < e := by omega
  have hp := hL.path.stop
  have hP : (liftIdeal (mark M F γ)).IsPrime := Ideal.map_isPrime_of_equiv _
  have ht : At (W:=mark M F γ) (push (push (push (Ladder.seeds hP q₁) (basic 2) e)
      (basic 1) e) (basic 0) e) R₀ m := by
    exact At.push (At.push (At.push (h.seeds hP le_rfl hb) hy le_rfl (.inr ⟨2,rfl⟩)) hy
      le_rfl (.inr ⟨1,rfl⟩)) hy le_rfl (.inr ⟨0,rfl⟩)
  have hqmem : pack BaseField q₀ ∈ (push (push (push (Ladder.seeds hP q₁) (basic 2) e)
      (basic 1) e) (basic 0) e).part q₁ :=
    base_mem_push (base_mem_push (base_mem_push (base_mem_push (base_mem_push
      (unlimited hP (mem_pack.mpr (hb q₀ hq₀)) q₁) le_rfl) le_rfl) hqe) hqe) hqe
  have hpos : 0 < 10000*((m+1)*(m+1-a)*(m+1-b)*(m+1-n)) :=
    (show 0 < 10001*q₁*e*e*e*j by positivity).trans_le hpay
  have ha : 0 < m+1-a := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  have hbb : 0 < m+1-b := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  have hn : 0 < m+1-n := Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  apply hL.length hp
  have ht5 : Ideal.ofList [f,r,s,p₀,q₀] = Ideal.span {f,r,s,p₀,q₀} := by
    rw [show [f,r,s,p₀,q₀] = [f,r,s,p₀] ++ [q₀] from rfl,Ideal.ofList_append,
      of_four,Ideal.ofList_singleton,Rect.quad,trio_span,←Ideal.span_union,←Ideal.span_union]
    congr 1;ext z;simp;tauto
  rw [ht5,pack_length _ hp,liftIdeal,Ideal.map_span,Set.image_insert_eq,Set.image_insert_eq,
    Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton]
  exact (point_rank hP hq₁ he).fee5 hq₁ he (ht h₀.head (by omega)) (Nat.succ_pos m)
    (ht h₀.mid (by omega)) ha (ht h₀.tail (by omega)) hbb (ht hp₀ (by omega)) hn hqmem
    (by omega) hpay hj



end Ladder
end Rect

end
end Koala7054

end RectMetricPoolFinal7054

section RectMetricPoolRegion7054

set_option maxHeartbeats 870000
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

namespace Ladder
local instance : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

variable {S : Ledger} {R₁ : Ramp}

variable {U : Pool} {ρ : Pilot (U.atV W) n}


open Koala6979.Solve15 (branches branch_mem cut cut_le here local_upper)
variable {G : List (Move × System)} {levels : List ℕ} {l' : List Poly5}

namespace Pool

structure Surface (U : Pool) (n : ℕ) (W : Ideal Poly5) : Prop where
  prime : W.IsPrime
  dim : d5 W = 2
  fix : U.finish n W

structure Curve (U : Pool) (n m : ℕ) (W : Ideal Poly5) : Prop where
  prime : W.IsPrime
  dim : d5 W = 1
  fix : U.finish m W
  off : U.noStop W 2 n

def kind (U : Pool) (n m : ℕ) (W : Ideal Poly5) := U.Surface n W ∨ U.Curve n m W

lemma kind.apart (U : Pool) (n m : ℕ) : separate (U.kind n m) := by
  rintro V (hV|hV) hV' P (hP|hP') hP'' hle
  · exact hP'' hP.dim
  · exact hP'.off V hV.prime hle hV.dim hV.fix
  · exact hP'' hP.dim
  · have := hV.dim
    omega

lemma cases_at (U : Pool) (W : Ideal Poly5) (m n : ℕ) :
    (∃ V, U.Surface n V ∧ V ≤ W) ∨ (∃ V, U.Curve n m V ∧ V ≤ W) ∨
      (U.noStop W 2 n ∧ U.noStop W 1 m) := by
  by_cases h2 : U.noStop W 2 n
  · by_cases h1 : U.noStop W 1 m
    · exact .inr (.inr ⟨h2,h1⟩)
    unfold noStop at h1
    push Not at h1
    obtain ⟨V,hv,hl,hd,hb⟩ := h1
    exact .inr (.inl ⟨V,⟨hv,hd,hb,fun I hi he => h2 I hi (he.trans hl)⟩,hl⟩)
  unfold noStop at h2
  push Not at h2
  obtain ⟨V,hv,hl,hd,hb⟩ := h2
  exact .inl ⟨V,⟨hv,hd,hb⟩,hl⟩

structure Scope (U : Pool) (d b n m : ℕ) (W : Ideal Poly5) : Prop where
  clear : ∀ V, V ≤ W → Good (U.atV V) d b V
  first : d ≤ n
  second : b ≤ n
  last : n ≤ m
  below : BelowPoint W

lemma Surface.port (h : U.Surface n W) (s : U.Scope d b n m W) : Port ρ m W := by
  have hn := ((s.clear W le_rfl).2.raise s.second le_rfl)
  exact ⟨h.prime,h.dim,h.fix,(s.clear W le_rfl).1.raise s.first le_rfl,
    hn.raise s.last le_rfl,fun _ hj => hj.1.arrive ρ (base_weaken h.fix (hj.le hn le_rfl))⟩

lemma Curve.quay (h : U.Curve n m W) (s : U.Scope d b n m W) : Quay ρ m W := by
  refine ⟨h.prime,h.dim,h.fix,?_,s.last⟩
  intro V hv hl hd hf
  by_cases he : d5 V = 2
  · exact h.off V hv hl he (fun f h' => hf f (U.grow hl n h'))
  exact ((s.clear W le_rfl).2.raise s.second le_rfl) V hv hl (by omega) hf

end Pool

end Ladder
end Rect

end
end Koala7054

end RectMetricPoolRegion7054

section RectMetricPoolStep7054

set_option maxHeartbeats 1240000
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

namespace Ladder
local instance : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

variable {S : Ledger} {R₁ : Ramp}

variable {U : Pool} {ρ : Pilot (U.atV W) n}


open Koala6979.Solve15 (branches branch_mem cut cut_le here local_upper)
variable {G : List (Move × System)} {levels : List ℕ} {l' : List Poly5}

namespace Pool

def step3 (U : Pool) : List Move := [U.act,U.act,U.act]

lemma Surface.select (h : U.Surface n W)
    (sc : U.Scope d b n m W) :
    Pass W U.step3 ⊥ ∧ ∃ f r s : Poly5, Inputs (U.atV W) d b f r s ∧
      Warrants W [f,r,s] (visit W U.step3 ⊥) := by
  obtain ⟨ha,hb⟩ := noStop.good sc.clear
  have hc : U.path W [0,d,b] := by
    simp only [path,h.dim,List.length_cons,List.length_nil]
    exact ⟨(noStop.start U W).level h.fix (Nat.zero_le _),
      ha.level h.fix sc.first,hb.level h.fix sc.second,trivial⟩
  refine ⟨hc.pass h.prime (by rw [h.dim];rfl),?_⟩
  obtain ⟨l₀,hl₀,hm⟩ := hc.take h.prime (by rw [h.dim];rfl) sc.below
  obtain ⟨f,l₁,rfl,hf',hl₁⟩ := uncons hl₀
  obtain ⟨r,l₂,rfl,hr',hl₂⟩ := uncons hl₁
  obtain ⟨s,l₃,rfl,hs',hl₃⟩ := uncons hl₂
  obtain rfl := empty hl₃
  exact ⟨f,r,s,⟨hf',hr',hs'⟩,hm⟩

def step4 (U : Pool) : List Move := [U.act,U.act,U.act,U.act]

lemma Curve.select (h : U.Curve n m W)
    (sc : U.Scope d b n m W) :
    Pass W U.step4 ⊥ ∧ ∃ f r s t : Poly5, Inputs (U.atV W) d b f r s ∧ t ∈ (U.atV W).floor n ∧
      Warrants W [f,r,s,t] (visit W U.step4 ⊥) := by
  obtain ⟨ha,hb⟩ := noStop.good sc.clear
  have hc : U.path W [0,d,b,n] := by
    simp only [path,h.dim,List.length_cons,List.length_nil]
    exact ⟨(noStop.start U W).level h.fix (Nat.zero_le _),
      ha.level h.fix (sc.first.trans sc.last),hb.level h.fix (sc.second.trans sc.last),h.off.level h.fix sc.last,trivial⟩
  refine ⟨hc.pass h.prime (by rw [h.dim];rfl),?_⟩
  obtain ⟨l₀,hl₀,hm⟩ := hc.take h.prime (by rw [h.dim];rfl) sc.below
  obtain ⟨f,l₁,rfl,hf',hl₁⟩ := uncons hl₀
  obtain ⟨r,l₂,rfl,hr',hl₂⟩ := uncons hl₁
  obtain ⟨s,l₃,rfl,hs',hl₃⟩ := uncons hl₂
  obtain ⟨t,l₄,rfl,ht',hl₄⟩ := uncons hl₃
  obtain rfl := empty hl₄
  exact ⟨f,r,s,t,⟨hf',hr',hs'⟩,ht',hm⟩

def step5 (U : Pool) : List Move := [U.act,U.act,U.act,U.act,U.act]

lemma End.select (hp : W.IsPrime) (hd : d5 W = 0) (hf : U.finish m W) (h2 : U.noStop W 2 n) (h1 : U.noStop W 1 m)
    (sc : U.Scope d b n m W) :
    Pass W U.step5 ⊥ ∧ ∃ f r s t u : Poly5, Inputs (U.atV W) d b f r s ∧ t ∈ (U.atV W).floor n ∧ u ∈ (U.atV W).floor m ∧
      Warrants W [f,r,s,t,u] (visit W U.step5 ⊥) := by
  obtain ⟨ha,hb⟩ := noStop.good sc.clear
  have hc : U.path W [0,d,b,n,m] := by
    simp only [path,hd,List.length_cons,List.length_nil]
    exact ⟨(noStop.start U W).level hf (Nat.zero_le _),
      ha.level hf (sc.first.trans sc.last),hb.level hf (sc.second.trans sc.last),h2.level hf sc.last,h1.level hf le_rfl,trivial⟩
  refine ⟨hc.pass hp (by rw [hd];rfl),?_⟩
  obtain ⟨l₀,hl₀,hm⟩ := hc.take hp (by rw [hd];rfl) sc.below
  obtain ⟨f,l₁,rfl,hf',hl₁⟩ := uncons hl₀
  obtain ⟨r,l₂,rfl,hr',hl₂⟩ := uncons hl₁
  obtain ⟨s,l₃,rfl,hs',hl₃⟩ := uncons hl₂
  obtain ⟨t,l₄,rfl,ht',hl₄⟩ := uncons hl₃
  obtain ⟨u,l₅,rfl,hu',hl₅⟩ := uncons hl₄
  obtain rfl := empty hl₅
  exact ⟨f,r,s,t,u,⟨hf',hr',hs'⟩,ht',hu',hm⟩

end Pool

end Ladder
end Rect

end
end Koala7054

end RectMetricPoolStep7054

section RectMetricPoolShares7054

set_option maxHeartbeats 1120000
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

namespace Ladder
local instance : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

variable {S : Ledger} {R₁ : Ramp}

variable {U : Pool} {ρ : Pilot (U.atV W) n}


open Koala6979.Solve15 (branches branch_mem cut cut_le here local_upper)
variable {G : List (Move × System)} {levels : List ℕ} {l' : List Poly5}

namespace Pool

def together (U : Pool) := lane U.act U.act U.act U.act

def link (M : P1.ModelAt 35523 u del) {Γ : Finset K} (F : P1.FamilyAt 178846 M Γ)
    (W : Ideal Poly5) (γ : K) := W ≤ mark M F γ

def shared (U : Pool) (n m : ℕ) (R : Ledger) (A : Finset K)
    (η : Ideal Poly5 → K → Prop) :=
  claimed A U.together (unitCharge R.D) (tariff R) (U.kind n m) η

variable {η : Ideal Poly5 → K → Prop}

lemma shared.cost (hp : ∀ V, threeRows (U.atV V) R.D) (h4 : ∀ V, rows (U.atV V) R.D 4) :
    Costs A (U.shared n m R A η) R.total := by
  have hh : Shared R.D U.act U.act U.act U.act :=
    ⟨fits fun V => (hp V).1,fits fun V => (hp V).2.1,fits fun V => (hp V).2.2,fits h4⟩
  have ht : R.total = tariff R * area R.D := by rw [Ledger.total,tariff,div_mul_eq_mul_div]
  rw [ht]
  refine claim_cost (fun T hT => hh.fund ?_) (div_nonneg R.nn (Nat.cast_nonneg _)) η
  exact fun V hv hd P hP he => kind.apart U n m V (hT V hv) hd P (hT P hP) he

lemma shared.surface (h : U.Surface n W) (hp : Pass W U.step3 ⊥) (hl : η W γ)
    (hv : R.w ≤ visit W U.step3 ⊥) (hh : Costs A (η W) (R.rate * mass R.D.shape W {3,4})) :
    U.shared n m R A η γ := by
  have hd : U.together W = U.step3 := by rw [together,lane,late,ite_eq_left h.dim];rfl
  refine ⟨W,.inl h,by rw [hd];exact hp,hl,?_⟩
  intro E hE he
  refine (hh E hE he).trans ?_
  rw [hd,unitCharge,ite_eq_left h.dim,←mul_assoc]
  have h0 : (0:ℚ) < R.w := Nat.cast_pos.mpr R.pos
  have hb : Bound W 2 := (hp.from_bot (n:=2) h.prime rfl).2.1
  exact mul_le_mul_of_nonneg_right ((div_mul_cancel₀ _ h0.ne').symm.le.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) (div_nonneg R.nn h0.le))) (mass_nonneg _ _ _ hb)

lemma shared.curve (h : U.Curve n m W) (hp : Pass W U.step4 ⊥) (hl : link M F W γ)
    (hv : w ≤ visit W U.step4 ⊥) (hw : 1 ≤ tariff R * w) (ha : A ⊆ Γ)
    (hg : Size (graph parameter) (R.D.c 3) (R.D.b 3)) (he : graph parameter ∉ W) :
    U.shared n m R A (link M F) γ := by
  have hx : d5 W ≠ 2 := by rw [h.dim];decide
  have hd : U.together W = U.step4 := by rw [together,lane,late,ite_eq_right hx];rfl
  have ht : Pass W (U.together W) ⊥ := by rw [hd];exact hp
  refine ⟨W,.inr h,ht,hl,?_⟩
  intro E hE hq
  refine fare.pierce ht hx hg he ?_ (hE.trans ha) hq
  rw [←show U.together = lane U.act U.act U.act U.act from rfl,hd]
  exact hw.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) (div_nonneg R.nn (Nat.cast_nonneg _)))

end Pool

end Ladder
end Rect

end
end Koala7054

end RectMetricPoolShares7054

section RectMetricPoolInvoice7054

set_option maxHeartbeats 1190000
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

namespace Ladder
local instance : CommRing Poly5 := inferInstance
open Koala7014.CascadePair.Surface (md nn md_add md_scale md_mono swap)

variable {R₀ : Ramp} {W V : Ideal Poly5} {D E G : Bounds}
variable {e n m d b w t : ℕ} {π : Pilot R₀ n}
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K}
  {F : P1.FamilyAt 178846 M Γ} {Δ A : Finset K} {γ : K}

open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7000.FloorBeforeFrob (toPoly3Z_support_subset mem_map_toPoly3Z_iff hasCap4_specFrob specFrob)
open Slim
variable {c x L : Cap4} {P : Ideal Poly3Z} {C : Ideal Poly4}
  {k i j l r a : ℕ} {f : Poly5} {κ : ℚ}
open Koala7014.IsolatedJet22J (IsolatedJet22JSpec7014)
variable {R : Ledger} {κ' : ℚ}
open MvPolynomial Koala7049.Lift
variable {T₀ : Tables} {v : ℕ} {B : Bills}

variable {S : Ledger} {R₁ : Ramp}

variable {U : Pool} {ρ : Pilot (U.atV W) n}


open Koala6979.Solve15 (branches branch_mem cut cut_le here local_upper)
variable {G : List (Move × System)} {levels : List ℕ} {l' : List Poly5}

namespace Pool

def invoice (U : Pool) (n m : ℕ) (B : Bills) (A : Finset K) (η : Ideal Poly5 → K → Prop)
    (γ : K) :=
  ticket U.step3 {3,4} B.one A η γ ∨ ticket U.step3 {3,4} B.flat A η γ ∨
  ticket U.step3 {3,4} B.column A η γ ∨ U.shared n m B.surface A η γ

def receipt (U : Pool) (v n m : ℕ) (T₀ : Tables) (A : Finset K)
    (M : P1.ModelAt 35523 u del) {Γ : Finset K} (F : P1.FamilyAt 178846 M Γ) (γ : K) :=
  let η := link M F
  U.invoice n m T₀.B A η γ ∨ ticket U.step4 {4} T₀.thin A η γ ∨
    stopPaid (mark M F γ) U.step5 v

lemma fund3 (h : ∀ V, threeRows (U.atV V) D) : Funds D U.step3 {3,4} :=
  threeFunds (fits fun V => (h V).1) (fits fun V => (h V).2.1) (fits fun V => (h V).2.2)

lemma fund4 (h : ∀ V, fourRows (U.atV V) D) : Funds D U.step4 {4} :=
  fourFunds (fits fun V => (h V).1.1) (fits fun V => (h V).1.2.1)
    (fits fun V => (h V).1.2.2) (fits fun V => (h V).2)

lemma invoice.cost {q₀ : ℕ} {η : Ideal Poly5 → K → Prop}
    (h : ∀ V, Portfolio (U.atV V) M B m e q₀ n d b) :
    Costs A (U.invoice n m B A η) B.total :=
  (fund3 (fun V => (h V).one)).ticket_cost.add
    (((fund3 (fun V => (h V).flat)).ticket_cost).add
    (((fund3 (fun V => (h V).col.rows)).ticket_cost).add
      (shared.cost (fun V => (h V).main.rows) (fun V => (h V).main.fourth))))

lemma receipt.cost {q₀ : ℕ} (hv : 0 < v) (h : ∀ V, JointBook (U.atV V) M T₀ m e q₀ n d b)
    (hA : A ⊆ Γ) :
    Costs A (U.receipt v n m T₀ A M F) (jointTotal T₀ v) :=
  (invoice.cost (fun V => (h V).first)).add
    (((fund4 (fun V => (h V).thin)).ticket_cost).add (fun _ hΔ he =>
      (fiveFunds (fun i => fits fun V => (h V).last i)).weighted hv rfl (hΔ.trans hA) he))

structure Covering (U : Pool) (M : P1.ModelAt 35523 u del) (T₀ : Tables) (m e q₀ n d b v : ℕ) where
  book : ∀ V, JointBook (U.atV V) M T₀ m e q₀ n d b
  cap : ∀ V, RingCap (U.atV V) e q₀ m n d b T₀
  deep : ∀ V, Deep (U.atV V) e q₀ m
  extra : ∀ V, Rescue (U.atV V) T₀.B.surface.D T₀.B.surface.rate m e q₀ n
  same : ∀ V, (cap V).v = v

lemma Covering.scope {q₀ : ℕ} (h : Covering U M T₀ m e q₀ n d b v)
    (ha : Allowed U m d b (mark M F γ)) (hl : W ≤ mark M F γ) :
    U.Scope d b n m W :=
  ⟨fun V hv => ha.clear V (hv.trans hl),(h.cap W).four,(h.cap W).three,
    (h.cap W).step,_,_,hl⟩

end Pool

end Ladder
end Rect

end
end Koala7054

end RectMetricPoolInvoice7054
