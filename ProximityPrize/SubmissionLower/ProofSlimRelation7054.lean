import ProximityPrize.SubmissionLower.FloorBeforeFrob7000
import ProximityPrize.SubmissionLower.ProofRectLine7054
import ProximityPrize.SubmissionLower.HigherDetect

set_option autoImplicit false
set_option Elab.async false

section SlimRelation7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial
open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014)

local instance : Infinite RatZ :=
  Infinite.of_injective _ (IsFractionRing.injective (Polynomial BaseField) RatZ)

variable {c e : Cap4} {P I : Ideal Poly3Z} {f g r : Poly3Z} {n : ℕ}

def exps (c : Cap4) := Support4Cap3 c.1 c.2.1 c.2.2.1 c.2.2.2

def room (c : Cap4) : Submodule RatZ Poly3Z := restrictSupport RatZ (exps c)

def rows (c : Cap4) (P : Ideal Poly3Z) :=
  room c ⊓ (P.restrictScalars RatZ : Submodule RatZ Poly3Z)

def count (c : Cap4) := count4 c.1 c.2.1 c.2.2.1 c.2.2.2

lemma room_iff : f ∈ room c ↔ ∀ m ∈ f.support, m ∈ exps c := by
  rw [room,mem_restrictSupport_iff]
  rfl

lemma room_rank (h : Chamber4 c) : Module.finrank RatZ (room c) = count c := by
  have hf : (exps c).Finite := Support4Cap3_finite _ _ _ _
  unfold room
  rw [← hf.coe_toFinset,finrank_restrictSupport_finset,←Set.ncard_eq_toFinset_card _ hf]
  exact ncard_Support4Cap3_eq_count4 h

theorem first_row [Module.Finite RatZ (Poly3Z ⧸ P)] (hc : Chamber4 c)
    (h : Module.finrank RatZ (Poly3Z ⧸ P) < count c) : ∃ a ∈ rows c P, a ≠ (0 : Poly3Z) := by
  let ρ := ((Ideal.Quotient.mkₐ RatZ P).toLinearMap).comp (room c).subtype
  have he : ¬Function.Injective ρ := by
    intro hi
    exact (not_le_of_gt h) ((room_rank hc).symm.le.trans (LinearMap.finrank_le_finrank_of_injective hi))
  rw [Function.Injective] at he
  push Not at he
  obtain ⟨x,y,hxy,hn⟩ := he
  have hh : ρ (x - y) = 0 := by rw [_root_.map_sub ρ,hxy,sub_self]
  refine ⟨(x - y).val, ⟨(x - y).property, Ideal.Quotient.eq_zero_iff_mem.mp hh⟩,?_⟩
  intro hz
  exact hn (sub_eq_zero.mp (Subtype.ext hz))

end Slim

end
end Koala7054

end SlimRelation7054

section SlimOrder7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial
open Koala7000.IsolatedJet22J (Poly3Z RatZ toPoly3Z)
open Koala7014.IsolatedJet22J (IsolatedCurve22J_7014)

variable {c e : Cap4} {P I : Ideal Poly3Z} {f g r : Poly3Z} {n : ℕ}


section
variable {k R ι : Type*} [CommRing k] [CommRing R] [Algebra k R] {P : Ideal R}
    {D : ι → Derivation k R R} {v u : R}

/-- All derivatives indexed by a word of length at most n vanish at P.
The operators need not commute. -/
def pass (D : ι → Derivation k R R) (P : Ideal R) : ℕ → R → Prop
  | 0,u => u ∈ P
  | n+1,u => pass D P n u ∧ ∀ i, pass D P n (D i u)

lemma pass.down (h : pass D P (n+1) u) : pass D P n u := by
  rw [pass] at h
  exact h.1

lemma pass.step (h : pass D P (n+1) u) (i : ι) : pass D P n (D i u) := by
  rw [pass] at h
  exact h.2 i

lemma pass.base (h : pass D P n u) : u ∈ P := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih h.down

lemma pass.add (hu : pass D P n u) (hv : pass D P n v) : pass D P n (u+v) := by
  induction n generalizing u v with
  | zero => exact P.add_mem hu.base hv.base
  | succ n ih =>
    rw [pass]
    exact ⟨ih hu.down hv.down,fun i => by rw [map_add]; exact ih (hu.step i) (hv.step i)⟩

lemma pass.sub (hu : pass D P n u) (hv : pass D P n v) : pass D P n (u-v) := by
  induction n generalizing u v with
  | zero => exact P.sub_mem hu.base hv.base
  | succ n ih =>
    rw [pass]
    exact ⟨ih hu.down hv.down,fun i => by rw [map_sub]; exact ih (hu.step i) (hv.step i)⟩

lemma pass.mul (hu : pass D P n u) (v : R) : pass D P n (v*u) := by
  induction n generalizing u v with
  | zero => exact P.mul_mem_left _ hu.base
  | succ n ih =>
    rw [pass]
    refine ⟨ih hu.down v,fun i => ?_⟩
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm u]
    exact (ih (hu.step i) _).add (ih hu.down _)

lemma pass.zero : pass D P n 0 := by
  induction n with
  | zero => exact P.zero_mem
  | succ n ih => rw [pass];exact ⟨ih,fun i => by rw [map_zero]; exact ih⟩

lemma pass.cancel (hv : v ∉ P) (hp : P.IsPrime) (h : pass D P n (v*u)) : pass D P n u := by
  induction n generalizing u with
  | zero => exact (hp.mem_or_mem h.base).resolve_left hv
  | succ n ih =>
    have h0 := ih h.down
    rw [pass]
    refine ⟨h0,fun i => ih ?_⟩
    have hl := h.step i
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm u] at hl
    simpa only [add_sub_cancel_right] using hl.sub (h0.mul (D i v))

lemma pass.power (hu : u ∈ P) : pass D P n (u^(n+1)) := by
  induction n with
  | zero => rw [pow_one];exact hu
  | succ n ih =>
    rw [pass]
    refine ⟨by rw [pow_succ'];exact ih.mul u,fun i => ?_⟩
    rw [Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul]
    simpa only [Nat.add_sub_cancel, mul_assoc, mul_left_comm,mul_comm] using
      ih.mul (((n+1+1 : ℕ) : R) * D i u)
end

end Slim

end
end Koala7054

end SlimOrder7054

section SlimNormal7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial
variable {L : Type*} [Field L] {n : ℕ}
variable {P : Ideal (MvPolynomial (Fin 3) L)} {f g v : (MvPolynomial (Fin 3) L)} {t : Fin 3}


abbrev grad3 (i : Fin 3) : Derivation L (MvPolynomial (Fin 3) L) (MvPolynomial (Fin 3) L) := pderiv i

def along (t : Fin 3) (f : (MvPolynomial (Fin 3) L)) (i : Fin 3) : Derivation L (MvPolynomial (Fin 3) L) (MvPolynomial (Fin 3) L) :=
  (grad3 (L:=L) t f) • grad3 (L:=L) i - (grad3 (L:=L) i f) • grad3 t

lemma along_apply (t i : Fin 3) (f g : (MvPolynomial (Fin 3) L)) :
    along (L:=L) t f i g = grad3 (L:=L) t f * grad3 (L:=L) i g - grad3 (L:=L) i f * grad3 (L:=L) t g := by
  rfl

lemma along_seed (hf : f ∈ P) : pass (along (L:=L) t f) P n f := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [pass]
    refine ⟨ih,fun i => ?_⟩
    rw [along_apply,mul_comm,sub_self]
    exact pass.zero


lemma along_normal (i : Fin 3) (hg : pass (grad3 (L:=L)) P n (grad3 (L:=L) i g))
    (ht : pass (grad3 (L:=L)) P (n+1) (grad3 (L:=L) t g)) :
    pass (grad3 (L:=L)) P n (grad3 (L:=L) t (along (L:=L) t f i g)) := by
  rw [along_apply,map_sub,Derivation.leibniz,Derivation.leibniz,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul]
  have hh : grad3 (L:=L) t (grad3 (L:=L) i g) = grad3 (L:=L) i (grad3 (L:=L) t g) := pderiv_comm t i g
  rw [hh,mul_comm (grad3 (L:=L) i g),mul_comm (grad3 (L:=L) t g)]
  exact ((ht.step i).mul _ |>.add (hg.mul _)).sub (((ht.step _).mul _).add (ht.down.mul _))

/-- Tangential tests, with the ordinary normal derivative already removed,
imply vanishing of all ordinary derivatives. -/
lemma pass.along_total (hp : P.IsPrime) (hu : grad3 (L:=L) t f ∉ P)
    (ha : pass (along (L:=L) t f) P (n+1) g) (ht : pass (grad3 (L:=L)) P n (grad3 (L:=L) t g)) :
    pass (grad3 (L:=L)) P (n+1) g := by
  induction n generalizing g with
  | zero =>
    rw [pass]
    refine ⟨ha.base,fun i => pass.cancel hu hp ?_⟩
    have hh : pass (grad3 (L:=L)) P 0 (along (L:=L) t f i g) := (ha.step i).base
    rw [along_apply] at hh
    simpa only [sub_add_cancel] using hh.add (ht.mul (grad3 (L:=L) i f))
  | succ n ih =>
    have h0 := ih ha.down ht.down
    rw [pass]
    refine ⟨h0,fun i => pass.cancel hu hp ?_⟩
    have hh := ih (ha.step i) (along_normal i (h0.step i) ht)
    rw [along_apply] at hh
    simpa only [sub_add_cancel] using hh.add (ht.mul (grad3 (L:=L) i f))

end Slim

end
end Koala7054

end SlimNormal7054

section SlimClean7054

set_option maxHeartbeats 700000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial
variable {L : Type*} [Field L] {n : ℕ}
variable {P : Ideal (MvPolynomial (Fin 3) L)} {f g v : (MvPolynomial (Fin 3) L)} {t : Fin 3}


variable {p : ℕ} [CharP L p]

lemma clean_normal (hp : P.IsPrime) (hu : grad3 (L:=L) t f ∉ P) (g : (MvPolynomial (Fin 3) L))
    (hn : n < p) : ∃ v w : (MvPolynomial (Fin 3) L), v ∉ P ∧ w-v*g ∈ Ideal.span {f} ∧ f^n ∣ grad3 (L:=L) t w := by
  induction n with
  | zero => exact ⟨1,g,fun h => hp.ne_top ((Ideal.eq_top_iff_one _).2 h),
      by simp,by simp⟩
  | succ n ih =>
    obtain ⟨v,w,hv,hw,b,hb⟩ := ih (by omega)
    let A := grad3 (L:=L) t f
    let D := grad3 (L:=L) t
    have hn0 : (↑(n+1) : L) ≠ 0 := by
      rw [Ne,CharP.cast_eq_zero_iff L p]
      exact fun h => (not_le_of_gt hn) (Nat.le_of_dvd (by omega) h)
    have hc : (↑(n+1) : (MvPolynomial (Fin 3) L)) ∉ P := by
      intro hm
      have he : IsUnit (↑(n+1) : (MvPolynomial (Fin 3) L)) := by
        simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hn0).map (C (σ:=Fin 3))
      exact hp.ne_top (Ideal.eq_top_of_isUnit_mem P hm he)
    let z := (↑(n+1) : (MvPolynomial (Fin 3) L))*A^p
    have hz : z ∉ P := fun h => hu (hp.mem_of_pow_mem p ((hp.mem_or_mem h).resolve_left hc))
    let r := A^(p-1) * b
    refine ⟨z*v,z*w-f^(n+1)*r,fun h => hv ((hp.mem_or_mem h).resolve_left hz),?_,?_⟩
    · rw [show z*w-f^(n+1)*r-z*v*g=z*(w-v*g)-f^(n+1)*r by ring]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hw)
        (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self f)
          (n+1) (Nat.succ_pos _)))
    · have h0 : (↑p : (MvPolynomial (Fin 3) L)) = 0 := by
        simpa only [map_zero,map_natCast] using congrArg (C (σ:=Fin 3)) (CharP.cast_eq_zero L p)
      have dh : D z = 0 := by
        unfold z
        rw [Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,
          nsmul_eq_mul,h0,zero_mul,Derivation.map_natCast]
        simp
      change f^(n+1) ∣ D (z*w - f^(n+1)*r)
      have he : D w = f^n*b := hb
      have ha : D f = A := rfl
      rw [map_sub,Derivation.leibniz,dh,he,Derivation.leibniz,Derivation.leibniz_pow,
        smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,nsmul_eq_mul,
        Nat.add_sub_cancel,ha]
      refine ⟨-D r,?_⟩
      have heq : A^p = A^(p-1)*A := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
      unfold z r
      rw [heq]
      ring

end Slim

end
end Koala7054

end SlimClean7054

section SlimPower7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial
variable {L : Type*} [Field L] {n : ℕ}
variable {P : Ideal (MvPolynomial (Fin 3) L)} {f g v : (MvPolynomial (Fin 3) L)} {t : Fin 3}


open Koala6978.Jet4.AlgGeo Koala6977.HigherDetect

variable {p : ℕ} [CharP L p]

lemma pass.hasse (hp : P.IsPrime) (hn : n < p) (h : pass (grad3 (L:=L)) P n g)
    (α : Fin 3 →₀ ℕ) (hα : (∑ i, α i) ≤ n) : H α g ∈ P := by
  induction n generalizing α g with
  | zero =>
    have hg : α = 0 := by
      ext j
      have := Finset.single_le_sum (f := fun t => α t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      change α j = 0
      omega
    rw [hg,H_zero]
    exact h.base
  | succ n ih =>
    by_cases h0 : α = 0
    · rw [h0,H_zero];exact h.base
    obtain ⟨i,hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra! he
      exact h0 (Finsupp.ext he)
    let β := α - Finsupp.single i 1
    have he : β + Finsupp.single i 1 = α :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega))
    rw [←he] at hα ⊢
    simp only [Finsupp.add_apply, Finset.sum_add_distrib, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hα
    have hii := Finset.single_le_sum (f := fun t => β t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hn0 : ((β i : L) + 1) ≠ 0 := by
      rw [←Nat.cast_succ,Ne,CharP.cast_eq_zero_iff L p]
      exact fun hd => (not_le_of_gt (show β i + 1 < p by omega)) (Nat.le_of_dvd (Nat.succ_pos _) hd)
    have hu : IsUnit (C (σ := Fin 3) ((β i : L) + 1)) :=
      (isUnit_iff_ne_zero.mpr hn0).map C
    have hh : H β (pderiv i g) ∈ P := ih (by omega) (h.step i) β (by omega)
    rw [H_pderiv] at hh
    exact (hp.mem_or_mem hh).resolve_right (fun e => hp.ne_top (Ideal.eq_top_of_isUnit_mem P e hu))

lemma pass.in_power [Algebra.FormallySmooth L ((MvPolynomial (Fin 3) L) ⧸ P)] (hp : P.IsPrime) (hn : n < p)
    (h : pass (grad3 (L:=L)) P n g) : g ∈ P^(n+1) := by
  apply taylor_in_power
  intro α hα
  rw [multiOrder_eq_sum_univ] at hα
  exact h.hasse hp hn α (by omega)

end Slim

end
end Koala7054

end SlimPower7054

section SlimSurface7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial
variable {L : Type*} [Field L] {n : ℕ}
variable {P : Ideal (MvPolynomial (Fin 3) L)} {f g v : (MvPolynomial (Fin 3) L)} {t : Fin 3}


variable {p : ℕ} [CharP L p]

lemma cancel_pole {R : Type*} [CommRing R] {A B : Ideal R} {a b : R}
    (hm : A.IsMaximal) (hb : a ∉ A) (hn : A^n ≤ B) (h : a*b ∈ B) : b ∈ B := by
  have he : B ⊔ Ideal.span {a} = ⊤ := by
    by_contra hh
    obtain ⟨Q,hQ,hBQ⟩ := Ideal.exists_le_maximal _ hh
    have hl : A ≤ Q := by
      intro z hz
      exact hQ.isPrime.mem_of_pow_mem n (hBQ (Ideal.mem_sup_left (hn (Ideal.pow_mem_pow hz _))))
    have ht := hm.eq_of_le (Ideal.IsPrime.ne_top hQ.isPrime) hl
    exact hb (ht ▸ hBQ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  obtain ⟨u,hu,v,hv,heq⟩ := Submodule.mem_sup.mp
    (show (1:R) ∈ B ⊔ Ideal.span {a} by rw [he];exact Submodule.mem_top)
  obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hv
  rw [←one_mul b,←heq,add_mul,mul_right_comm a w b]
  exact B.add_mem (B.mul_mem_right _ hu) (B.mul_mem_right _ h)

/-- The tangential tests put the last equation in the indicated high
power on *every* curve through the point that contains the first equation. -/
theorem pass.at_hypersurface [Algebra.FormallySmooth L ((MvPolynomial (Fin 3) L) ⧸ P)] (hm : P.IsMaximal)
    (hf : f ∈ P) (hu : grad3 (L:=L) t f ∉ P) (hn : n < p)
    (ha : pass (along (L:=L) t f) P n g) :
    g ∈ Ideal.span {f} ⊔ P^(n+1) := by
  have hp := hm.isPrime
  obtain ⟨v,w,hv,hw,hd⟩ := clean_normal hp hu g hn
  have h0 : pass (along (L:=L) t f) P n w := by
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hw
    rw [sub_eq_iff_eq_add.mp hb,mul_comm f]
    exact ((along_seed hf).mul _).add (ha.mul _)
  have hq : w ∈ P^(n+1) := by
    apply pass.in_power hp hn
    cases n with
    | zero => exact h0.base
    | succ n =>
      obtain ⟨b,hb⟩ := hd
      apply h0.along_total hp hu
      rw [hb,mul_comm]
      exact (pass.power hf).mul b
  exact cancel_pole hm hv (n:=n+1) le_sup_right
    ((Submodule.sub_mem_iff_right _ (Ideal.mem_sup_right hq)).mp (Ideal.mem_sup_left hw))

end Slim

end
end Koala7054

end SlimSurface7054

section SlimGap7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial
abbrev Exp3 := Fin 3 →₀ ℕ

variable {S : Finset Exp3} {d : ℕ} {a b : Exp3}

def gap (S : Finset Exp3) (i : Fin 3) :=
  ((Finset.range (S.card+1)) \ S.image (fun x => x i)).min' (by
    by_contra! h
    have he : Finset.range (S.card+1) ⊆ S.image (fun x => x i) :=
      Finset.sdiff_eq_empty_iff_subset.mp h
    have hh := (Finset.card_le_card he).trans card_image_le
    rw [card_range] at hh
    omega)

lemma gap_spec (S : Finset Exp3) (i : Fin 3) :
    gap S i ≤ S.card ∧ gap S i ∉ S.image (fun x => x i) := by
  unfold gap
  generalize_proofs h
  have he := mem_sdiff.mp (min'_mem _ h)
  exact ⟨Nat.le_of_lt_succ (mem_range.mp he.1),he.2⟩

lemma gap_ne (ha : a ∈ S) (i : Fin 3) : a i ≠ gap S i := by
  intro he
  exact (gap_spec S i).2 (mem_image.mpr ⟨a,ha,he⟩)

lemma gap_before (S : Finset Exp3) (i : Fin 3) (n : ℕ) (hn : n < gap S i) :
    n ∈ S.image (fun x => x i) := by
  by_contra he
  have h0 := (gap_spec S i).1
  have hh : n ∈ Finset.range (S.card+1) \ S.image (fun x => x i) :=
    mem_sdiff.mpr ⟨mem_range.mpr (by omega),he⟩
  exact (not_le.mpr hn) (min'_le _ n hh)

def column (S : Finset Exp3) (j : ℕ) := S.filter (fun x => x 0 = j)

lemma column_card {j : ℕ} (hj : j < gap S 0) :
    j + (column S j).card ≤ S.card := by
  let L := S.filter (fun x => x 0 < j)
  have hh : Finset.range j ⊆ L.image (fun x => x 0) := by
    intro n hn
    have he := mem_range.mp hn
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (gap_before S 0 n (by omega))
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,he⟩,rfl⟩
  have hd : Disjoint L (column S j) := by
    rw [Finset.disjoint_left]
    intro a ha h
    exact (ne_of_lt (mem_filter.mp ha).2) (mem_filter.mp h).2
  have hx : L ∪ column S j ⊆ S :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hx' := card_le_card hx
  rw [card_union_of_disjoint hd] at hx'
  have hn := (card_le_card hh).trans card_image_le
  rw [card_range] at hn
  omega

end Slim

end
end Koala7054

end SlimGap7054

section SlimDrop7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial


variable {S : Finset Exp3} {d : ℕ} {a b : Exp3}

def pick (S : Finset Exp3) (a : Exp3) : Fin 3 :=
  if gap S 0 < a 0 then 0 else if gap (column S (a 0)) 1 < a 1 then 1 else 2

def drop (S : Finset Exp3) (a : Exp3) : Exp3 :=
  a - Finsupp.single (pick S a) 1

lemma sum_exp (a : Exp3) : a.degree = a 0 + a 1 + a 2 := by
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_three]

lemma pick_pos (ha : a ∈ S) (hS : S.card ≤ d) (hd : a.degree = d) :
    1 ≤ a (pick S a) := by
  have hz := gap_ne ha 0
  have hu := gap_ne (a:=a) (show a ∈ column S (a 0) from mem_filter.mpr ⟨ha,rfl⟩) 1
  unfold pick
  split
  · omega
  · have hx := column_card (S:=S) (j:=a 0) (by omega)
    have hh := (gap_spec (column S (a 0)) 1).1
    rw [sum_exp] at hd
    split <;> omega

lemma drop_deg (ha : a ∈ S) (hS : S.card ≤ d) (hd : a.degree = d) :
    (drop S a).degree + 1 = d := by
  have he : drop S a + Finsupp.single (pick S a) 1 = a :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (pick_pos ha hS hd))
  have hh := congrArg Finsupp.degree he
  simpa only [map_add,Finsupp.degree_single,hd] using hh

lemma drop_zero (S : Finset Exp3) (a : Exp3) :
    drop S a 0 = if gap S 0 < a 0 then a 0 - 1 else a 0 := by
  simp only [drop,pick,Finsupp.tsub_apply,Finsupp.single_apply]
  split_ifs <;> simp_all

lemma drop_first (S : Finset Exp3) (a : Exp3) (h : a 0 < gap S 0) :
    drop S a 1 = if gap (column S (a 0)) 1 < a 1 then a 1 - 1 else a 1 := by
  simp only [drop,pick,Finsupp.tsub_apply,Finsupp.single_apply,ite_eq_right (not_lt_of_ge h.le)]
  split_ifs <;> simp_all

lemma gap_recover {m n g : ℕ} (hm : m ≠ g) (hn : n ≠ g)
    (h : (if g < m then m-1 else m) = if g < n then n-1 else n) : m=n := by
  split_ifs at h <;> omega

theorem drop_inj (S : Finset Exp3) (hd : ∀ a ∈ S, a.degree = d) : Set.InjOn (drop S) (S : Set Exp3) := by
  intro a ha b hb he
  have h0 := congrArg (fun x : Exp3 => x 0) he
  change drop S a 0 = drop S b 0 at h0
  rw [drop_zero,drop_zero] at h0
  have h1 := gap_recover (gap_ne ha 0) (gap_ne hb 0) h0
  by_cases hh : gap S 0 < a 0
  · have h' : gap S 0 < b 0 := h1 ▸ hh
    have hp : pick S a = pick S b := by simp [pick,hh,h']
    unfold drop at he
    rw [hp] at he
    have hv : 1 ≤ b (pick S b) := by rw [show pick S b = 0 by simp [pick,h']]; omega
    have hu : 1 ≤ a (pick S b) := by rw [show pick S b = 0 by simp [pick,h']]; omega
    exact (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hu)).symm.trans
      (by rw [he,tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hv)])
  have ha0 : a 0 < gap S 0 := lt_of_le_of_ne (not_lt.mp hh) (gap_ne ha 0)
  have hb0 : b 0 < gap S 0 := h1 ▸ ha0
  have hx := congrArg (fun x : Exp3 => x 1) he
  change drop S a 1 = drop S b 1 at hx
  rw [drop_first S a ha0,drop_first S b hb0,h1] at hx
  have h2 := gap_recover (gap_ne (a:=a) (show a ∈ column S (b 0) from
    mem_filter.mpr ⟨ha,h1⟩) 1) (gap_ne (a:=b) (show b ∈ column S (b 0) from
    mem_filter.mpr ⟨hb,rfl⟩) 1) hx
  have hda := hd a ha
  have hdb := hd b hb
  rw [sum_exp] at hda hdb
  ext i
  fin_cases i
  · exact h1
  · exact h2
  · change a 2 = b 2
    omega

end Slim

end
end Koala7054

end SlimDrop7054

section SlimLayer7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial

variable {L : Type*} [Field L] {I : Ideal (MvPolynomial (Fin 3) L)} {d n m b j : ℕ}

def slab (I : Ideal (MvPolynomial (Fin 3) L)) (d : ℕ) : Finset Exp3 :=
  (Finsupp.finite_of_degree_le (σ := Fin 3) d).toFinset.filter
    (fun a => a ∈ MonomialOrder.degLex.standardExponents I)

@[simp] lemma slab_iff {a : Exp3} : a ∈ slab I d ↔
    a ∈ MonomialOrder.degLex.standardExponents I ∧ a.degree ≤ d := by
  simp [slab,and_comm]

lemma slab_card (I : Ideal (MvPolynomial (Fin 3) L)) (d : ℕ) :
    (slab I d).card = affineHilbertFunction I d := by
  rw [affineHilbertFunction_eq_standard_count,←Set.ncard_coe_finset]
  congr 1
  ext
  exact slab_iff

def layer (I : Ideal (MvPolynomial (Fin 3) L)) (d : ℕ) : Finset Exp3 :=
  (slab I d).filter (fun a => a.degree = d)

@[simp] lemma layer_iff {a : Exp3} : a ∈ layer I d ↔
    a ∈ MonomialOrder.degLex.standardExponents I ∧ a.degree = d := by
  simp only [layer,mem_filter,slab_iff,and_assoc]
  exact and_congr_right (fun _ => ⟨And.right,fun h => ⟨h.le,h⟩⟩)

lemma layer_zero (I : Ideal (MvPolynomial (Fin 3) L)) :
    (layer I 0).card = affineHilbertFunction I 0 := by
  rw [←slab_card]
  congr 1
  ext
  simp

lemma layer_step (I : Ideal (MvPolynomial (Fin 3) L)) (d : ℕ) :
    affineHilbertFunction I d + (layer I (d+1)).card = affineHilbertFunction I (d+1) := by
  have hd : Disjoint (slab I d) (layer I (d+1)) := by
    rw [disjoint_left]
    intro x hx hx'
    have := (slab_iff.mp hx).2
    have := (layer_iff.mp hx').2
    omega
  have he : slab I d ∪ layer I (d+1) = slab I (d+1) := by
    ext
    rw [mem_union,slab_iff,layer_iff,slab_iff,←and_or_left]
    apply and_congr_right
    intro
    omega
  rw [←slab_card,←slab_card,←card_union_of_disjoint hd,he]

/-- If the Hilbert increment is at most d at degree d, it cannot
increase at d+1. Use a subset of the next layer of size exactly one
more than the current layer and lower one coordinate injectively. -/
theorem layer_stop (h : (layer I d).card ≤ d) :
    (layer I (d+1)).card ≤ (layer I d).card := by
  by_contra! he
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq (s:=layer I (d+1)) (Nat.succ_le_of_lt he)
  have hd : ∀ a ∈ S, a.degree = d+1 := fun a ha => (layer_iff.mp (hS ha)).2
  have hi : S.image (drop S) ⊆ layer I d := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    have hx := layer_iff.mp (hS ha)
    apply layer_iff.mpr
    exact ⟨MonomialOrder.degLex.isLowerSet_standardExponents I
      (show drop S a ≤ a from tsub_le_self) hx.1,
      Nat.add_right_cancel (drop_deg ha (by omega) hx.2)⟩
  have ht := card_le_card hi
  rw [card_image_of_injOn (drop_inj S hd),hc] at ht
  omega

end Slim

end
end Koala7054

end SlimLayer7054

section SlimSlope7054

set_option maxHeartbeats 500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Finset
open K1 (K)
open Koala7000.IsolatedJet22J (BaseField Poly4 jetPoint p7000)
open Koala7000.FloorBeforeFrob (hasseZ4 hasseZ4_zero hasseZ4_mul hasCap4_hasseZ4)
open Koala7000.Bezout3Cap (pointKer4)


open Koala7014.Bezout4Cap
open scoped Classical BigOperators

noncomputable section

namespace Slim
open MvPolynomial

variable {L : Type*} [Field L] {I : Ideal (MvPolynomial (Fin 3) L)} {d n m b j : ℕ}

lemma slope_early (hm : m ≤ (layer I (d+1)).card) (hd : m ≤ d+1) :
    m ≤ (layer I d).card := by
  by_contra! hh
  have := layer_stop (I:=I) (d:=d) (by omega)
  omega

lemma layer_later (h : (layer I d).card ≤ d) (hm : d ≤ m) :
    (layer I m).card ≤ (layer I d).card := by
  induction m,hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact (layer_stop (ih.trans (h.trans hm))).trans ih

lemma slope_add (h : (layer I d).card ≤ d) (hm : d ≤ m) (b : ℕ) :
    affineHilbertFunction I (m+b) ≤ affineHilbertFunction I m + b * (layer I d).card := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [←Nat.add_assoc,←layer_step,Nat.succ_mul]
    have hh := layer_later h (m:=m+b+1) (by omega)
    omega

/-- A general lower bound in terms of a terminal increment,
with the first m rows clipped at their own length. -/
theorem slope_lower (hm : m ≤ (layer I d).card) (hd : m ≤ d+1) :
    m*(2*d+3) ≤ 2*affineHilbertFunction I d + m*m := by
  induction d generalizing m with
  | zero =>
    rw [layer_zero] at hm
    interval_cases m <;> omega
  | succ d ih =>
    rw [←layer_step]
    by_cases he : m ≤ d+1
    · have h := ih (slope_early hm he) he
      nlinarith
    · have hme : m = d+2 := by omega
      subst m
      have h := ih (m:=d+1) (slope_early (by omega) le_rfl) (by omega)
      nlinarith

lemma slope_cut {J : Ideal (MvPolynomial (Fin 3) L)}
    [Module.Finite L (MvPolynomial (Fin 3) L ⧸ J)]
    {q : MvPolynomial (Fin 3) L}
    (hp : I.IsPrime) (hi : I ≤ J) (hq : q ∉ I) (hq' : q ∈ J) (hc : q.totalDegree ≤ b)
    (hs : (layer I d).card ≤ d) :
    Module.finrank L (MvPolynomial (Fin 3) L ⧸ J) ≤ b * (layer I d).card := by
  obtain ⟨m,hm⟩ := exists_affineHilbertFunction_eq_finrank J
  have hh := principalCut_affineHilbertFunction_add_le_of_isPrime hp hq hc
    (show b ≤ m+d+b by omega)
  rw [Nat.add_sub_cancel] at hh
  have h0 := affineHilbertFunction_anti
    (sup_le hi ((Ideal.span_singleton_le_iff_mem _).mpr hq')) (m+d+b)
  rw [hm _ (by omega)] at h0
  have hl := slope_add hs (show d ≤ m+d by omega) b
  omega

end Slim

end
end Koala7054

end SlimSlope7054
