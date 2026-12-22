import ProximityPrize.SubmissionLower.BookRectClearOpen7054
import ProximityPrize.SubmissionLower.BookRectAbsoluteSteps7054

set_option autoImplicit false
set_option Elab.async false

section RectRideOrder7054

set_option maxHeartbeats 570000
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
local instance denseRingRideOrder : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}



variable {d₀ w g a₀ b₀ i₀ j₀ : ℕ}

variable {U : System}

def high (J : Ideal Jets5) (e q₀ m : ℕ) (p : Jets5) :=
  ∀ w, wordWt e q₀ w < m → iterateD w p ∈ J

variable {J : Ideal Jets5} {q₀ : ℕ}

lemma step_pos (he : 0 < e) (hq : 0 < q₀) (i : Fin 5) : 0 < stepWt e q₀ i := by
  unfold stepWt;split <;> omega

lemma high.step (h : high J e q₀ m x) (i : Fin 5) : high J e q₀ (m-stepWt e q₀ i) (pderiv i x) := by
  intro w hw
  have hc := h (w++[i]) (by rw [wordWt_append];simp [wordWt] at hw ⊢;omega)
  rwa [iterateD_append,iterateD,iterateD] at hc

lemma high.here (h : high J e q₀ m x) (hm : 0 < m) : x ∈ J := h [] hm

lemma high.first (he : 0 < e) (hq : 0 < q₀) (hx : x ∈ J) : high J e q₀ 1 x := by
  rintro (_ | ⟨i,w⟩) hw
  · exact hx
  · have hp := step_pos he hq i
    simp only [wordWt,List.map_cons,List.sum_cons] at hw
    omega

lemma high.first_q (hq : 0 < q₀) (hqe : q₀ ≤ e) (hx : x ∈ J) : high J e q₀ q₀ x := by
  rintro (_ | ⟨i,w⟩) hw
  · exact hx
  · have hp := stepWt_ge hqe i
    simp only [wordWt,List.map_cons,List.sum_cons] at hw
    omega

lemma high.diff (he : 0 < e) (hq : 0 < q₀) (w : List (Fin 5)) (hx : high J e q₀ (wordWt e q₀ w) x) (y : Jets5) :
    iterateD w (y*x) - y * iterateD w x ∈ J := by
  induction w using List.reverseRecOn generalizing x y with
  | nil => simp [iterateD]
  | append_singleton w i ih =>
    have hi := step_pos he hq i
    have ht : wordWt e q₀ (w++[i]) = wordWt e q₀ w + stepWt e q₀ i := by
      rw [wordWt_append];simp [wordWt]
    have hw : high J e q₀ (wordWt e q₀ w) x := fun v hv => hx v (by omega)
    have ha := hx.step i
    rw [ht,Nat.add_sub_cancel] at ha
    have hh := ih hw (pderiv i y)
    have h0 := J.add_mem hh (J.mul_mem_left (pderiv i y) (hx w (by omega)))
    rw [sub_add_cancel] at h0
    rw [iterateD_append,iterateD_append,iterateD,iterateD,iterateD,iterateD,pderiv_mul,
      iterateD_add,add_sub_assoc]
    exact J.add_mem h0 (ih ha y)

lemma high.mul (h : high J e q₀ m x) (he : 0 < e) (hq : 0 < q₀) (y : Jets5) : high J e q₀ m (y*x) := by
  intro w hw
  exact (J.sub_mem_iff_left (J.mul_mem_left y (h w hw))).mp
    (high.diff he hq w (fun u hu => h u (hu.trans hw)) y)

lemma high.cancel (h : high J e q₀ m (y*x)) (he : 0 < e) (hq : 0 < q₀) (hp : J.IsPrime)
    (hy : y ∉ J) : high J e q₀ m x := by
  suffices ∀ n ≤ m, high J e q₀ n x from this m le_rfl
  intro n
  induction n with
  | zero => intro _ _ h;omega
  | succ n ih =>
    intro hn w hw
    have h1 := high.diff (x:=x) he hq w (fun u hu => ih (by omega) u (by omega)) y
    have h2 := (J.sub_mem_iff_right (h w (by omega))).mp h1
    exact (hp.mem_or_mem h2).resolve_left hy

lemma high.prod (he : 0 < e) (hq : 0 < q₀) (hx : high J e q₀ a x) (hy : high J e q₀ b y) :
    high J e q₀ (a+b) (x*y) := by
  intro w
  induction w using List.reverseRecOn generalizing a b x y with
  | nil =>
    intro hw
    simp only [wordWt,List.map_nil,List.sum_nil] at hw
    by_cases ha : 0 < a
    · exact J.mul_mem_right y (hx.here ha)
    · exact J.mul_mem_left x (hy.here (by omega))
  | append_singleton w i ih =>
    intro hw
    rw [wordWt_append, show wordWt e q₀ [i] = stepWt e q₀ i from by simp [wordWt]] at hw
    rw [iterateD_append,iterateD,iterateD,pderiv_mul,iterateD_add]
    have h1 : iterateD w (pderiv i x * y) ∈ J := by
      by_cases ha : stepWt e q₀ i ≤ a
      · exact ih (hx.step i) hy (by omega)
      · exact (hy.mul he hq (pderiv i x)) w (by omega)
    have h2 : iterateD w (x * pderiv i y) ∈ J := by
      by_cases hb : stepWt e q₀ i ≤ b
      · exact ih hx (hy.step i) (by omega)
      · rw [mul_comm]
        exact (hx.mul he hq (pderiv i y)) w (by omega)
    exact J.add_mem h1 h2

lemma high.pow (hq : 0 < q₀) (hqe : q₀ ≤ e) (hx : x ∈ J) (n : ℕ) : high J e q₀ (q₀*n) (x^n) := by
  induction n with
  | zero => intro _ h;omega
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    exact ih.prod (by omega) hq (high.first_q hq hqe hx)


end Ladder
end Rect

end
end Koala7054

end RectRideOrder7054

section RectRideChange7054

set_option maxHeartbeats 720000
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
local instance denseRingRideChange : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}


open Contact
variable {d₀ w g a₀ b₀ i₀ j₀ : ℕ}

variable {U : System}

open Absolute
open Koala7000.StaticDiff (dX dX_polyJetPoint_0 dX_polyJetPoint_1 dX_pow dX_C dX_zero)
variable {γ : K} {q z : Jets5}

lemma high.swap_ride {q₀ : ℕ} (hq₀ : 0 < q₀) (hqe : q₀ ≤ e) (hq : pderiv 2 q = 0)
    (h : high (liftIdeal (mark M F γ)) e q₀ (m+1) (q^n*z)) :
    high (liftIdeal (mark M F γ)) e q₀ (m+1) ((ride q)^(m/q₀+1)*z) := by
  have he : 0 < e := by omega
  have ht : (mark M F γ).IsPrime := point_prime _ _
  have hp : (liftIdeal (mark M F γ)).IsPrime := Ideal.map_isPrime_of_equiv _
  by_cases hh : q ∈ liftIdeal (mark M F γ)
  · rw [mul_comm]
    have hpow := (high.pow hq₀ hqe (drive hh hq) (m/q₀+1)).mul he hq₀ z
    have hge : m + 1 ≤ q₀ * (m / q₀ + 1) := by
      have := Nat.lt_mul_div_succ m hq₀
      omega
    exact fun w hw => hpow w (hw.trans_le hge)
  exact (h.cancel he hq₀ hp (fun h => hh (hp.mem_of_pow_mem _ h))).mul he hq₀ _

lemma swap_ride {q₀ : ℕ} (hq₀ : 0 < q₀) (hqe : q₀ ≤ e) (hp : W.IsPrime)
    (hb : baseOf (dense M F A (cutBox d₀ w a₀) b₀ e q₀ m) W)
    (hW : liftIdeal W = Ideal.span {q})
    (hE : pderiv 2 q = 0) (hZ : pderiv 1 q ∉ liftIdeal W)
    (hf : f ∈ dense M F A (cutBox d₀ w a₀) b₀ e q₀ m) (hfn : f ≠ 0)
    (h : q^n ∣ pack BaseField f) (hn : 2*(m/q₀+1) ≤ n) : False := by
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  have hz' : pderiv 1 q ≠ 0 := fun he' => hZ (he'.symm ▸ Ideal.zero_mem _)
  have hq : q ≠ 0 := fun e => hz' (by rw [e,map_zero])
  have hprime : Prime q := (Ideal.span_singleton_prime hq).mp (hW ▸ hP)
  obtain ⟨s,hs⟩ := h
  have hne : pack BaseField f ≠ 0 := (pack BaseField).injective.ne (by simpa using hfn)
  have hs0 : s ≠ 0 := right_ne_zero_of_mul (hs ▸ hne)
  obtain ⟨r,hr,hrn⟩ :=
    (hprime.finiteMultiplicity_iff_ne_zero.mpr hs0).exists_eq_pow_mul_and_not_dvd
  have hr0 : r ≠ 0 := fun e => hrn (e ▸ dvd_zero _)
  have hrr : r ∉ liftIdeal W := by rwa [hW,Ideal.mem_span_singleton]
  have h1 : pack BaseField f = q^(n+multiplicity q s)*r := by
    rw [hs,pow_add,mul_assoc,←hr]
  have hx := ride_proper hp hW hE hZ
  have hx0 : ride q ≠ 0 := fun e => hx (e.symm ▸ Ideal.zero_mem _)
  have hr' := sizeTrade hf.1 h1 hq hr0 hx0 hz' (hn.trans (Nat.le_add_right _ _))
  have h2 := hb _ (show (pack BaseField).symm ((ride q)^(m/q₀+1)*r) ∈
      dense M F A (cutBox d₀ w a₀) b₀ e q₀ m from by
    refine ⟨hr',?_⟩
    intro γ hγ z hz
    rw [AlgEquiv.apply_symm_apply]
    have ht : high (liftIdeal (mark M F γ)) e q₀ (m+1) (q^(n+multiplicity q s)*r) := by
      rw [←h1]
      exact fun l hl => hf.2 γ hγ _ (Nat.le_of_lt_succ hl)
    exact ht.swap_ride hq₀ hqe hE z (Nat.lt_succ_of_le hz))
  have h3 := mem_pack.mpr h2
  rw [AlgEquiv.apply_symm_apply] at h3
  exact hrr ((hP.mem_or_mem h3).resolve_left (fun h => hx (hP.mem_of_pow_mem _ h)))


end Ladder
end Rect

end
end Koala7054

end RectRideChange7054

section RectTwinLow7054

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
local instance denseRingTwinLow : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}


open Contact
variable {d₀ w g a₀ b₀ i₀ j₀ : ℕ}

variable {U : System}

open Absolute
open Koala7000.StaticDiff (dX dX_polyJetPoint_0 dX_polyJetPoint_1 dX_pow dX_C dX_zero)
variable {γ : K} {q z : Jets5}

lemma derivative_nonmember {q : Jets5} (hq : pderiv t q ≠ 0) :
    pderiv t q ∉ Ideal.span {q} := by
  intro hm
  obtain ⟨p,he⟩ := Ideal.mem_span_singleton.mp hm
  have hq0 : q ≠ 0 := by intro h;exact hq (by rw [h,map_zero])
  have hp : p ≠ 0 := by intro h;exact hq (by rw [he,h,mul_zero])
  have hd : q.degreeOf t ≠ 0 := fun e => hq (pderiv_eq_zero_of_degreeOf_eq_zero e)
  have hl := degreeOf_pderiv_le_sub_one t q
  rw [he,degreeOf_mul_eq hq0 hp] at hl
  omega

lemma TwinTuned.low {q₀ : ℕ} (h : TwinTuned (dense M F A (cutBox d₀ w a₀) b₀ e q₀ m)
      d₀ w a₀ b₀ g)
    (hp : W.IsPrime) (hd : d5 W = 4)
    (hb : baseOf (dense M F A (cutBox d₀ w a₀) b₀ e q₀ m) W)
    (ha : awake (liftIdeal W)) (hg : g < p7000) (hq₀ : 0 < q₀) (hqe : q₀ ≤ e)
    (hw : w/2 ≤ g) (hm : 2*(m/q₀+1) ≤ g+1) (hsize : d₀+a₀+b₀ < p7000) :
    ∃ q : Jets5, liftIdeal W = Ideal.span {q} ∧ q ≠ 0 ∧
      q.totalDegree < p7000 ∧ q.degreeOf 1 = 0 ∧ q.degreeOf 2 = 0 ∧
      (g+1)*q.degreeOf 0 ≤ d₀ ∧ (g+1)*q.degreeOf 3 ≤ a₀ ∧ (g+1)*q.degreeOf 4 ≤ b₀ := by
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  obtain ⟨q,hq⟩ := height_generator hP hd
  obtain ⟨f,hf,hf',hdv⟩ := h.divide hp hb ha hg hq
  have hN : pack BaseField f ≠ 0 := (pack BaseField).injective.ne (by simpa using hf)
  have h1 : q ∣ pack BaseField f := (dvd_pow_self q (Nat.succ_ne_zero g)).trans hdv
  have hq0 : q ≠ 0 := ne_zero_of_dvd_ne_zero hN h1
  have ht : q.totalDegree < p7000 := by
    obtain ⟨p,hp⟩ := h1
    have hz : p ≠ 0 := by intro he; exact hN (by rw [hp,he,mul_zero])
    have hh := (box_total (h.1.size _ hf')).trans_lt hsize
    rw [hp,totalDegree_mul_of_isDomain hq0 hz] at hh
    omega
  obtain ⟨he₂,_,ho⟩ := h.tight hp hb ha hg hq hw
  refine ⟨q,hq,hq0,ht,?_,he₂,ho⟩
  apply flat ((degreeOf_le_totalDegree q _).trans_lt ht)
  by_contra hn
  exact swap_ride hq₀ hqe hp hb hq (pderiv_eq_zero_of_degreeOf_eq_zero he₂)
    (by rw [hq];exact derivative_nonmember hn) hf' hf hdv hm


end Ladder
end Rect

end
end Koala7054

end RectTwinLow7054

section RectScreenTranslate7054

set_option maxHeartbeats 720000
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


set_option maxSynthPendingDepth 22
set_option synthInstance.maxSize 215
namespace Screen
variable {r s u v : Fin 5} {d D w : ℕ} {z g : Jets5}
open Polynomial (constantCoeff natDegree derivative)

def coord (W : Ideal Jets5) (t i : Fin 5) : Polynomial (Jets5 ⧸ W) :=
  Polynomial.C (Ideal.Quotient.mk W (MvPolynomial.X i)) + if i = t then Polynomial.X else 0

def linemap (W : Ideal Jets5) (t : Fin 5) : Jets5 →ₐ[BaseField] Polynomial (Jets5 ⧸ W) :=
  aeval (coord W t)

lemma line_deg (W : Ideal Jets5) [W.IsPrime] (t : Fin 5) (f : Jets5) :
    natDegree (linemap W t f) ≤ f.totalDegree := by
  let ι := algebraMap BaseField (Jets5 ⧸ W)
  have ht : linemap W t f = aeval (coord W t) (MvPolynomial.map ι f) := by
    induction f using MvPolynomial.induction_on with
    | C a => simp [linemap,ι,Polynomial.algebraMap_eq]
    | add f g hf hg => rw [map_add,hf,hg,map_add,map_add]
    | mul_X f i hf => rw [map_mul,hf,map_mul,map_mul,map_X];simp [linemap]
  rw [ht]
  have hv (i : Fin 5) : natDegree (coord W t i) ≤ 1 := by
    unfold coord
    split <;> exact Polynomial.natDegree_add_le _ _ |>.trans (by simp)
  simpa using MvPolynomial.aeval_natDegree_le (MvPolynomial.map ι f)
    (show (MvPolynomial.map ι f).totalDegree ≤ f.totalDegree from
      Finset.sup_mono (MvPolynomial.support_map_subset ι f)) (coord W t) hv

lemma line_zero (W : Ideal Jets5) (t : Fin 5) (f : Jets5) :
    constantCoeff (linemap W t f) = Ideal.Quotient.mk W f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [linemap,aeval_C,← MvPolynomial.algebraMap_eq,Ideal.Quotient.mk_algebraMap]
    simp [Polynomial.algebraMap_eq]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,map_mul,hf,map_mul,linemap,aeval_X,coord]
    split <;> simp

lemma line_step (W : Ideal Jets5) (t : Fin 5) (f : Jets5) :
    linemap W t (pderiv t f) = derivative (linemap W t f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [linemap,Polynomial.algebraMap_eq]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf =>
    rw [pderiv_mul,map_add,map_mul,map_mul,hf,map_mul,Polynomial.derivative_mul,
      pderiv_X,linemap,aeval_X,coord]
    by_cases hi : i = t <;> simp [hi,Pi.single_apply]

def extend (W : Ideal Jets5) (t : Fin 5) : Ideal Jets5 := RingHom.ker (linemap W t)

lemma under (W : Ideal Jets5) (t : Fin 5) : extend W t ≤ W := by
  intro f hf
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [←line_zero W t,RingHom.mem_ker.mp hf,map_zero]

lemma stable (h : f ∈ extend W t) : pderiv t f ∈ extend W t := by
  apply RingHom.mem_ker.mpr
  rw [line_step,RingHom.mem_ker.mp h,map_zero]

lemma below (h : movingAt W t) : extend W t < W := by
  obtain ⟨p,hp,hp'⟩ := h
  exact lt_of_le_not_ge (under _ _) (fun hh => hp' (under W t (stable (hh hp))))


end Screen
end Rect

end
end Koala7054

end RectScreenTranslate7054

section RectScreenRecover7054

set_option maxHeartbeats 590000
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


set_option maxSynthPendingDepth 22
set_option synthInstance.maxSize 215
namespace Screen
variable {r s u v : Fin 5} {d D w : ℕ} {z g : Jets5}
open Polynomial (constantCoeff natDegree derivative)

lemma extended (hp : W.IsPrime) (t : Fin 5) : (extend W t).IsPrime :=
  RingHom.ker_isPrime _

lemma descend (hp : W.IsPrime) (hf : f ∈ W) (ht : f.totalDegree < p7000)
    (hd : pderiv t f ∈ extend W t) : f ∈ extend W t := by
  apply RingHom.mem_ker.mpr
  have h1 : derivative (linemap W t f) = 0 := by rw [←line_step];exact RingHom.mem_ker.mp hd
  have h2 := (line_deg W t f).trans_lt ht
  ext i
  rw [Polynomial.coeff_zero]
  cases i with
  | zero =>
    exact (line_zero W t f).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hf)
  | succ i =>
    by_cases hi : i+1 ≤ natDegree (linemap W t f)
    · have hn : ((i+1:ℕ) : Jets5 ⧸ W) ≠ 0 := by
        rw [←map_natCast (Ideal.Quotient.mk W)]
        exact fun h => small_cast5 W (Nat.succ_pos i) (hi.trans_lt h2)
          (Ideal.Quotient.eq_zero_iff_mem.mp h)
      have hz := congrArg (fun z : Polynomial (Jets5 ⧸ W) => z.coeff i) h1
      simp only [Polynomial.coeff_derivative,Polynomial.coeff_zero,← Nat.cast_succ] at hz
      exact (mul_eq_zero.mp hz).resolve_right hn
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_not_ge hi)

def allThrough (W : Ideal Jets5) (t : Fin 5) (n : ℕ) (f : Jets5) :=
  ∀ i ≤ n, (pderiv t)^[i] f ∈ W

lemma allThrough.tail (h : allThrough W t (n+1) f) : allThrough W t n (pderiv t f) :=
  fun i hi => h (i+1) (by omega)

lemma allThrough.down (h : allThrough W t (n+1) f) : allThrough W t n f :=
  fun i hi => h i (by omega)

lemma allThrough.here (h : allThrough W t n f) : f ∈ W := h 0 (Nat.zero_le _)

lemma allThrough.project (h : allThrough W t n f) (hp : W.IsPrime)
    (ht : f.totalDegree < p7000) (hd : f.degreeOf t ≤ n) : f ∈ extend W t := by
  induction n generalizing f with
  | zero =>
    apply descend hp h.here ht
    rw [pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero hd)]
    exact Ideal.zero_mem _
  | succ n ih =>
    exact descend hp h.here ht (ih h.tail ((dsmall t f).trans_lt ht)
      ((degreeOf_pderiv_le_sub_one _ _).trans (by omega)))

lemma stable_all (hf : f ∈ extend W t) (i : ℕ) :
    (pderiv t)^[i] f ∈ extend W t := by
  induction i with
  | zero => exact hf
  | succ i ih => rw [Function.iterate_succ_apply'];exact stable ih


end Screen
end Rect

end
end Koala7054

end RectScreenRecover7054

section RectScreenLock7054

set_option maxHeartbeats 590000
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


set_option maxSynthPendingDepth 22
set_option synthInstance.maxSize 215
namespace Screen
variable {r s u v : Fin 5} {d D w : ℕ} {z g : Jets5}
open Polynomial (constantCoeff natDegree derivative)

def Lock (W : Ideal Jets5) (t : Fin 5) :=
  ∀ f ∈ W, (pderiv t f ∈ W ↔ pderiv 2 f ∈ W)

lemma Lock.passes (h : Lock W t)
    (hf : allThrough W t (n+1) f) : allThrough W t n (pderiv 2 f) := by
  intro i hi
  rw [←(commute5 2 t).iterate_right]
  apply (h _ (hf _ (by omega))).mp
  rw [← Function.iterate_succ_apply' (pderiv t) i f]
  exact hf (i+1) (by omega)

lemma Lock.lift (h : Lock W t) (hf : f ∈ W) (he : pderiv 2 f ∈ extend W t) :
    ∀ i : ℕ, (pderiv t)^[i] f ∈ W := by
  intro i
  induction i with
  | zero => exact hf
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    apply (h _ ih).mpr
    rw [(commute5 2 t).iterate_right]
    exact under W t (stable_all he i)

lemma Lock.project (h : Lock W t) (hp : W.IsPrime) (ht : f.totalDegree < p7000)
    (hd : f.degreeOf 2 ≤ n) (hf : allThrough W t n f) : f ∈ extend W t := by
  suffices pderiv 2 f ∈ extend W t from
    allThrough.project (fun i _ => h.lift hf.here this i) hp ht (le_refl _)
  induction n generalizing f with
  | zero =>
    rw [pderiv_eq_zero_of_degreeOf_eq_zero (Nat.eq_zero_of_le_zero hd)]
    exact Ideal.zero_mem _
  | succ n ih =>
    have h1 := h.passes hf
    have h2 := (dsmall 2 f).trans_lt ht
    have h3 := ih h2 ((degreeOf_pderiv_le_sub_one 2 f).trans (by omega)) h1
    exact allThrough.project (fun i _ => h.lift h1.here h3 i) hp h2 (le_refl _)

lemma Lock.invar (h : Lock W t) (hp : W.IsPrime) (ht : f.totalDegree < p7000)
    (hf : f ∈ extend W t) : pderiv 2 f ∈ extend W t := by
  refine allThrough.project ?_ hp ((dsmall 2 f).trans_lt ht) (le_refl _)
  exact h.passes (fun i _ => under W t (stable_all hf i))

lemma static_mem (hp : W.IsPrime) (ht : f.totalDegree < p7000)
    (hf : f ∈ W) (hd : pderiv t f = 0) : f ∈ extend W t := by
  exact descend hp hf ht (hd.symm ▸ Ideal.zero_mem _)


end Screen
end Rect

end
end Koala7054

end RectScreenLock7054

section RectScreenPaper7054

set_option maxHeartbeats 645000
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


set_option maxSynthPendingDepth 22
set_option synthInstance.maxSize 215
namespace Screen
variable {r s u v : Fin 5} {d D w : ℕ} {z g : Jets5}
open Polynomial (constantCoeff natDegree derivative)

open Ladder Absolute

def flip (u v : Fin 5) := u = 3 ∧ v = 4 ∨ u = 4 ∧ v = 3

lemma principal (hp : W.IsPrime) (hd : dim W = 3) (ht : movingAt W t)
    (hf : f ∈ extend W t) (hn : f ≠ 0) :
    ∃ q : Jets5, extend W t = Ideal.span {q} := by
  have hj := extended hp t
  have hlo : ⊥ < extend W t := bot_lt_iff_ne_bot.mpr fun he =>
    hn (Ideal.mem_bot.mp (he ▸ hf))
  have ha := Ideal.height_add_one_le_of_lt_of_isPrime hlo
  have hb := Ideal.height_add_one_le_of_lt_of_isPrime (below ht)
  rw [height_jet hp hd] at hb
  have hw : (extend W t).height = 1 := by
    have h1 : (1:ℕ∞) ≤ (extend W t).height := le_trans (by simp) ha
    apply le_antisymm _ h1
    exact (ENat.add_le_add_iff_right (by simp : (1:ℕ∞) ≠ ⊤)).mp hb
  exact (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hw).principal

lemma gen_static (hp : W.IsPrime) (hl : Lock W v)
    (hq : extend W v = Ideal.span {q}) (hd : q.totalDegree < p7000) :
    pderiv 2 q = 0 ∧ pderiv v q = 0 := by
  have hm : q ∈ extend W v := hq.symm ▸ Ideal.mem_span_singleton_self q
  constructor
  · by_contra he
    exact derivative_nonmember he (hq ▸ hl.invar hp hd hm)
  · by_contra he
    exact derivative_nonmember he (hq ▸ stable hm)

lemma gen_live (hp : W.IsPrime) (hl : Lock W v)
    (hq : extend W v = Ideal.span {q}) (hd : q.totalDegree < p7000)
    (hs : q ≠ 0) (hm : OpenThree W) : pderiv 1 q ∉ W := by
  obtain ⟨he,hv⟩ := gen_static hp hl hq hd
  have hz : pderiv 1 q ≠ 0 :=
    fun hh => hm q hs hd hh he (under W v (hq.symm ▸ Ideal.mem_span_singleton_self q))
  intro hw
  have hz' : pderiv v (pderiv 1 q) = 0 := by rw [commute5 v 1 q,hv,map_zero]
  exact derivative_nonmember hz (hq ▸ static_mem hp ((dsmall 1 q).trans_lt hd) hw hz')

lemma gen_across (ha : Axes W x y) (h₃ : dim W = 3) (hl : Lock W v) (hu : flip u v)
    (hq : extend W v = Ideal.span {q}) (hd : q.totalDegree < p7000)
    (hs : q ≠ 0) (hm : OpenThree W) : movingAt (extend W v) u := by
  have hmem : q ∈ extend W v := hq.symm ▸ Ideal.mem_span_singleton_self q
  have hp := ha.prime
  have hv := (gen_static hp hl hq hd).2
  refine ⟨_,hmem,fun h => gen_live hp hl hq hd hs hm ?_⟩
  have hf := under W v h
  have hw := under W v hmem
  have hh : pderiv v q ∈ W := hv.symm ▸ Ideal.zero_mem W
  rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ha.singular h₃ hw hf hh 1
  · exact ha.singular h₃ hw hh hf 1

lemma ride_const (hv : pderiv v q = 0) (hu : flip u v) : pderiv v (ride q) = 0 := by
  have h1 : (1:Fin 5) ≠ v := by rcases hu with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have h2 : (2:Fin 5) ≠ v := by rcases hu with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have ht : (pderiv v) (2:Jets5) = 0 := by rw [←one_add_one_eq_two,map_add];simp
  rw [ride,map_add,map_add,←changeX_apply,commuteX v q,hv,map_zero]
  rw [pderiv_mul,pderiv_mul,pderiv_mul,commute5 v 0 q,commute5 v 1 q,hv]
  simp [pderiv_X_of_ne h1,pderiv_X_of_ne h2,ht]

lemma ride_out (hp : W.IsPrime) (hl : Lock W v) (hu : flip u v)
    (hq : extend W v = Ideal.span {q}) (hd : q.totalDegree < p7000)
    (hs : q ≠ 0) (hm : OpenThree W) : ride q ∉ W := by
  obtain ⟨he,hv⟩ := gen_static hp hl hq hd
  intro hh
  have h1 := (hl _ hh).mp ((ride_const hv hu).symm ▸ Ideal.zero_mem W)
  rw [ride_e he] at h1
  have hc : (2:Jets5) ∉ W := by simpa using (small_cast5 W (n:=2) (by decide) (by decide))
  exact (hp.mem_or_mem h1).elim hc (gen_live hp hl hq hd hs hm)

end Screen
end Rect

end
end Koala7054

end RectScreenPaper7054

section RectScreenAcross7054

set_option maxHeartbeats 590000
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


set_option maxSynthPendingDepth 22
set_option synthInstance.maxSize 215
namespace Screen
variable {r s u v : Fin 5} {d D w : ℕ} {z g : Jets5}
open Polynomial (constantCoeff natDegree derivative)

open Ladder
variable {d₀ a₀ b₀ e : ℕ}

lemma iter_fixed (ht : pderiv t q = 0) (i : ℕ) (x : Jets5) :
    (pderiv t)^[i] (q*x) = q * (pderiv t)^[i] x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,pderiv_mul,ht,zero_mul,zero_add]

lemma iter_size (t r : Fin 5) (i : ℕ) (x : Jets5) :
    ((pderiv t)^[i] x).degreeOf r ≤ x.degreeOf r := by
  induction i generalizing x with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    apply (ih _).trans
    rw [degreeOf_eq_sup,degreeOf_eq_sup]
    refine Finset.sup_le fun a ha => ?_
    rw [mem_support_iff,coeff_pderiv] at ha
    have ht := mem_support_iff.mpr (left_ne_zero_of_mul ha)
    exact (show a r ≤ (a + Finsupp.single t 1 : Index5) r by rw [Finsupp.add_apply];omega).trans
      (Finset.le_sup (f:=fun m : Index5 => m r) ht)

lemma iter_total (t : Fin 5) (i : ℕ) (x : Jets5) :
    ((pderiv t)^[i] x).totalDegree ≤ x.totalDegree := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [Function.iterate_succ_apply'];exact (dsmall _ _).trans ih

def grid5 (W : Ideal Jets5) (u v : Fin 5) (m : ℕ) (f : Jets5) :=
  ∀ i ≤ m, allThrough W v m ((pderiv u)^[i] f)

lemma grid5.lift (h : grid5 W u v m f) (hp : W.IsPrime) (hl : Lock W v)
    (ht : f.totalDegree < p7000) (hd : f.degreeOf 2 ≤ m) :
    allThrough (extend W v) u m f :=
  fun i hi => hl.project hp ((iter_total u i f).trans_lt ht) ((iter_size u 2 i f).trans hd) (h i hi)

lemma grid5.power (h : grid5 W u v m f) (ha : Axes W x y) (h₃ : dim W = 3)
    (hl : Lock W v) (hu : flip u v) (hm : OpenThree W) (hn : m < p7000)
    (ht : f.totalDegree < p7000) (hd : f.degreeOf 2 ≤ m) (hf : f ≠ 0) :
    ∃ q : Jets5, extend W v = Ideal.span {q} ∧ q ≠ 0 ∧ q.totalDegree < p7000 ∧ q^(m+1) ∣ f := by
  have hp := ha.prime
  have hc := h.lift hp hl ht hd
  have hv : movingAt W v := by
    rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,ha.ymem,ha.vy⟩
    · exact ⟨_,ha.xmem,ha.zx⟩
  obtain ⟨q,hq⟩ := principal hp h₃ hv hc.here hf
  have hdv : q ∣ f := Ideal.mem_span_singleton.mp (hq ▸ hc.here)
  have hq0 := ne_zero_of_dvd_ne_zero hf hdv
  have hsmall : q.totalDegree < p7000 := by
    obtain ⟨p,rfl⟩ := hdv
    rw [totalDegree_mul_of_isDomain hq0 (right_ne_zero_of_mul hf)] at ht
    omega
  have hmu := gen_across ha h₃ hl hu hq hsmall hq0 hm
  exact ⟨q,hq,hq0,hsmall,hyper_pow (extended hp _) hq hmu hn (fun i hi => hc i (by omega))⟩


end Screen
end Rect

end
end Koala7054

end RectScreenAcross7054

section RectScreenPass7054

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
local instance denseRingScreenPass : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}


open Contact Screen
variable {r v : Fin 5} {d₀ w a₀ b₀ g : ℕ} {q z : Jets5}

def agrees (U : System) (y : Jets5) := ∃ f ∈ U, pack BaseField f = y

lemma agrees.atBase {U : System} (h : agrees U y) (hb : baseOf U W) :
    y ∈ liftIdeal W := by
  obtain ⟨f,hf,rfl⟩ := h
  exact mem_pack.mpr (hb f hf)

lemma agrees.peel {q₀ : ℕ} (h : agrees (dense M F A (cutBox d₀ w a₀) b₀ e q₀ m) (q^n*z))
    (hb : baseOf (dense M F A (cutBox d₀ w a₀) b₀ e q₀ m) W) (hp : W.IsPrime)
    (hq₀ : 0 < q₀) (hqe : q₀ ≤ e) (hn : 2*(m/q₀+1) ≤ n) (hq : q ≠ 0)
    (h₂ : pderiv 2 q = 0) (h₁ : pderiv 1 q ∉ liftIdeal W)
    (hc : ride q ∉ liftIdeal W) : z ∈ liftIdeal W := by
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  obtain ⟨f,hf,hf'⟩ := h
  by_cases hz : z = 0
  · exact hz.symm ▸ Ideal.zero_mem _
  have hh := sizeTrade hf.1 hf' hq hz (fun h => hc (h.symm ▸ Ideal.zero_mem _))
    (fun h => h₁ (h.symm ▸ Ideal.zero_mem _)) hn
  have ha : agrees (dense M F A (cutBox d₀ w a₀) b₀ e q₀ m) ((ride q)^(m/q₀+1)*z) := by
    refine ⟨_,⟨hh,?_⟩,AlgEquiv.apply_symm_apply _ _⟩
    intro γ hγ l hl
    rw [AlgEquiv.apply_symm_apply]
    have ht : high (liftIdeal (mark M F γ)) e q₀ (m+1) (q^n*z) := by
      rw [←hf']
      exact fun a ht => hf.2 γ hγ _ (Nat.le_of_lt_succ ht)
    exact ht.swap_ride hq₀ hqe h₂ l (Nat.lt_succ_of_le hl)
  exact (hP.mem_or_mem (ha.atBase hb)).resolve_left (fun h => hc (hP.mem_of_pow_mem _ h))

lemma agrees.peelAll {q₀ : ℕ}
    (h : ∀ i ≤ g, agrees (dense M F A (cutBox d₀ w a₀) b₀ e q₀ m)
      ((pderiv v)^[i] (q^n*z)))
    (hb : baseOf (dense M F A (cutBox d₀ w a₀) b₀ e q₀ m) W) (hp : W.IsPrime)
    (hq₀ : 0 < q₀) (hqe : q₀ ≤ e) (hn : 2*(m/q₀+1) ≤ n)
    (hu : Screen.flip t v) (hl : Lock (liftIdeal W) v) (hm : OpenThree (liftIdeal W))
    (hW : extend (liftIdeal W) v = Ideal.span {q}) (hq : q ≠ 0) (hd : q.totalDegree < p7000) :
    allThrough (liftIdeal W) v g z := by
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  obtain ⟨h₂,hv⟩ := gen_static hP hl hW hd
  have hpow : pderiv v (q^n) = 0 := by rw [pderiv_pow,hv];simp
  intro i hi
  have ht := h i hi
  rw [iter_fixed hpow] at ht
  exact ht.peel hb hp hq₀ hqe hn hq h₂ (gen_live hP hl hW hd hq hm) (ride_out hP hl hu hW hd hq hm)


end Ladder
end Rect

end
end Koala7054

end RectScreenPass7054

section RectScreenAway7054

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
namespace Ladder
local instance denseRingScreenAway : CommRing Poly5 := inferInstance
variable {u del} {M : P1.ModelAt 35523 u del} {Γ : Finset K} {F : P1.FamilyAt 178846 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l e : ℕ} {W V : Ideal Poly5} {A : Finset K}
variable {x y p : Jets5} {t : Fin 5} {R₀ : Ramp}


open Contact Screen
variable {r v : Fin 5} {d₀ w a₀ b₀ g : ℕ} {q z : Jets5}

lemma gridOf {U : System} (h : Tuned U d₀ w a₀ b₀ g g)
    (hu : Screen.flip t v) (hb : baseOf U W) :
    ∃ f ∈ U, f ≠ 0 ∧ grid5 (liftIdeal W) t v g (pack BaseField f) ∧
      ∀ j ≤ g, agrees U ((pderiv v)^[j] (pack BaseField f)) := by
  obtain ⟨f,hn,hf,hh⟩ := h.sample
  have ha (i j : ℕ) (hi : i ≤ g) (hj : j ≤ g) :
      agrees U ((pderiv v)^[j] ((pderiv t)^[i] (pack BaseField f))) := by
    rcases hu with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [(commute5 4 3).iterate_iterate]
      exact hh i hi j hj
    · exact hh j hj i hi
  exact ⟨f,hf,hn,fun i hi j hj => (ha i j hi hj).atBase hb,fun j hj => ha 0 j (Nat.zero_le _) hj⟩

lemma Tuned.avoid_lock {q₀ : ℕ} (h : Tuned (dense M F A (cutBox d₀ w a₀) b₀ e q₀ m)
      d₀ w a₀ b₀ g g)
    (hp : W.IsPrime) (ha : Axes (liftIdeal W) x y) (h₃ : d5 W = 3)
    (hu : Screen.flip t v) (hl : Lock (liftIdeal W) v) (hm : OpenThree (liftIdeal W))
    (hq₀ : 0 < q₀) (hqe : q₀ ≤ e) (hn : 2*(m/q₀+1) ≤ g+1) (hg : g < p7000) (hw : w/2 ≤ g)
    (hd : d₀+a₀+b₀ < p7000) : ¬baseOf (dense M F A (cutBox d₀ w a₀) b₀ e q₀ m) W := by
  intro hb
  obtain ⟨f,hf,hf0,hgrid,hj⟩ := gridOf h hu hb
  have hs := (box_total (h.size _ hf)).trans_lt hd
  have hE : (pack BaseField f).degreeOf 2 ≤ g := by
    rw [degreeOf_eq_sup]
    exact Finset.sup_le fun _ h₀ => (box5 (h.size _ hf) h₀).2.1.trans hw
  have hNe : pack BaseField f ≠ 0 := (pack BaseField).injective.ne (by simpa using hf0)
  obtain ⟨q,hq,hq0,hqsmall,hdv⟩ := hgrid.power ha h₃ hl hu hm hg hs hE hNe
  have hpr := extended ha.prime v
  have hprime : Prime q := (Ideal.span_singleton_prime hq0).mp (hq ▸ hpr)
  obtain ⟨a,ha'⟩ := hdv
  have ha₀ : a ≠ 0 := right_ne_zero_of_mul (ha' ▸ hNe)
  obtain ⟨s,hs',hsn⟩ :=
    (hprime.finiteMultiplicity_iff_ne_zero.mpr ha₀).exists_eq_pow_mul_and_not_dvd
  have hs0 : s ≠ 0 := right_ne_zero_of_mul (hs' ▸ ha₀)
  have hh : pack BaseField f = q^(g+1+multiplicity q a)*s := by rw [ha',pow_add q (g+1),mul_assoc,←hs']
  rw [hh] at hj hE hs
  have ht := agrees.peelAll hj hb hp hq₀ hqe (hn.trans (Nat.le_add_right _ _)) hu hl hm hq hq0 hqsmall
  rw [totalDegree_mul_of_isDomain (pow_ne_zero _ hq0) hs0] at hs
  rw [degreeOf_mul_eq (pow_ne_zero _ hq0) hs0] at hE
  have hout := hl.project ha.prime (by omega : s.totalDegree < p7000) (by omega : s.degreeOf 2 ≤ g) ht
  exact hsn (Ideal.mem_span_singleton.mp (hq ▸ hout))


end Ladder
end Rect

end
end Koala7054

end RectScreenAway7054
