import ProximityPrize.SubmissionLower.UltraPhysicalStrong
import ProximityPrize.SubmissionLower.BookRectMetricLineFit7054
import ProximityPrize.SubmissionLower.BookRectAbsoluteSteps7054

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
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
open Absolute

variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
variable {C : Class4} {f r s : Poly5} {m n b a k j d l ss tt : ℕ}
variable {W V : Ideal Poly5} {A : Finset K} {R₀ : Ramp}

open Contact Screen
open Koala7000.StaticDiff (dX dX_polyJetPoint_0 dX_polyJetPoint_1 dX_pow dX_C dX_zero)
variable {d₀ w g a₀ b₀ i₀ j₀ : ℕ} {x y p q z : Jets5} {J : Ideal Jets5}
variable {γ : K} {t v : Fin 5}

def highFrac (J : Ideal Jets5) (ss tt m : ℕ) (p : Jets5) :=
  ∀ w, wordWtFrac ss tt w < m → iterateD w p ∈ J

variable {J : Ideal Jets5}

lemma stepWtFrac_pos (htt : 0 < tt) (hrat : tt ≤ ss) (i : Fin 5) :
    0 < stepWtFrac ss tt i := by unfold stepWtFrac;split <;> omega

lemma highFrac.step (h : highFrac J ss tt m x) (i : Fin 5) : highFrac J ss tt (m-stepWtFrac ss tt i) (pderiv i x) := by
  intro w hw
  have hc := h (w++[i]) (by rw [wordWtFrac_append];simp [wordWtFrac] at hw ⊢;omega)
  rwa [iterateD_append,iterateD,iterateD] at hc

lemma highFrac.here (h : highFrac J ss tt m x) (hm : 0 < m) : x ∈ J := h [] hm

lemma highFrac.first (htt : 0 < tt) (hrat : tt ≤ ss) (hx : x ∈ J) : highFrac J ss tt 1 x := by
  rintro (_ | ⟨i,w⟩) hw
  · exact hx
  · have hp := stepWtFrac_pos htt hrat i
    simp only [wordWtFrac,List.map_cons,List.sum_cons] at hw
    omega

lemma highFrac.diff (htt : 0 < tt) (hrat : tt ≤ ss) (w : List (Fin 5)) (hx : highFrac J ss tt (wordWtFrac ss tt w) x) (y : Jets5) :
    iterateD w (y*x) - y * iterateD w x ∈ J := by
  induction w using List.reverseRecOn generalizing x y with
  | nil => simp [iterateD]
  | append_singleton w i ih =>
    have hi := stepWtFrac_pos htt hrat i
    have ht : wordWtFrac ss tt (w++[i]) = wordWtFrac ss tt w + stepWtFrac ss tt i := by
      rw [wordWtFrac_append];simp [wordWtFrac]
    have hw : highFrac J ss tt (wordWtFrac ss tt w) x := fun v hv => hx v (by omega)
    have ha := hx.step i
    rw [ht,Nat.add_sub_cancel] at ha
    have hh := ih hw (pderiv i y)
    have h0 := J.add_mem hh (J.mul_mem_left (pderiv i y) (hx w (by omega)))
    rw [sub_add_cancel] at h0
    rw [iterateD_append,iterateD_append,iterateD,iterateD,iterateD,iterateD,pderiv_mul,
      iterateD_add,add_sub_assoc]
    exact J.add_mem h0 (ih ha y)

lemma highFrac.mul (h : highFrac J ss tt m x) (htt : 0 < tt) (hrat : tt ≤ ss) (y : Jets5) : highFrac J ss tt m (y*x) := by
  intro w hw
  exact (J.sub_mem_iff_left (J.mul_mem_left y (h w hw))).mp
    (highFrac.diff htt hrat w (fun u hu => h u (hu.trans hw)) y)

lemma highFrac.cancel (h : highFrac J ss tt m (y*x)) (htt : 0 < tt) (hrat : tt ≤ ss) (hp : J.IsPrime)
    (hy : y ∉ J) : highFrac J ss tt m x := by
  suffices ∀ n ≤ m, highFrac J ss tt n x from this m le_rfl
  intro n
  induction n with
  | zero => intro _ _ h;omega
  | succ n ih =>
    intro hn w hw
    have h1 := highFrac.diff (x:=x) htt hrat w (fun u hu => ih (by omega) u (by omega)) y
    have h2 := (J.sub_mem_iff_right (h w (by omega))).mp h1
    exact (hp.mem_or_mem h2).resolve_left hy

lemma highFrac.swap_ride (htt : 0 < tt) (hrat : tt ≤ ss) (hq : pderiv 2 q = 0)
    (h : highFrac (liftIdeal (mark M F γ)) ss tt (tt*m+1) (q^n*z)) :
    highFrac (liftIdeal (mark M F γ)) ss tt (tt*m+1) ((ride q)^(m+1)*z) := by
  have ht : (mark M F γ).IsPrime := point_prime _ _
  have hp : (liftIdeal (mark M F γ)).IsPrime := Ideal.map_isPrime_of_equiv _
  by_cases hh : q ∈ liftIdeal (mark M F γ)
  · rw [mul_comm ((ride q)^(m+1)) z]
    intro w hw
    have hw' : wordWt 1 w < m+1 := by
      apply Nat.lt_succ_of_le
      exact Nat.le_of_mul_le_mul_left ((wordWtFrac_one_le hrat w).trans (Nat.le_of_lt_succ hw)) htt
    have hc : high (liftIdeal (mark M F γ)) 1 (m+1) ((ride q)^(m+1)) := high.pow (by decide) (drive hh hq) _
    exact (hc.mul (by decide) z) _ hw'
  exact (h.cancel htt hrat hp (fun h => hh (hp.mem_of_pow_mem _ h))).mul htt hrat _

lemma swap_rideFrac (htt : 0 < tt) (hrat : tt ≤ ss) (hp : W.IsPrime)
    (hb : baseOf (denseFrac M F A (cutBox d₀ w a₀) b₀ ss tt (tt*m)) W)
    (hW : liftIdeal W = Ideal.span {q})
    (hE : pderiv 2 q = 0) (hZ : pderiv 1 q ∉ liftIdeal W)
    (hf : f ∈ denseFrac M F A (cutBox d₀ w a₀) b₀ ss tt (tt*m)) (hfn : f ≠ 0)
    (h : q^n ∣ pack BaseField f) (hn : 2*(m+1) ≤ n) : False := by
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
  have h2 := hb _ (show (pack BaseField).symm ((ride q)^(m+1)*r) ∈
      denseFrac M F A (cutBox d₀ w a₀) b₀ ss tt (tt*m) from by
    refine ⟨hr',?_⟩
    intro γ hγ z hz
    rw [AlgEquiv.apply_symm_apply]
    have ht : highFrac (liftIdeal (mark M F γ)) ss tt (tt*m+1) (q^(n+multiplicity q s)*r) := by
      rw [←h1]
      exact fun l hl => hf.2 γ hγ _ (Nat.le_of_lt_succ hl)
    exact ht.swap_ride htt hrat hE z (Nat.lt_succ_of_le hz))
  have h3 := mem_pack.mpr h2
  rw [AlgEquiv.apply_symm_apply] at h3
  exact hrr ((hP.mem_or_mem h3).resolve_left (fun h => hx (hP.mem_of_pow_mem _ h)))

lemma TwinTuned.lowFrac (h : TwinTuned (denseFrac M F A (cutBox d₀ w a₀) b₀ ss tt (tt*m))
      d₀ w a₀ b₀ g)
    (hp : W.IsPrime) (hd : d5 W = 4)
    (hb : baseOf (denseFrac M F A (cutBox d₀ w a₀) b₀ ss tt (tt*m)) W)
    (ha : awake (liftIdeal W)) (hg : g < p7000) (htt : 0 < tt) (hrat : tt ≤ ss)
    (hw : w/2 ≤ g) (hm : 2*(m+1) ≤ g+1) (hsize : d₀+a₀+b₀ < p7000) :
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
  exact swap_rideFrac htt hrat hp hb hq (pderiv_eq_zero_of_degreeOf_eq_zero he₂)
    (by rw [hq];exact derivative_nonmember hn) hf' hf hdv hm

lemma agrees.peelFrac (h : agrees (denseFrac M F A (cutBox d₀ w a₀) b₀ ss tt (tt*m)) (q^n*z))
    (hb : baseOf (denseFrac M F A (cutBox d₀ w a₀) b₀ ss tt (tt*m)) W) (hp : W.IsPrime)
    (htt : 0 < tt) (hrat : tt ≤ ss) (hn : 2*(m+1) ≤ n) (hq : q ≠ 0)
    (h₂ : pderiv 2 q = 0) (h₁ : pderiv 1 q ∉ liftIdeal W)
    (hc : ride q ∉ liftIdeal W) : z ∈ liftIdeal W := by
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  obtain ⟨f,hf,hf'⟩ := h
  by_cases hz : z = 0
  · exact hz.symm ▸ Ideal.zero_mem _
  have hh := sizeTrade hf.1 hf' hq hz (fun h => hc (h.symm ▸ Ideal.zero_mem _))
    (fun h => h₁ (h.symm ▸ Ideal.zero_mem _)) hn
  have ha : agrees (denseFrac M F A (cutBox d₀ w a₀) b₀ ss tt (tt*m)) ((ride q)^(m+1)*z) := by
    refine ⟨_,⟨hh,?_⟩,AlgEquiv.apply_symm_apply _ _⟩
    intro γ hγ l hl
    rw [AlgEquiv.apply_symm_apply]
    have ht : highFrac (liftIdeal (mark M F γ)) ss tt (tt*m+1) (q^n*z) := by
      rw [←hf']
      exact fun a ht => hf.2 γ hγ _ (Nat.le_of_lt_succ ht)
    exact ht.swap_ride htt hrat h₂ l (Nat.lt_succ_of_le hl)
  exact (hP.mem_or_mem (ha.atBase hb)).resolve_left (fun h => hc (hP.mem_of_pow_mem _ h))

lemma agrees.peelAllFrac
    (h : ∀ i ≤ g, agrees (denseFrac M F A (cutBox d₀ w a₀) b₀ ss tt (tt*m))
      ((pderiv v)^[i] (q^n*z)))
    (hb : baseOf (denseFrac M F A (cutBox d₀ w a₀) b₀ ss tt (tt*m)) W) (hp : W.IsPrime)
    (htt : 0 < tt) (hrat : tt ≤ ss) (hn : 2*(m+1) ≤ n)
    (hu : Screen.flip t v) (hl : Lock (liftIdeal W) v) (hm : OpenThree (liftIdeal W))
    (hW : extend (liftIdeal W) v = Ideal.span {q}) (hq : q ≠ 0) (hd : q.totalDegree < p7000) :
    allThrough (liftIdeal W) v g z := by
  have hP : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  obtain ⟨h₂,hv⟩ := gen_static hP hl hW hd
  have hpow : pderiv v (q^n) = 0 := by rw [pderiv_pow,hv];simp
  intro i hi
  have ht := h i hi
  rw [iter_fixed hpow] at ht
  exact ht.peelFrac hb hp htt hrat hn hq h₂ (gen_live hP hl hW hd hq hm) (ride_out hP hl hu hW hd hq hm)

lemma Tuned.avoid_lockFrac (h : Tuned (denseFrac M F A (cutBox d₀ w a₀) b₀ ss tt (tt*m))
      d₀ w a₀ b₀ g g)
    (hp : W.IsPrime) (ha : Axes (liftIdeal W) x y) (h₃ : d5 W = 3)
    (hu : Screen.flip t v) (hl : Lock (liftIdeal W) v) (hm : OpenThree (liftIdeal W))
    (htt : 0 < tt) (hrat : tt ≤ ss) (hn : 2*(m+1) ≤ g+1) (hg : g < p7000) (hw : w/2 ≤ g)
    (hd : d₀+a₀+b₀ < p7000) : ¬baseOf (denseFrac M F A (cutBox d₀ w a₀) b₀ ss tt (tt*m)) W := by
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
  have ht := agrees.peelAllFrac hj hb hp htt hrat (hn.trans (Nat.le_add_right _ _)) hu hl hm hq hq0 hqsmall
  rw [totalDegree_mul_of_isDomain (pow_ne_zero _ hq0) hs0] at hs
  rw [degreeOf_mul_eq (pow_ne_zero _ hq0) hs0] at hE
  have hout := hl.project ha.prime (by omega : s.totalDegree < p7000) (by omega : s.degreeOf 2 ≤ g) ht
  exact hsn (Ideal.mem_span_singleton.mp (hq ▸ hout))

theorem Tuned.awayFrac (h : Tuned (denseFrac M F A (cutBox d₀ w a₀) b₀ ss tt (tt*m))
      d₀ w a₀ b₀ g g)
    (hp : W.IsPrime) (ha : Axes (liftIdeal W) x y) (h₃ : d5 W = 3)
    (ht : movingAt (liftIdeal W) 2) (hm : OpenThree (liftIdeal W))
    (htt : 0 < tt) (hrat : tt ≤ ss) (hn : 2*(m+1) ≤ g+1) (hg : g < p7000) (hw : w ≤ g+g)
    (hd : d₀+a₀+b₀ < p7000) : ¬baseOf (denseFrac M F A (cutBox d₀ w a₀) b₀ ss tt (tt*m)) W := by
  have hw' : w/2 ≤ g := by omega
  rcases Screen.fork ha h₃ ht with hs|⟨u,v,hu,hl⟩
  · exact h.clear hd hw hw' hw' hs hm
  · exact h.avoid_lockFrac hp ha h₃ hu hl hm htt hrat hn hg hw' hd

theorem Tuned.no_peakFrac (h : Tuned (denseFrac M F A (cutBox d₀ w a₀) b₀ ss tt (tt*m))
      d₀ w a₀ b₀ g g)
    (hp : W.IsPrime) (h₃ : d5 W = 3)
    (htt : 0 < tt) (hrat : tt ≤ ss) (hn : 2*(m+1) ≤ g+1) (hg : g < p7000) (hw : w ≤ g+g)
    (hd : d₀+a₀+b₀ < p7000)
    (hb : baseOf (denseFrac M F A (cutBox d₀ w a₀) b₀ ss tt (tt*m)) W) :
    (¬∃ x y, Axes (liftIdeal W) x y) ∨ (¬movingAt (liftIdeal W) 2) ∨
    ¬ OpenThree (liftIdeal W) := by
  by_contra! hh
  obtain ⟨⟨x,y,ha⟩,ht,hm⟩ := hh
  exact h.awayFrac hp ha h₃ ht hm htt hrat hn hg hw hd hb

end Ladder
end Rect
end
end Koala7054
