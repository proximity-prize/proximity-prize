import ProximityPrize.SubmissionLower.RankSpace7066
import ProximityPrize.SubmissionLower.UltraPhysicalRide

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054.Layer.Two
noncomputable section

open Finset Module MvPolynomial
open scoped Classical BigOperators
open K1 (K)
open Koala7000.IsolatedJet22J (Poly4 BaseField p7000)
open Koala7014.Bezout4Cap
open Koala7044.Five Koala7044.Seed Koala7049.Lift
open Rect Rect.Ladder Rect.Ladder.LocalCount Rect.Ladder.Route
open Absolute

variable {u del} {M : P1.ModelAt 35619 u del} {Γ : Finset K} {F : P1.FamilyAt 178798 M Γ}
variable {D w A B ss tt T i k n : ℕ} {W : Ideal Poly5} {x y q : Jets5} {f : Poly5}

def geo (j : Index5) := j 0+j 1+j 2
def wt (j : Index5) := j 1+2*j 2
def tagZ (j : Index5) := j 3
def tagV (j : Index5) := j 4

lemma geo_add : additive5 geo := by intro a b;simp only [geo,Finsupp.add_apply];omega
lemma wt_add : additive5 wt := by intro a b;simp only [wt,Finsupp.add_apply];omega
lemma tagZ_add : additive5 tagZ := by intro a b;exact Finsupp.add_apply _ _ _
lemma tagV_add : additive5 tagV := by intro a b;exact Finsupp.add_apply _ _ _

def fits (D w A B : ℕ) (q : Jets5) :=
  peak5 geo q ≤ D ∧ peak5 wt q ≤ w ∧ peak5 tagZ q ≤ A ∧ peak5 tagV q ≤ B

lemma fits_of (hf : f ∈ box D w A B) : fits D w A B (pack BaseField f) := by
  have h : Size f (cutBox D w A) B := hf
  exact ⟨Finset.sup_le fun _ hi => (box5 h hi).1,Finset.sup_le fun _ hi => (box5 h hi).2.2.1,
    Finset.sup_le fun _ hi => (box5 h hi).2.2.2.1,Finset.sup_le fun _ hi => (box5 h hi).2.2.2.2⟩

lemma fits.member (h : fits D w A B q) : (pack BaseField).symm q ∈ box D w A B := by
  apply unbox
  intro a ha
  exact ⟨(peak5.self (φ:=geo) ha).trans h.1,(peak5.self (φ:=wt) ha).trans h.2.1,
    (peak5.self (φ:=tagZ) ha).trans h.2.2.1,(peak5.self (φ:=tagV) ha).trans h.2.2.2⟩

lemma fits.pow_mul (hx : x ≠ 0) (hy : y ≠ 0) (h : fits D w A B (x^i*y)) :
    i*peak5 geo x + peak5 geo y ≤ D ∧ i*peak5 wt x + peak5 wt y ≤ w ∧
      i*peak5 tagZ x + peak5 tagZ y ≤ A ∧ i*peak5 tagV x + peak5 tagV y ≤ B := by
  unfold fits at h
  simpa only [peak5.prod geo_add (pow_ne_zero i hx) hy,peak5.pow geo_add hx,
    peak5.prod wt_add (pow_ne_zero i hx) hy,peak5.pow wt_add hx,
    peak5.prod tagZ_add (pow_ne_zero i hx) hy,peak5.pow tagZ_add hx,
    peak5.prod tagV_add (pow_ne_zero i hx) hy,peak5.pow tagV_add hx] using h

lemma geo_pos (h : 1 ≤ peak5 wt x) : 1 ≤ peak5 geo x := by
  by_contra! hz
  have h0 : peak5 wt x ≤ 0 := by
    apply Finset.sup_le
    intro j hj
    have h1 := (peak5.self (φ:=geo) hj).trans_lt hz
    unfold geo at h1
    unfold wt
    omega
  omega

lemma wt_flat (h : peak5 wt x < 2) : pderiv 2 x = 0 := by
  by_contra he
  obtain ⟨j,hj,hp⟩ := nonempty_d he
  have hk := (peak5.self (φ:=wt) hj).trans_lt h
  unfold wt at hk
  omega

lemma wt_live (h : peak5 wt x = 1) : pderiv 1 x ≠ 0 := by
  intro h1
  have hd : x.degreeOf 1 ≤ 1 := by
    rw [degreeOf_eq_sup]
    apply Finset.sup_le
    intro j hj
    exact (Nat.le_add_right _ _).trans ((peak5.self (φ:=wt) hj).trans_eq h)
  have hd0 := flat (hd.trans_lt (by decide : 1 < p7000)) h1
  have hz : peak5 wt x ≤ 0 := by
    apply Finset.sup_le
    intro j hj
    have hu : j 1 ≤ x.degreeOf 1 := by rw [degreeOf_eq_sup];exact Finset.le_sup (f:=fun m : Index5 => m 1) hj
    have hv := (peak5.self (φ:=wt) hj).trans_eq h
    unfold wt at hv ⊢
    omega
  omega

/-- A moving prime hypersurface contained in the side base locus. -/
structure Side (M : P1.ModelAt 35619 u del) {Γ : Finset K} (F : P1.FamilyAt 178798 M Γ)
    (D w A B ss tt T : ℕ) (W : Ideal Poly5) (x : Jets5) : Prop where
  pos : 0 < tt
  slope : tt ≤ ss
  prime : W.IsPrime
  base : baseOf (denseRows M F D w A B ss tt T) W
  moving : awake (liftIdeal W)
  principal : liftIdeal W = Ideal.span {x}
  nonzero : x ≠ 0

namespace Side
variable (h : Side M F D w A B ss tt T W x)
include h

lemma down (hf : f ∈ denseRows M F D w A B ss tt n) (hn : T ≤ n) :
    f ∈ denseRows M F D w A B ss tt T :=
  ⟨hf.1,fun γ hγ l hl => hf.2 γ hγ _ (hl.trans (Nat.mul_le_mul_left _ hn))⟩

lemma divides (hf : f ∈ denseRows M F D w A B ss tt n)
    (hi : i ≤ p7000) (hn : T+i ≤ n+1) : x^i ∣ pack BaseField f := by
  haveI : W.IsPrime := h.prime
  have hp : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  have aux (j : Fin 5) (hj : stepWtFrac ss tt j = tt) (hm : movingAt (liftIdeal W) j) :
      x^i ∣ pack BaseField f := by
    apply hyper_pow hp h.principal hm hi
    intro k hk
    rw [←iterateD_copies,←packed_partials,mem_pack]
    apply h.base
    exact denseFrac.shift hf (by
      rw [wordWtFrac_copies,hj,←Nat.mul_add]
      exact Nat.mul_le_mul_left _ (by omega))
  exact h.moving.elim (aux 3 rfl) (aux 4 rfl)

/-- Eliminate an inner residual even when the displayed power is smaller than twice
    the replacement exponent. The unused support pays for the remaining copies. -/
lemma miss (hw : peak5 wt x = 1) (hf : f ∈ denseRows M F D w A B ss tt n) (hn : T ≤ n)
    (hf' : pack BaseField f = x^i*y)
    (hd : (T+1)*peak5 geo x + peak5 geo y ≤ D) (hj : 2*(T+1)+peak5 wt y ≤ w)
    (ha : (T+1)*peak5 tagZ x + peak5 tagZ y ≤ A)
    (hb : (T+1)*peak5 tagV x + peak5 tagV y ≤ B) : f = 0 := by
  by_contra hfn
  haveI : W.IsPrime := h.prime
  have hp : (liftIdeal W).IsPrime := Ideal.map_isPrime_of_equiv _
  have hx := h.nonzero
  have he := wt_flat (by omega : peak5 wt x < 2)
  have hz : pderiv 1 x ∉ liftIdeal W := by rw [h.principal];exact derivative_nonmember (wt_live hw)
  have hp' : Prime x := (Ideal.span_singleton_prime hx).mp (h.principal ▸ hp)
  have hne : pack BaseField f ≠ 0 := (pack BaseField).injective.ne (by simpa using hfn)
  have hy : y ≠ 0 := right_ne_zero_of_mul (hf' ▸ hne)
  obtain ⟨r,hr,hrn⟩ := (hp'.finiteMultiplicity_iff_ne_zero.mpr hy).exists_eq_pow_mul_and_not_dvd
  have hr0 : r ≠ 0 := fun e => hrn (e ▸ dvd_zero _)
  have hrr : r ∉ liftIdeal W := by rwa [h.principal,Ideal.mem_span_singleton]
  have hh : pack BaseField f = x^(i+multiplicity x y)*r := by
    rw [hf',pow_add,mul_assoc,←hr]
  have hrp := ride_proper h.prime h.principal he hz
  have hre : ride x ≠ 0 := fun e => hrp (e.symm ▸ Ideal.zero_mem _)
  have move (φ : Index5 → ℕ) (v : ℕ) (had : additive5 φ)
      (h1 : φ (Finsupp.single 1 1) ≤ φ (Finsupp.single 0 1)+v)
      (h2 : φ (Finsupp.single 2 1) ≤ φ (Finsupp.single 1 1)+v) :
      peak5 φ ((ride x)^(T+1)*r) ≤ (T+1)*(peak5 φ x + v)+peak5 φ y := by
    rw [peak5.prod had (pow_ne_zero _ hre) hr0,peak5.pow had hre]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ (peak5.ride had v h1 h2)) ?_
    conv => rhs;rw [hr,peak5.prod had (pow_ne_zero _ hx) hr0]
    exact Nat.le_add_left _ _
  have hsize : fits D w A B ((ride x)^(T+1)*r) := by
    refine ⟨?_,?_,?_,?_⟩
    · exact (move geo 0 geo_add (by simp [geo,Finsupp.single_apply])
        (by simp [geo,Finsupp.single_apply])).trans hd
    · have hv := move wt 1 wt_add (by simp [wt,Finsupp.single_apply]) (by simp [wt,Finsupp.single_apply])
      rw [hw,show 1+1=(2:ℕ) from rfl,mul_comm (T+1)] at hv
      exact hv.trans hj
    · exact (move tagZ 0 tagZ_add (by simp [tagZ,Finsupp.single_apply])
        (by simp [tagZ,Finsupp.single_apply])).trans ha
    exact (move tagV 0 tagV_add (by simp [tagV,Finsupp.single_apply])
      (by simp [tagV,Finsupp.single_apply])).trans hb
  have ht := h.down hf hn
  have hv := h.base _ (show (pack BaseField).symm ((ride x)^(T+1)*r) ∈
      denseRows M F D w A B ss tt T from by
    refine ⟨hsize.member,?_⟩
    intro γ hγ z hzz
    rw [AlgEquiv.apply_symm_apply]
    have hc : highFrac (liftIdeal (mark M F γ)) ss tt (tt*T+1) (x^(i+multiplicity x y)*r) := by
      rw [←hh]
      exact fun l hl => ht.2 γ hγ _ (Nat.le_of_lt_succ hl)
    exact hc.swap_ride h.pos h.slope he z (Nat.lt_succ_of_le hzz))
  have hv' := mem_pack.mpr hv
  rw [AlgEquiv.apply_symm_apply] at hv'
  exact hrr ((hp.mem_or_mem hv').resolve_left (fun h0 => hrp (hp.mem_of_pow_mem _ h0)))

lemma stop_light (hw : peak5 wt x = 1) (hi : 2*(T+1) ≤ p7000) :
    denseRows M F D w A B ss tt (T+(2*(T+1)-1)) = ⊥ := by
  apply le_bot_iff.mp
  intro f hf
  rw [Submodule.mem_bot]
  by_contra hn
  have hz : pderiv 1 x ∉ liftIdeal W := by rw [h.principal];exact derivative_nonmember (wt_live hw)
  exact swap_rideFrac h.pos h.slope h.prime h.base h.principal (wt_flat (by omega)) hz
    (h.down hf (by omega)) hn (h.divides hf hi (by omega)) le_rfl

lemma stop_heavy (hw : 2 ≤ peak5 wt x) (hi : w/2+1 ≤ p7000) :
    denseRows M F D w A B ss tt (T+w/2) = ⊥ := by
  apply le_bot_iff.mp
  intro f hf
  rw [Submodule.mem_bot]
  by_contra hn
  obtain ⟨y,hy⟩ := h.divides hf hi (by omega)
  have hne : pack BaseField f ≠ 0 := (pack BaseField).injective.ne (by simpa using hn)
  have hy0 : y ≠ 0 := right_ne_zero_of_mul (hy ▸ hne)
  have hz := fits_of (dense_sub hf)
  rw [hy] at hz
  have hm := (fits.pow_mul h.nonzero hy0 hz).2.1
  have hu := Nat.mul_le_mul_left (w/2+1) hw
  omega

end Side
end
end Koala7054.Layer.Two
