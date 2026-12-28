import ProximityPrize.SubmissionLower.Arc013
import ProximityPrize.SubmissionLower.Arc015
import ProximityPrize.SubmissionLower.SurfaceElim
import ProximityPrize.SubmissionLower.HingeShift
import ProximityPrize.SubmissionLower.FourthEquation
import ProximityPrize.SubmissionLower.BevelTangent
import ProximityPrize.SubmissionLower.FirmTop
import ProximityPrize.SubmissionLower.Funded6
import ProximityPrize.SubmissionLower.DoubleSeed7
import ProximityPrize.SubmissionLower.Firm8List1
import ProximityPrize.SubmissionLower.Firm9List0
import ProximityPrize.SubmissionLower.DoubleSeed10
import ProximityPrize.SubmissionLower.Firm11List1
import ProximityPrize.SubmissionLower.Firm12List0
import ProximityPrize.SubmissionLower.Arc048

set_option linter.all false
set_option Elab.async false

section UnitFourthStable
/-!
A filtration for the implicit derivative graph. It lives in the original
polynomial ring, so every equality here also holds on non-invariant curves.

Write L for the shift through order three, D for the separant, A for L R
and S for the last partial of D. Read a piece with first index e after
division by D^e. The generators A/D and S*A/D have vertical costs 2 and 1.
The latter consumes a full unit of both base degrees. These two constraints
force a triangular upper half in the sequence of coefficient spaces.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Pole
open Finset MvPolynomial Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
variable {E : Type} [Field E] {d : Derivation ℤ E E}

/-- The fourth derivative is computed as minus the numerator over the denominator. -/
structure Driver (E : Type) [Field E] where
  den : Poly E
  top : Derivation ℤ E E → Poly E

variable {R : Driver E} {F G : Poly E} {a w i j e o t h h' g g' k k' : ℕ}

abbrev shift3 (d : Derivation ℤ E E) := dr d (1 : Poly E) (after 3)
abbrev sep (R : Driver E) := R.den
abbrev num (d : Derivation ℤ E E) (R : Driver E) := R.top d
abbrev last (R : Driver E) := pderiv 3 (sep R)
def field (d : Derivation ℤ E E) (R : Driver E) (j : J) :=
  sep R * after 3 j - if j = 3 then num d R else 0
abbrev vel (d : Derivation ℤ E E) (R : Driver E) := dr d (sep R) (field d R)
def mover (d : Derivation ℤ E E) (R : Driver E) : Motion E J where
  D := sep R * sep R
  R := vel d R (sep R) + vel d R (sep R)
  v := fun j => sep R * field d R j
  value := 0
abbrev deriv (d : Derivation ℤ E E) (R : Driver E) := (mover d R).differential d

def implicitDriver (P : Poly E) : Driver E := ⟨pderiv 3 P, fun d => shift3 d P⟩

theorem implicit_mover (d : Derivation ℤ E E) (P : Poly E) :
    mover d (implicitDriver P) = scalarMotion d P := by
  have he : field d (implicitDriver P) = Implicit.W d (after 3) P 3 := by
    funext i
    by_cases h : i=3 <;> simp [field,implicitDriver,Implicit.W,h,num,sep,shift3]
  simp only [mover,vel,he,scalarMotion,Implicit.motion,Implicit.delta]
  rfl

/-- e is the denominator exponent. The next three indices bound the
vertical cost, ordinary degree and derivative index, respectively. -/
inductive Piece (d : Derivation ℤ E E) (R : Driver E) (a w : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Poly E → Prop
  | base {o t : ℕ} {P : Poly E} (ho : WeightCap (fun _ => 1) o P)
      (ht : WeightCap Fin.val t P) : Piece d R a w 0 0 o t P
  | unitD : Piece d R a w 1 0 0 0 (sep R)
  | slotW : Piece d R a w 1 2 1 4 (num d R)
  | slotV : Piece d R a w 1 1 a w (last R * num d R)
  | zero {e h g k : ℕ} : Piece d R a w e h g k 0
  | sub {e h g k : ℕ} {P Q : Poly E} (hp : Piece d R a w e h g k P)
      (hq : Piece d R a w e h g k Q) : Piece d R a w e h g k (P-Q)
  | mul {e h g k i j o t : ℕ} {P Q : Poly E} (hp : Piece d R a w e h g k P)
      (hq : Piece d R a w i j o t Q) : Piece d R a w (e+i) (h+j) (g+o) (k+t) (P*Q)
  | mono {e h g k i o t : ℕ} {P : Poly E} (hp : Piece d R a w e h g k P)
      (hh : h ≤ i) (hg : g ≤ o) (hk : k ≤ t) : Piece d R a w e i o t P

namespace Piece
theorem fit (hp : Piece d R a w e h g k F) (he : e = i) (hh : h ≤ h') (hg : g ≤ g')
    (hk : k ≤ k') : Piece d R a w i h' g' k' F := he ▸ hp.mono hh hg hk

theorem add (hp : Piece d R a w e h g k F) (hq : Piece d R a w e h g k G) :
    Piece d R a w e h g k (F+G) := by
  simpa only [zero_sub, sub_neg_eq_add] using hp.sub (zero.sub hq)

theorem scal (hp : Piece d R a w e h g k F) (c : E) :
    Piece d R a w e h g k (C c * F) := by
  simpa only [Nat.zero_add] using
    (Piece.base (d:=d) (R:=R) (a:=a) (w:=w) (WeightCap.const c) (WeightCap.const c)).mul hp

theorem sum {ι : Type} {s : Finset ι} {f : ι → Poly E}
    (hf : ∀ i ∈ s, Piece d R a w e h g k (f i)) :
    Piece d R a w e h g k (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero : Piece d R a w e h g k 0)
  | @insert x s hx ih =>
    rw [sum_insert hx]
    exact (hf x (mem_insert_self ..)).add (ih fun y hy => hf y (mem_insert_of_mem hy))

end Piece

/-- a = floor(s/2), w = ceil(v/2) are sufficient. -/
structure Data (R : Driver E) (a w : ℕ) : Prop where
  ha : 1 ≤ a
  hw : 4 ≤ w
  sep_bounds : WeightCap (fun _ => 1) a (sep R) ∧ WeightCap Fin.val (w-1) (sep R)
  num_bounds : ∀ d, WeightCap (fun _ => 1) (a+1) (num d R) ∧ WeightCap Fin.val (w+3) (num d R)

theorem from_law {P : Poly E} {b u s v : ℕ} (hr : Law P 3 b u) (hb : 2*(b-1) ≤ s)
    (hu : 2*(u-3)+1 ≤ v) (hs : 161 ≤ s) (hv : 161 ≤ v) :
    Data (implicitDriver P) (s/2) ((v+1)/2) := by
  have ho : WeightCap (fun _ => 1) (s/2+1) P :=
    WeightCap.of_total (hr.ordinary.trans (by omega))
  have hi : WeightCap Fin.val ((v+1)/2+2) P := hr.index.mono (by omega)
  refine ⟨by omega,by omega,⟨(ho.pd 3).mono (by omega),(hi.pd 3).mono ?_⟩,fun d => ?_⟩
  · change (v+1)/2+2-3 ≤ (v+1)/2-1
    omega
  exact ⟨dr_cap (n:=s/2+1) (c:=0) d _ _ WeightCap.one (after_one 3) ho,
    dr_cap (n:=(v+1)/2+2) (c:=1) d _ _ (WeightCap.one.mono (by decide : 0 ≤ 1)) (after_index 3) hi⟩

theorem scaled (d : Derivation ℤ E E) (R : Driver E) (F : Poly E) :
    deriv d R F = sep R * vel d R F := by
  unfold deriv Motion.differential vel
  rw [dr_apply,dr_apply d (sep R) (field d R) F]
  simp only [mover,mul_assoc,mul_add,mul_sum]

theorem split_vel (d : Derivation ℤ E E) (R : Driver E) (F : Poly E) :
    vel d R F = sep R * shift3 d F - num d R * pderiv 3 F := by
  rw [vel,shift3,dr_apply,dr_apply d 1 (after 3) F,one_mul,mul_add,mul_sum]
  simp only [field,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',
    mem_univ,if_true,mul_assoc]
  ring

namespace Data
variable (z : Data R a w)
include z

theorem shift {o t : ℕ} (ho : WeightCap (fun _ => 1) o F) (ht : WeightCap Fin.val t F) :
    Piece d R a w 0 0 o (t+1) (shift3 d F) :=
  .base (dr_cap d _ _ WeightCap.one (after_one 3) ho)
    (dr_cap d _ _ (WeightCap.one.mono (by decide : 0 ≤ 1)) (after_index 3) ht)

theorem base_vel {o t : ℕ} (ho : WeightCap (fun _ => 1) o F) (ht : WeightCap Fin.val t F) :
    Piece d R a w 0 0 (o+a) (t+w) (vel d R F) := by
  refine .base (dr_cap d _ _ z.sep_bounds.1 ?_ ho)
    (dr_cap d _ _ (z.sep_bounds.2.mono (Nat.sub_le w 1)) ?_ ht)
  · intro i
    unfold field
    apply WeightCap.sub
    · exact (z.sep_bounds.1.mul (after_one 3 i)).mono (by omega)
    split
    · exact (z.num_bounds d).1.mono (by omega)
    · exact WeightCap.zero
  · intro i
    unfold field
    apply WeightCap.sub
    · have := z.hw
      exact (z.sep_bounds.2.mul (after_index 3 i)).mono (by omega)
    split
    · subst i
      exact (z.num_bounds d).2.mono (by change w+3 ≤ 3+w;omega)
    · exact WeightCap.zero

theorem last_bounds : WeightCap (fun _ => 1) (a-1) (last R) ∧
    WeightCap Fin.val (w-4) (last R) :=
  ⟨z.sep_bounds.1.pd 3,(z.sep_bounds.2.pd 3).mono (by
    change w-1-3 ≤ w-4
    omega)⟩

theorem num_last (d : Derivation ℤ E E) :
    Piece d R a w 0 0 a w (pderiv 3 (num d R)) :=
  .base (((z.num_bounds d).1.pd 3).mono (by omega))
    (((z.num_bounds d).2.pd 3).mono (by change w+3-3 ≤ w;omega))

theorem rate (d : Derivation ℤ E E) :
    Piece d R a w 1 1 a w (vel d R (sep R)) := by
  rw [split_vel,mul_comm (num d R)]
  refine Piece.sub ?_ Piece.slotV
  have hw := z.hw
  exact (Piece.unitD.mul (z.shift z.sep_bounds.1 z.sep_bounds.2)).mono
    (by decide) (by omega) (by omega)

theorem riseW (d : Derivation ℤ E E) :
    Piece d R a w (1+1) (2+1) (1+a) (4+w) (deriv d R (num d R)) := by
  rw [scaled,split_vel,mul_sub]
  have H := z.shift (d:=d) (z.num_bounds d).1 (z.num_bounds d).2
  exact ((Piece.unitD.mul (Piece.unitD.mul H)).mono (by decide) (by omega) (by omega)).sub
    ((Piece.unitD.mul (Piece.slotW.mul (z.num_last d))).mono (by decide) (by omega) (by omega))

theorem riseV (d : Derivation ℤ E E) :
    Piece d R a w (1+1) (1+1) (a+a) (w+w) (deriv d R (last R * num d R)) := by
  have ha := z.ha
  have hw := z.hw
  have hl : Piece d R a w 0 0 (a-1) (w-4) (last R) := .base z.last_bounds.1 z.last_bounds.2
  have H := z.shift (d:=d) (z.num_bounds d).1 (z.num_bounds d).2
  have h₁ := Piece.unitD.mul ((z.base_vel (d:=d) z.last_bounds.1 z.last_bounds.2).mul Piece.slotW)
  have h₂ := hl.mul (Piece.unitD.mul (Piece.unitD.mul H))
  have h₃ := Piece.unitD.mul (Piece.slotV.mul (z.num_last d))
  have he : deriv d R (last R * num d R) =
      sep R * (vel d R (last R) * num d R) +
      (last R * (sep R * (sep R * shift3 d (num d R))) -
        sep R * ((last R * num d R) * pderiv 3 (num d R))) := by
    rw [scaled,Derivation.leibniz,split_vel d R (num d R)]
    simp only [smul_eq_mul]
    ring
  rw [he]
  exact (h₁.mono (by decide) (by omega) (by omega)).add
    ((h₂.mono (by decide) (by omega) (by omega)).sub
      (h₃.mono (by decide) (by omega) (by omega)))

end Data

namespace Piece

theorem rise (hp : Piece d R a w e h g k F) (z : Data R a w) :
    Piece d R a w (e+1) (h+1) (g+a) (k+w) (deriv d R F) := by
  induction hp with
  | base ho ht =>
    rw [scaled]
    exact (Piece.unitD.mul (z.base_vel ho ht)).mono (by decide) (by omega) (by omega)
  | unitD =>
    rw [scaled]
    exact (Piece.unitD.mul (z.rate d)).mono (by decide) (by omega) (by omega)
  | slotW => exact z.riseW d
  | slotV => exact z.riseV d
  | zero => rw [map_zero];exact .zero
  | sub _ _ ih iq => rw [map_sub];exact ih.sub iq
  | mul hp hq ih iq =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact ((hp.mul iq).fit (by omega) (by omega) (by omega) (by omega)).add
      ((hq.mul ih).fit (by omega) (by omega) (by omega) (by omega))
  | mono _ _ _ _ ih => exact ih.mono (by omega) (by omega) (by omega)

theorem iterated (hp : Piece d R a w e h g k F) (z : Data R a w) (i : ℕ) :
    Piece d R a w (e+i) (h+i) (g+i*a) (k+i*w) ((deriv d R)^[i] F) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    simp only [Nat.succ_mul,← Nat.add_assoc]
    exact ih.rise z

end Piece

/-- At cost n the residual ordinary and index widths are bounded by a*n
and w*n. The exponent e is tracked exactly along each matrix diagonal. -/
abbrev Section (d : Derivation ℤ E E) (R : Driver E) (a w e n : ℕ) (F : Poly E) :=
  Piece d R a w e n (n*a) (n*w) F

namespace Section
theorem mul (hp : Section d R a w e h F) (hq : Section d R a w i j G) :
    Section d R a w (e+i) (h+j) (F*G) := by
  unfold Section
  rw [add_mul,add_mul]
  exact Piece.mul hp hq

theorem pow (hp : Section d R a w e h F) (n : ℕ) :
    Section d R a w (n*e) (n*h) (F^n) := by
  induction n with
  | zero =>
    simp only [pow_zero,zero_mul,Section]
    exact Piece.base WeightCap.one WeightCap.one
  | succ n ih => rw [pow_succ,Nat.succ_mul,Nat.succ_mul];exact Section.mul ih hp

theorem prod {ι : Type} {s : Finset ι} {f : ι → Poly E} {p q : ι → ℕ}
    (hf : ∀ i ∈ s, Section d R a w (p i) (q i) (f i)) :
    Section d R a w (∑ i ∈ s, p i) (∑ i ∈ s, q i) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty,prod_empty,Section,zero_mul]
    exact Piece.base WeightCap.one WeightCap.one
  | @insert x s hx ih =>
    rw [sum_insert hx,sum_insert hx,prod_insert hx]
    exact Section.mul (hf x (mem_insert_self ..)) (ih fun y hy => hf y (mem_insert_of_mem hy))

theorem iterate (hp : Section d R a w e h F) (z : Data R a w) (i : ℕ) :
    Section d R a w (e+i) (h+i) ((deriv d R)^[i] F) := by
  unfold Section
  rw [add_mul,add_mul]
  exact hp.iterated z i

end Section

namespace Data
variable (z : Data R a w)
include z

theorem denom (d : Derivation ℤ E E) :
    Section d R a w 1 1 (mover d R).D := by
  have hd : Piece d R a w 0 0 a (w-1) (sep R) := .base z.sep_bounds.1 z.sep_bounds.2
  change Piece d R a w 1 1 (1*a) (1*w) (sep R * sep R)
  rw [one_mul,one_mul]
  exact (Piece.unitD.mul hd).mono (by decide) (by omega) (by omega)

theorem flow (d : Derivation ℤ E E) (i : ℕ) :
    Section d R a w i (i+1) ((mover d R).flow d i) := by
  induction i with
  | zero =>
    have ha := z.ha
    rw [Motion.flow]
    change Piece d R a w 0 1 (1*a) (1*w) (MvPolynomial.X 0)
    rw [one_mul,one_mul]
    have h₀ : Piece d R a w 0 0 1 0 (MvPolynomial.X 0) :=
      .base (WeightCap.var _) (WeightCap.var _)
    exact h₀.mono (by decide) ha (Nat.zero_le _)
  | succ i ih =>
    have ht : Section d R a w 1 1 (mover d R).R := by
      unfold Section
      rw [one_mul,one_mul]
      exact (z.rate d).add (z.rate d)
    rw [Motion.flow,Motion.step]
    have h₀ := ih.rise z
    have h₁ := Section.mul ht ih
    rw [Nat.add_comm 1 i,Nat.add_comm 1 (i+1)] at h₁
    apply Piece.scal
    refine Piece.sub ?_ (h₁.scal _)
    simp only [Nat.succ_mul] at h₀ ⊢
    exact h₀

omit z in
theorem defect_coeff {σ : Type} (D : MvPolynomial σ E) (G : ℕ → MvPolynomial σ E)
    (P Q : Polynomial E) {n i : ℕ} (hi : i < n) :
    (Aster71.defect D G n P Q).coeff i =
      D^i * MvPolynomial.C (P.coeff i) -
      ∑ j ∈ antidiagonal i, (D^j.1 * MvPolynomial.C (Q.coeff j.1)) * G j.2 := by
  rw [Aster71.defect,Polynomial.ofFn_coeff_eq_val_of_lt _ hi]

theorem defect (d : Derivation ℤ E E) (P Q : Polynomial E) {n i : ℕ} (hi : i < n) :
    Section d R a w i (i+1)
      ((Aster71.defect (mover d R).D ((mover d R).flow d) n P Q).coeff i) := by
  rw [defect_coeff _ _ _ _ hi]
  have hd (j : ℕ) (c : E) : Section d R a w j j ((mover d R).D^j * C c) := by
    rw [mul_comm]
    have hh := Section.pow (z.denom d) j
    rw [mul_one] at hh
    exact hh.scal _
  refine Piece.sub ?_ (Piece.sum (fun j hj => ?_))
  · have hb := hd i (P.coeff i)
    simp only [Nat.succ_mul]
    exact hb.mono (by omega) (by omega) (by omega)
  · have he : j.1+j.2=i := mem_antidiagonal.mp hj
    have hh := Section.mul (hd j.1 (Q.coeff j.1)) (z.flow d j.2)
    rw [← Nat.add_assoc,he] at hh
    exact hh
end Data

open Matrix
variable {I : Type} [Fintype I] [DecidableEq I] {V W : Polynomial (Poly E)}
  {n r x y : ℕ}

def Entry (d : Derivation ℤ E E) (R : Driver E) (a w i j : ℕ) (F : Poly E) :=
  F ≠ 0 → j ≤ i ∧ Section d R a w (i-j) (i-j+1) F

theorem det {M : Matrix I I (Poly E)} (u v : I → ℕ)
    (hp : ∀ i j, Entry d R a w (u i) (v j) (M i j))
    (hu : (∑ i,u i) = r + ∑ i,v i) :
    Section d R a w r (r+Fintype.card I) M.det := by
  rw [Matrix.det_apply']
  refine Piece.sum fun π _ => ?_
  rw [←map_intCast (MvPolynomial.C (σ:=J) (R:=E))]
  refine Piece.scal ?_ _
  by_cases he : ∏ i, M (π i) i = 0
  · rw [he];exact Piece.zero
  have hc (i : I) := hp (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
  have hu' : (∑ i,(u (π i)-v i))+(∑ i,v i) = r + ∑ i,v i := by
    rw [←sum_add_distrib]
    simp_rw [fun i => Nat.sub_add_cancel (hc i).1]
    rwa [Equiv.sum_comp π u]
  have hv : (∑ i,(u (π i)-v i)) = r := by omega
  have hm := Section.prod (p:=fun i => u (π i)-v i) (q:=fun i => u (π i)-v i+1)
    (s:=univ) (f:=fun i => M (π i) i) (fun i _ => (hc i).2)
  rw [sum_add_distrib,hv,sum_const,card_univ,smul_eq_mul,mul_one] at hm
  exact hm

theorem price_shift (hV : ∀ i < n, Section d R a w i (i+1) (V.coeff i)) (hi : i < n) :
    Entry d R a w i j ((V*Polynomial.X^j).coeff i) := by
  rw [Polynomial.coeff_mul_X_pow']
  split_ifs with hj
  · exact fun _ => ⟨hj,hV _ (by omega)⟩
  exact fun hn => (hn rfl).elim

theorem row (hV : ∀ i < n, Section d R a w i (i+1) (V.coeff i))
    (hW : ∀ i < n, Section d R a w i (i+1) (W.coeff i)) (hi : i < n) (j : Col x y) :
    Entry d R a w i (index j) (shiftRow V W i j) := by
  cases j with
  | inl j => exact price_shift hV hi
  | inr j => exact price_shift hW hi

theorem square_bound (hV : ∀ i < n, Section d R a w i (i+1) (V.coeff i))
    (hW : ∀ i < n, Section d R a w i (i+1) (W.coeff i)) (hy : y ≤ x) (hn : 2*x ≤ n) :
    Section d R a w (x*x-y*y) (x*x-y*y+2*x) (square V W (x+y) (x-y)).det := by
  have hcard : Fintype.card (Col (x+y) (x-y)) = 2*x := by
    unfold Col
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  have hc := det (M:=square V W (x+y) (x-y)) (fun i => (finSumFinEquiv i).val)
    index (fun i j => row hV hW ((finSumFinEquiv i).isLt.trans_le (by omega)) j)
    (r:=x*x-y*y) (by
      rw [Equiv.sum_comp finSumFinEquiv Fin.val]
      exact (square_identity hy).trans (add_comm _ _))
  rwa [hcard] at hc

variable {f : Family} {basis : f.Basis} {ι : K →+* E} {u : E} {q : Rate}

theorem Data.check (z : Data R a w) (d : Derivation ℤ E E) (basis : f.Basis)
    (ι : K →+* E) (u : E) (hq : q.Valid basis.d) (hn : 2*q.x ≤ n) :
    Section d R a w (q.x*q.x-basis.d*basis.d) (q.wt basis.d)
      ((mover d R).check d basis ι u n q.x) := by
  have hd : basis.d ≤ q.x := by
    obtain ⟨hl,hx,_⟩ := hq.bounds
    omega
  have he : q.wt basis.d = q.x*q.x-basis.d*basis.d+2*q.x := by
    unfold Rate.wt
    have := Nat.mul_le_mul hd hd
    omega
  rw [he]
  unfold Motion.check Family.Basis.sourceL Family.Basis.sourceR
  exact square_bound (fun _ hi => z.defect d _ _ hi) (fun _ hi => z.defect d _ _ hi) hd hn

theorem Data.persist (z : Data R a w) (d : Derivation ℤ E E) (basis : f.Basis)
    (ι : K →+* E) (u : E) (hq : q.Valid basis.d) (hn : 2*q.x ≤ n) (i : ℕ) :
    Section d R a w (q.x*q.x-basis.d*basis.d+i) (q.wt basis.d+i)
      ((deriv d R)^[i] ((mover d R).check d basis ι u n q.x)) :=
  Section.iterate (z.check d basis ι u hq hn) z i

end Aster71.Pole
end


/-! Normal forms and the chart on D W = A. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Pole
open MvPolynomial Finset Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J

variable {E : Type} [Field E] {d : Derivation ℤ E E} {R : Driver E} {F G : Poly E}
  {a w e h g k i j o t r n m : ℕ}

/-- The span of products D^i A^r (S A)^j F. The three resource
inequalities are independent. -/
inductive Span (d : Derivation ℤ E E) (R : Driver E) (a w e h g k : ℕ) : Poly E → Prop
  | term (i r j o t : ℕ) (F : Poly E)
      (ho : WeightCap (fun _ => 1) o F) (ht : WeightCap Fin.val t F)
      (he : i+r+j = e) (hh : 2*r+j ≤ h) (hg : o+r+j*a ≤ g) (hk : t+4*r+j*w ≤ k) :
      Span d R a w e h g k (sep R ^ i * num d R ^ r * (last R * num d R) ^ j * F)
  | sub {F G : Poly E} (hf : Span d R a w e h g k F) (hg : Span d R a w e h g k G) :
      Span d R a w e h g k (F-G)

namespace Span
theorem mono (hf : Span d R a w e h g k F) (hh : h ≤ i) (hg : g ≤ j) (hk : k ≤ t) :
    Span d R a w e i j t F := by
  induction hf with
  | term _ _ _ _ _ _ ho ht he hx hy hz =>
    exact .term _ _ _ _ _ _ ho ht he (hx.trans hh) (hy.trans hg) (hz.trans hk)
  | sub _ _ ih iq => exact ih.sub iq

theorem mul_term (hf : Span d R a w e h g k F) {p q s u v b c : ℕ}
    (ho : WeightCap (fun _ => 1) o G) (ht : WeightCap Fin.val t G)
    (he : p+q+s = u) (hh : 2*q+s ≤ v) (hg : o+q+s*a ≤ b) (hk : t+4*q+s*w ≤ c) :
    Span d R a w (e+u) (h+v) (g+b) (k+c)
      (F * (sep R ^ p * num d R ^ q * (last R * num d R) ^ s * G)) := by
  induction hf with
  | term i r j o' t' H ho' ht' he' hh' hg' hk' =>
    have hz : Span d R a w (e+u) (h+v) (g+b) (k+c)
        (sep R ^ (i+p) * num d R ^ (r+q) * (last R * num d R) ^ (j+s) * (H*G)) :=
      .term _ _ _ _ _ _ (ho'.mul ho) (ht'.mul ht) (by omega) (by omega)
        (by rw [add_mul];omega) (by rw [add_mul];omega)
    rw [pow_add,pow_add,pow_add] at hz
    convert hz using 1
    ring
  | sub _ _ ih iq => rw [sub_mul];exact ih.sub iq

theorem mul (hf : Span d R a w e h g k F) (hg : Span d R a w i j o t G) :
    Span d R a w (e+i) (h+j) (g+o) (k+t) (F*G) := by
  induction hg with
  | term p q s _ _ _ ho ht he hh hg hk => exact hf.mul_term ho ht he hh hg hk
  | sub _ _ ih iq => rw [mul_sub];exact ih.sub iq

end Span

theorem Piece.normal (hf : Piece d R a w e h g k F) : Span d R a w e h g k F := by
  induction hf with
  | @base g k F ho ht =>
    simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=0) (h:=0)
      (g:=g) (k:=k) 0 0 0 _ _ _ ho ht rfl le_rfl
      (by simp) (by simp) : Span d R a w 0 0 _ _ _)
  | unitD =>
    simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=0) (g:=0) (k:=0)
      1 0 0 0 0 1 WeightCap.one WeightCap.one rfl (by decide) (by simp) (by simp))
  | slotW =>
    simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=2) (g:=1) (k:=4)
      0 1 0 0 0 1 WeightCap.one WeightCap.one rfl (by decide) (by simp) (by simp))
  | slotV =>
    simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=1) (h:=1) (g:=a) (k:=w)
      0 0 1 0 0 1 WeightCap.one WeightCap.one rfl (by decide) (by simp) (by simp))
  | @zero e h g k =>
    simpa using (Span.term (d:=d) (R:=R) (a:=a) (w:=w) (e:=e) (h:=h) (g:=g) (k:=k)
      e 0 0 0 0 0 WeightCap.zero WeightCap.zero (by omega) (by omega) (by simp) (by simp))
  | sub _ _ ih iq => exact ih.sub iq
  | mul _ _ ih iq => exact ih.mul iq
  | mono _ hh hg hk ih => exact ih.mono hh hg hk

section Lift
variable {σ τ : Type} {B : Embedding E σ τ} {P Q : MvPolynomial σ E}

theorem lifts_mono (hp : B.lifts P i) (he : i ≤ j) : B.lifts P j := by
  obtain ⟨g,hg,h⟩ := hp
  exact ⟨g,hg.trans he,h⟩

theorem lifts_mul (hp : B.lifts P i) (hq : B.lifts Q j) : B.lifts (P*Q) (i+j) := by
  obtain ⟨g,hg,h⟩ := hp
  obtain ⟨f,hf,h'⟩ := hq
  exact ⟨g*f,(totalDegree_mul ..).trans (Nat.add_le_add hg hf),by rw [map_mul,h,h']⟩

theorem lifts_sub (hp : B.lifts P i) (hq : B.lifts Q i) : B.lifts (P-Q) i := by
  obtain ⟨g,hg,h⟩ := hp
  obtain ⟨f,hf,h'⟩ := hq
  exact ⟨g-f,(totalDegree_sub ..).trans (max_le hg hf),by rw [map_sub,h,h']⟩

end Lift

variable (B : Box J)
local notation "Y" => Option J

/-- One block costs 500*l. In the lower half of the polygon W and
the old chart can be used independently. The other slots are powers of V. -/
abbrev Slots (l : ℕ) := (B.Exps 252 × Fin (250*l+1)) ⊕ Fin (500*l+1)

abbrev inc (E : Type) [Field E] : Poly E →ₐ[E] MvPolynomial Y E :=
  rename (some : J → Y)

abbrev W (E : Type) [Field E] : MvPolynomial Y E := MvPolynomial.X none

abbrev V (R : Driver E) := inc E (last R) * W E

def flat (B : Box J) : B.Exps 252 := ⟨0,by simp [Box.mem,inside]⟩

def origin (B : Box J) (i : J) : B.Exps 252 := ⟨Finsupp.single i 1,by
  rw [Box.mem,inside,Finsupp.weight_single,Finsupp.weight_single,one_smul,one_smul]
  exact ⟨(B.first i).trans (by omega),(B.second i).trans (by omega)⟩⟩

def tile (l : ℕ) (R : Driver E) : Slots B l → MvPolynomial Y E
  | .inl (x,i) => inc E (monomial x.val 1) * W E ^ i.val
  | .inr j => V R ^ j.val

def chart {l : ℕ} (hl : 0 < l) (R : Driver E) : Embedding E Y (Slots B l) where
  tile := aeval (tile B l R)
  slot
    | .some i => .inl (origin B i,0)
    | .none => .inl (flat B,⟨1,by omega⟩)
  unit := by
    intro i
    cases i with
    | none => simp [tile,flat,monomial_zero',W]
    | some i =>
      rw [aeval_X]
      change inc E (MvPolynomial.X i) * W E ^ 0 = _
      simp [inc]

theorem split_box {x : J →₀ ℕ} (hx : B.mem (n+m) x) :
    ∃ u v, x=u+v ∧ B.mem n u ∧ B.mem m v := by
  induction m generalizing x with
  | zero => exact ⟨x,0,by simp,hx,by simp [Box.mem,inside]⟩
  | succ m ih =>
    obtain ⟨u,v,rfl,hu,hv⟩ := B.split hx
    obtain ⟨u',v',rfl,hu',hv'⟩ := ih hu
    refine ⟨u',v'+v,by rw [add_assoc],hu',?_⟩
    unfold Box.mem inside at hv' ⊢
    rw [map_add,map_add,Nat.mul_succ,Nat.mul_succ]
    exact ⟨Nat.add_le_add hv'.1 (by simpa using hv.1),Nat.add_le_add hv'.2 (by simpa using hv.2)⟩

variable {l : ℕ}

theorem chart_mono (hl : 0 < l) {x : J →₀ ℕ} (hx : B.mem (252*n) x)
    (hr : r ≤ 250*l*n) (c : E) :
    (chart B hl R).lifts (inc E (monomial x c) * W E ^ r) n := by
  induction n generalizing x r with
  | zero =>
    have he : x=0 := (Finsupp.degree_eq_zero_iff _).mp
      (Nat.eq_zero_of_le_zero (by simpa using B.degree hx))
    have hr' : r=0 := by omega
    subst x r
    rw [monomial_zero',pow_zero,mul_one]
    exact ⟨C c,by simp,((chart B hl R).tile.commutes c).trans ((inc E).commutes c).symm⟩
  | succ n ih =>
    rw [Nat.mul_succ] at hx hr
    obtain ⟨u,v,rfl,hu,hv⟩ := split_box B hx
    let k := min r (250*l)
    have hk : k ≤ r := min_le_left _ _
    have hk' : k ≤ 250*l := min_le_right _ _
    obtain ⟨P,hP,he⟩ := ih hu (show r-k ≤ 250*l*n by unfold k;omega)
    let I : Slots B l := .inl (⟨v,hv⟩,⟨k,by omega⟩)
    refine ⟨P * MvPolynomial.X I,(totalDegree_mul ..).trans
      (Nat.add_le_add hP (totalDegree_X _).le),?_⟩
    rw [map_mul,he]
    have hi : (chart B hl R).tile (MvPolynomial.X I) =
        inc E (monomial v 1) * W E ^ k := by
      unfold chart
      rw [aeval_X]
      rfl
    rw [hi,mul_mul_mul_comm,←map_mul,monomial_mul_monomial,mul_one,←pow_add,Nat.sub_add_cancel hk]

theorem chart_base (hl : 0 < l) (hs : WeightCap B.S (B.a*(252*n)) F)
    (ht : WeightCap B.T (B.b*(252*n)) F) (hr : r ≤ 250*l*n) :
    (chart B hl R).lifts (inc E F * W E ^ r) n := by
  choose P hP he using fun x : ↥F.support =>
    chart_mono B (R:=R) hl (n:=n) (x:=x.val) ⟨hs x.val x.property,ht x.val x.property⟩
      hr (F.coeff x.val)
  refine ⟨∑ x, P x,totalDegree_finsetSum_le fun i _ => hP i,?_⟩
  rw [map_sum]
  simp_rw [he]
  rw [←sum_mul,←map_sum]
  exact congrArg (fun y => inc E y * W E ^ r)
    ((sum_attach F.support (fun x => monomial x (F.coeff x))).trans (as_sum F).symm)

theorem chart_high (hl : 0 < l) (hj : j ≤ 500*l*n) :
    (chart B hl R).lifts (V R ^ j) n := by
  induction n generalizing j with
  | zero =>
    rw [show j = 0 by omega,pow_zero]
    exact ⟨1,by simp,map_one _⟩
  | succ n ih =>
    rw [Nat.mul_succ] at hj
    let k := min j (500*l)
    have hk : k ≤ j := min_le_left _ _
    have hk' : k ≤ 500*l := min_le_right _ _
    obtain ⟨P,hP,he⟩ := ih (show j-k ≤ 500*l*n by unfold k;omega)
    let I : Slots B l := .inr ⟨k,by omega⟩
    refine ⟨P * MvPolynomial.X I,(totalDegree_mul ..).trans
      (Nat.add_le_add hP (totalDegree_X _).le),?_⟩
    have hi : (chart B hl R).tile (MvPolynomial.X I) = V R ^ k := by
      unfold chart
      rw [aeval_X]
      rfl
    rw [map_mul,he,hi,←pow_add,Nat.sub_add_cancel hk]

theorem pack (hl : 0 < l) (hj : 2*r+j ≤ n*(500*l)) :
    ∃ u v, u+v ≤ n+1 ∧ r ≤ 250*l*u ∧ j ≤ 500*l*v ∧ n*(500*l)-j ≤ 500*l*u := by
  let k := j / (500*l)
  have h : 0 < 500*l := by omega
  have hk : 500*l*k ≤ j := Nat.mul_div_le _ _
  have hk' : j < 500*l*(k+1) := Nat.lt_mul_div_succ _ h
  have hkn : k ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ h
    rw [mul_comm _ n]
    omega
  have hh : 500*l*(n-k)+500*l*k = n*(500*l) := by
    rw [←mul_add,Nat.sub_add_cancel hkn,mul_comm]
  have hu : 2*(250*l*(n-k)) = 500*l*(n-k) := by ring
  exact ⟨n-k,k+1,by omega,by omega,by omega,by omega⟩

theorem fits_limit {x : ℕ} (ha : 500*l*a ≤ 252*x)
    (hg : g+j*a ≤ n*(500*l)*a) (hu : n*(500*l)-j ≤ 500*l*o) :
    g ≤ x*(252*o) := by
  have h : n*(500*l) ≤ 500*l*o+j := by omega
  have ht := Nat.mul_le_mul_right a h
  rw [add_mul,mul_right_comm (500*l) o a] at ht
  have hz := Nat.mul_le_mul_right o ha
  rw [mul_comm 252 x,mul_assoc x] at hz
  omega

/-- Termwise graph lifting. The quotient map can take values in any
commutative ring satisfying the graph equation. -/
theorem section_lift {s v : ℕ} (hs : Speeds B l s v)
    (ha : 500*l*a ≤ 252*B.a) (hw : 500*l*w ≤ 252*B.b)
    {U : Type} [CommRing U] (φ : MvPolynomial Y E →+* U)
    (hW : φ (inc E (sep R)) * φ (W E) = φ (inc E (num d R)))
    (hf : Section d R a w e (n*(500*l)) F) :
    ∃ P, (chart B hs.pos R).lifts P (n+1) ∧
      φ (inc E F) = φ (inc E (sep R)) ^ e * φ P := by
  have hh := hf.normal
  clear hf
  induction hh with
  | term i r j o t G ho ht he hv hg hk =>
    obtain ⟨p,q,hpq,hr,hj,hwidth⟩ := pack hs.pos hv
    have hz : WeightCap B.S (B.a*(252*p)) G := by
      rw [hs.first]
      exact ho.mono (fits_limit ha (by omega) hwidth)
    have hy : WeightCap B.T (B.b*(252*p)) G := by
      rw [hs.second]
      exact ht.mono (fits_limit hw (by omega) hwidth)
    refine ⟨(inc E G * W E ^ r) * V R ^ j, lifts_mono
      (lifts_mul (chart_base B hs.pos hz hy hr) (chart_high B hs.pos hj)) hpq,?_⟩
    rw [←he]
    simp only [V,map_mul,map_pow,←hW,pow_add,mul_pow]
    ring
  | sub _ _ ih iq =>
    obtain ⟨P,hp,he⟩ := ih
    obtain ⟨Q,hq,he'⟩ := iq
    exact ⟨P-Q,lifts_sub hp hq,by rw [map_sub,map_sub,map_sub,he,he',mul_sub]⟩

theorem scaled_lift {s v : ℕ} (hs : Speeds B l s v) (hs' : 161 ≤ s) (hv : 161 ≤ v)
    {U : Type} [CommRing U] (φ : MvPolynomial Y E →+* U)
    (hW : φ (inc E (sep R)) * φ (W E) = φ (inc E (num d R)))
    (hf : Section d R (s/2) ((v+1)/2) e n F) :
    ∃ P, (chart B hs.pos R).lifts P (n+1) ∧
      φ (inc E (F^(500*l))) = φ (inc E (sep R)) ^ ((500*l)*e) * φ P := by
  have hp := Section.pow hf (500*l)
  rw [mul_comm (500*l) n] at hp
  refine section_lift B hs ?_ ?_ φ hW hp
  · rw [mul_comm 500 l,mul_assoc]
    exact (Nat.mul_le_mul_left l (show 500*(s/2) ≤ 252*s by omega)).trans
      (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ hs.horizontal)
  · rw [mul_comm 500 l,mul_assoc]
    exact (Nat.mul_le_mul_left l (show 500*((v+1)/2) ≤ 252*v by omega)).trans
      (by rw [mul_left_comm];exact Nat.mul_le_mul_left _ hs.vertical)

end Aster71.Pole
end


/-! Projection of the regular graph to its four original coordinates.
The fifth coordinate is W = A / D. All comparisons below take place on
the open set D ≠ 0. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical

local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y
variable {E : Type} [Field E] {F D A : Poly E} {f : Ext E}
  {P : Ideal (Poly E)} {Q : Ideal (Ext E)} {x : J → E} {n k : ℕ}

theorem degree_induct {σ : Type} (T : ℕ → MvPolynomial σ E → Prop)
    (c : ∀ n a, T n (C a)) (add : ∀ n p q, T n p → T n q → T n (p+q))
    (step : ∀ n p i, T n p → T (n+1) (p*MvPolynomial.X i))
    {p : MvPolynomial σ E} (hp : p.totalDegree ≤ n) : T n p := by
  have mono (m : σ →₀ ℕ) (a : E) (h : m.degree ≤ n) : T n (monomial m a) := by
    clear hp
    induction n generalizing m with
    | zero =>
      have hm := (Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero h)
      rw [hm,monomial_zero']
      exact c _ _
    | succ n ih =>
      by_cases hm : m=0
      · rw [hm,monomial_zero'];exact c _ _
      obtain ⟨i,hi⟩ : ∃ i,m i ≠ 0 := by
        by_contra! h'
        exact hm (by ext i;exact h' i)
      let u := m - Finsupp.single i 1
      have he : m = u + Finsupp.single i 1 := by
        ext j
        by_cases hj : i=j
        · subst j
          simp [u];omega
        simp [u,Finsupp.single_apply,hj]
      rw [he,map_add,Finsupp.degree_single] at h
      rw [he,monomial_add_single,pow_one]
      exact step n _ _ (ih u (by omega))
  have hs (s : Finset (σ →₀ ℕ)) (hh : s ⊆ p.support) :
      T n (∑ m ∈ s,monomial m (p.coeff m)) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty];simpa using c n 0
    | @insert m s hm ih =>
      rw [sum_insert hm]
      exact add n _ _ (mono m _ ((le_totalDegree (hh (mem_insert_self ..))).trans hp))
        (ih fun _ hx => hh (mem_insert_of_mem hx))
  exact (as_sum p).symm ▸ hs p.support le_rfl

def base (Q : Ideal (Ext E)) : Ideal (Poly E) := Ideal.comap (inc E) Q

def inclusion (Q : Ideal (Ext E)) : Poly E ⧸ base Q →ₐ[E] Ext E ⧸ Q :=
  Ideal.quotientMapₐ _ (inc E) le_rfl

theorem inclusion_inj (Q : Ideal (Ext E)) : Function.Injective (inclusion Q) := by
  intro x y h
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  change Ideal.Quotient.mk Q (inc E a) = Ideal.Quotient.mk Q (inc E b) at h
  rw [Ideal.Quotient.eq,←map_sub] at h
  exact Ideal.Quotient.eq.mpr h

def eqn (D A : Poly E) := inc E D * W E - inc E A

def liftPoint (D A : Poly E) (x : J → E) : Y → E
  | some i => x i
  | none => eval x A / eval x D

theorem inc_eval (y : Y → E) (F : Poly E) :
    eval y (inc E F) = eval (y ∘ some) F := by
  simp [inc,eval_rename]

theorem inc_thick {y : Y → E} (hf : F ∈ thick (y ∘ some) n) :
    inc E F ∈ thick y n := by
  have h : Ideal.map (inc E) (thick (y ∘ some) 1) ≤ thick y 1 := by
    rw [Ideal.map_le_iff_le_comap]
    intro G hG
    change inc E G ∈ thick y 1
    rw [thick_one,aeval_eq_eval,inc_eval,←aeval_eq_eval]
    exact thick_one.mp hG
  have he : Ideal.map (inc E) (thick (y ∘ some) n) ≤ thick y n := by
    rw [thick_eq_pow,thick_eq_pow y,Ideal.map_pow]
    exact Ideal.pow_right_mono h _
  exact he (Ideal.mem_map_of_mem _ hf)

theorem graph_exists (hp : P.IsPrime) (hs : D ∉ P) (A : Poly E) :
    ∃ Q : Ideal (Ext E), Q.IsPrime ∧ base Q = P ∧ eqn D A ∈ Q := by
  obtain ⟨K,inst,φ,rfl⟩ := prime_map hp
  let v : Y → K := fun i => Option.elim i (φ A / φ D) (fun j => φ (MvPolynomial.X j))
  let ψ : Ext E →+* K := eval₂Hom (φ.comp MvPolynomial.C) v
  have he : ψ.comp (inc E).toRingHom = φ := by
    ext
    · simp [ψ,inc]
    · simp [ψ,inc,v,eval₂Hom_X']
  have hf (p : Poly E) : ψ (inc E p) = φ p := DFunLike.congr_fun he p
  refine ⟨RingHom.ker ψ,RingHom.ker_isPrime _,?_,?_⟩
  · ext p
    change ψ (inc E p) = 0 ↔ φ p = 0
    rw [hf]
  change ψ (eqn D A) = 0
  have hd : φ D ≠ 0 := hs
  have hw : ψ (W E) = φ A / φ D := by simp [ψ,v,W,eval₂Hom_X']
  rw [eqn,map_sub,map_mul,hf,hf,hw,mul_div_cancel₀ _ hd,sub_self]

theorem graph_clear (D A : Poly E) (hd : D.totalDegree+1 ≤ k) (ha : A.totalDegree ≤ k)
    (hf : f.totalDegree ≤ n) :
    ∃ g : Poly E, g.totalDegree ≤ n*k ∧
      inc E D ^ n * f - inc E g ∈ Ideal.span {eqn D A} := by
  let I := Ideal.span {eqn D A}
  let φ := Ideal.Quotient.mk I
  have he : φ (inc E D) * φ (W E) = φ (inc E A) := by
    rw [←map_mul]
    exact Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)
  have ht : ∃ g : Poly E, g.totalDegree ≤ n*k ∧
      φ (inc E D) ^ n * φ f = φ (inc E g) := by
    refine degree_induct (fun m p => ∃ g : Poly E, g.totalDegree ≤ m*k ∧
      φ (inc E D) ^ m * φ p = φ (inc E g)) ?_ ?_ ?_ hf
    · intro m c
      refine ⟨D^m*C c,(totalDegree_mul ..).trans ?_,?_⟩
      · rw [totalDegree_C,add_zero]
        exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (by omega))
      · rw [map_mul (inc E),map_pow (inc E),show inc E (C c) = C c from (inc E).commutes _,
          map_mul φ,map_pow]
    · rintro m p q ⟨g,hg,hp⟩ ⟨g',hg',hq⟩
      exact ⟨g+g',(totalDegree_add ..).trans (max_le hg hg'),
        by rw [map_add,mul_add,hp,hq,map_add,map_add]⟩
    · rintro m p i ⟨g,hg,hp⟩
      rw [Nat.succ_mul]
      cases i with
      | none =>
        refine ⟨g*A,(totalDegree_mul ..).trans (Nat.add_le_add hg ha),?_⟩
        rw [pow_succ,map_mul,mul_mul_mul_comm,hp,he,map_mul,map_mul]
      | some i =>
        refine ⟨g*(D*MvPolynomial.X i),(totalDegree_mul ..).trans
          (Nat.add_le_add hg ((totalDegree_mul ..).trans ?_)),?_⟩
        · rw [totalDegree_X];exact hd
        rw [pow_succ,map_mul,mul_mul_mul_comm,hp,map_mul (inc E),map_mul (inc E)]
        simp only [inc,rename_X,map_mul]
  obtain ⟨g,hg,heq⟩ := ht
  refine ⟨g,hg,Ideal.Quotient.eq.mp ?_⟩
  rw [map_mul,map_pow]
  exact heq

theorem lift_site (he : eqn D A ∈ Q) (hd : eval x D ≠ 0)
    (hx : x ∈ zeroLocus E (base Q)) : liftPoint D A x ∈ zeroLocus E Q := by
  let y := liftPoint D A x
  have hi : Ideal.span {eqn D A} ≤ RingHom.ker (eval y) := by
    rw [Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,eqn,map_sub,map_mul,inc_eval,inc_eval]
    change eval x D * eval y (MvPolynomial.X none) - eval x A = 0
    rw [eval_X]
    change eval x D * (eval x A / eval x D) - eval x A = 0
    rw [mul_div_cancel₀ _ hd,sub_self]
  intro p hp
  obtain ⟨g,_,hg⟩ := graph_clear D A (k:=D.totalDegree+1+A.totalDegree)
    (by omega) (by omega) (le_refl p.totalDegree)
  have hh : g ∈ base Q := by
    have h := (Ideal.span_singleton_le_iff_mem _).mpr he hg
    have hh := Q.sub_mem (Q.mul_mem_left (inc E D ^ p.totalDegree) hp) h
    rw [sub_sub_cancel] at hh
    exact hh
  have h₀ : eval x g = 0 := by rw [←aeval_eq_eval];exact hx g hh
  have h := hi hg
  rw [RingHom.mem_ker,map_sub,map_mul,map_pow,inc_eval,inc_eval] at h
  rw [aeval_eq_eval]
  change eval x D ^ p.totalDegree * eval y p - eval x g = 0 at h
  rw [h₀,sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hd)

theorem graph_dimension (hp : Q.IsPrime) (he : eqn D A ∈ Q) (hd : D ∉ base Q) :
    dim (base Q) = dim Q := by
  refine le_antisymm (natDegree_affineHilbertPolynomial_le_of_injective _ (inclusion_inj Q)) ?_
  let c := D.totalDegree+1+A.totalDegree
  letI := hp
  let δ := Ideal.Quotient.mk Q (inc E D)
  have hδ : δ ≠ 0 := fun h => hd (show inc E D ∈ Q from Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hh (n : ℕ) : affineHilbertFunction Q n ≤ affineHilbertFunction (base Q) (n*c) := by
    let U := quotientDegreeLE Q n
    let T := quotientDegreeLE (base Q) (n*c)
    let μ := LinearMap.mulLeft E (δ^n)
    have hi : Function.Injective μ := fun _ _ h => mul_left_cancel₀ (pow_ne_zero _ hδ) h
    have hs : U.map μ ≤ T.map (inclusion Q).toLinearMap := by
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨p,hp',rfl⟩ := mem_quotientDegreeLE.mp hz
      obtain ⟨g,hg,h⟩ := graph_clear D A (k:=c) (by unfold c;omega) (by unfold c;omega) hp'
      refine ⟨_,mk_mem_quotientDegreeLE hg,?_⟩
      change Ideal.Quotient.mk Q (inc E g) = δ^n * Ideal.Quotient.mk Q p
      unfold δ
      rw [←map_pow,←map_mul]
      exact (Ideal.Quotient.eq.mpr ((Ideal.span_singleton_le_iff_mem _).mpr he h)).symm
    change finrank E U ≤ finrank E T
    rw [(Submodule.equivMapOfInjective μ hi U).finrank_eq,
      (Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) T).finrank_eq]
    exact Submodule.finrank_mono hs
  let M := (affineHilbertPolynomial (base Q)).comp (Polynomial.X * Polynomial.C (c:ℚ))
  have ht : Tendsto (fun n : ℕ => n*c) atTop atTop := by
    exact tendsto_atTop_mono (f:=fun n : ℕ => n)
      (fun n => Nat.le_mul_of_pos_right _ (by unfold c;omega)) tendsto_id
  have hb : ∀ᶠ n : ℕ in atTop, (affineHilbertPolynomial Q).eval (n:ℚ) ≤ M.eval (n:ℚ) := by
    filter_upwards [eventually_eval_affineHilbertPolynomial Q,
      ht.eventually (eventually_eval_affineHilbertPolynomial (base Q))] with n hq hl
    unfold M
    rw [hq,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
      ←Nat.cast_mul,hl]
    exact_mod_cast hh n
  have hn := (Polynomial.natDegree_le_of_eventually_eval_natCast_le
    (eventually_eval_affineHilbertPolynomial_nonneg Q) hb).1
  apply hn.trans
  unfold M
  rw [Polynomial.natDegree_comp]
  have hb' : (Polynomial.X * Polynomial.C (c:ℚ)).natDegree ≤ 1 :=
    (Polynomial.natDegree_mul_le ..).trans (by simp)
  simpa [dim] using Nat.mul_le_mul_left (affineHilbertPolynomial (base Q)).natDegree hb'

section Jets
variable {σ : Type} {U : Ideal (MvPolynomial σ E)} {y : σ → E}
    {H G : MvPolynomial σ E}

theorem inverse_jet (h : eval y H ≠ 0) (n : ℕ) :
    ∃ F, 1-H*F ∈ thick y (n+1) := by
  let c := C (σ:=σ) (eval y H)⁻¹
  have h₁ : 1-H*c ∈ thick y 1 := by
    rw [thick_one,aeval_eq_eval,map_sub,map_one,map_mul,eval_C,mul_inv_cancel₀ h,sub_self]
  induction n with
  | zero => exact ⟨c,h₁⟩
  | succ n ih =>
    obtain ⟨F,hF⟩ := ih
    refine ⟨c+(1-H*c)*F,?_⟩
    rw [show 1-H*(c+(1-H*c)*F) = (1-H*F)*(1-H*c) by ring]
    rw [thick_eq_pow] at hF ⊢
    rw [pow_succ]
    exact Ideal.mul_mem_mul hF h₁

theorem cancel_jet (hh : eval y H ≠ 0) (hu : thick y (n+1) ≤ U)
    (hf : H*G ∈ U) : G ∈ U := by
  obtain ⟨F,hF⟩ := inverse_jet hh n
  rw [show G = F*(H*G)+G*(1-H*F) by ring]
  exact U.add_mem (U.mul_mem_left F hf) (U.mul_mem_left G (hu hF))

end Jets

def sectionAt (F : Poly E) : Embedding E J Y where
  tile := aeval (fun i => Option.elim i F MvPolynomial.X)
  slot := some
  unit := by intro i;rw [aeval_X];rfl

theorem sectionAt_inc (F G : Poly E) : (sectionAt F).tile (inc E G) = G := by
  have he : (sectionAt F).tile.comp (inc E) = AlgHom.id E (Poly E) := by
    ext i
    simp [sectionAt,inc]
  exact DFunLike.congr_fun he G

theorem approximate (hd : eval x D ≠ 0) (A : Poly E) (n : ℕ) :
    ∃ F : Poly E, (sectionAt F).image x = liftPoint D A x ∧ D*F-A ∈ thick x (n+1) := by
  obtain ⟨g,hg⟩ := inverse_jet hd n
  have he : D*(g*A)-A ∈ thick x (n+1) := by
    rw [show D*(g*A)-A = (-A)*(1-D*g) by ring]
    exact Ideal.mul_mem_left _ _ hg
  refine ⟨g*A,?_,he⟩
  have h₁ : D*(g*A)-A ∈ thick x 1 := by
    rw [thick_eq_pow] at he
    have hl := Ideal.pow_le_pow_right (I:=thick x 1) (show 1 ≤ n+1 by omega)
    rw [pow_one] at hl
    exact hl he
  rw [thick_one,aeval_eq_eval,map_sub,map_mul,sub_eq_zero] at h₁
  funext i
  cases i with
  | some i => exact (sectionAt (g*A)).value x i
  | none =>
    change eval x ((sectionAt (g*A)).tile (MvPolynomial.X none)) = eval x A / eval x D
    rw [sectionAt,aeval_X]
    exact (eq_div_iff hd).mpr ((mul_comm _ _).trans h₁)

theorem local_size (he : eqn D A ∈ Q) (hd : eval x D ≠ 0) (n : ℕ) :
    localSize Q (liftPoint D A x) n = localSize (base Q) x n := by
  obtain ⟨g,hg,hg'⟩ := approximate hd A n
  let B := sectionAt g
  let U := base Q ⊔ thick x (n+1)
  let y := liftPoint D A x
  let L := Q ⊔ thick y (n+1)
  have hEq : B.tile (eqn D A) ∈ thick x (n+1) := by
    unfold B
    rw [eqn,map_sub,map_mul,sectionAt_inc,sectionAt_inc]
    change D * aeval (fun i : Y => Option.elim i g MvPolynomial.X) (MvPolynomial.X none) - A ∈ _
    rw [aeval_X]
    exact hg'
  have hloc : L = B.pull U := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · intro p hp
      obtain ⟨q,_,h⟩ := graph_clear D A (k:=D.totalDegree+1+A.totalDegree)
        (by omega) (by omega) (le_refl p.totalDegree)
      have hq : q ∈ base Q := by
        have hh := Q.sub_mem (Q.mul_mem_left (inc E D ^ p.totalDegree) hp)
          ((Ideal.span_singleton_le_iff_mem _).mpr he h)
        rw [sub_sub_cancel] at hh
        exact hh
      have h' : B.tile (inc E D ^ p.totalDegree * p - inc E q) ∈ U := by
        have hle : Ideal.span {eqn D A} ≤ B.pull (thick x (n+1)) :=
          (Ideal.span_singleton_le_iff_mem _).mpr hEq
        exact Ideal.mem_sup_right (hle h)
      have hac (f : Poly E) : B.tile (inc E f) = f := sectionAt_inc g f
      rw [map_sub,map_mul,map_pow,hac,hac] at h'
      have h'' := U.add_mem h' (show q ∈ U from Ideal.mem_sup_left hq)
      rw [sub_add_cancel] at h''
      exact cancel_jet (H:=D ^ p.totalDegree) (by rw [map_pow];exact pow_ne_zero _ hd)
        (show thick x (n+1) ≤ U from le_sup_right) h''
    · change thick y (n+1) ≤ B.pull U
      rw [show y = B.image x from hg.symm]
      exact (B.thick_map x _).trans (Ideal.comap_mono le_sup_right)
    intro p hp
    have hi : ∀ t ∈ U, inc E t ∈ L := by
      intro t ht
      obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp ht
      rw [map_add]
      exact L.add_mem (Ideal.mem_sup_left ha)
        (Ideal.mem_sup_right (inc_thick (y:=y) hb))
    have hw : inc E g - W E ∈ L := by
      have hm := hi _ (Ideal.mem_sup_right hg')
      rw [map_sub,map_mul] at hm
      refine cancel_jet (y:=y) (H:=inc E D) (by rw [inc_eval];exact hd)
        (show thick y (n+1) ≤ L from le_sup_right) ?_
      rw [mul_sub]
      have h₀ := L.sub_mem hm (show eqn D A ∈ L from Ideal.mem_sup_left he)
      rw [eqn,sub_sub_sub_cancel_right] at h₀
      exact h₀
    have hc : inc E (B.tile p) - p ∈ L := by
      let π := Ideal.Quotient.mkₐ E L
      have hh : π.comp ((inc E).comp B.tile) = π := by
        ext i
        cases i with
        | some i =>
          rw [AlgHom.comp_apply,AlgHom.comp_apply,show B.tile (MvPolynomial.X (some i)) =
            MvPolynomial.X i from B.unit i]
          simp [inc]
        | none =>
          rw [AlgHom.comp_apply,AlgHom.comp_apply]
          change Ideal.Quotient.mk L (inc E (aeval
            (fun i : Y => Option.elim i g MvPolynomial.X) (MvPolynomial.X none))) =
            Ideal.Quotient.mk L (W E)
          rw [aeval_X]
          exact Ideal.Quotient.eq.mpr hw
      exact Ideal.Quotient.eq.mp (DFunLike.congr_fun hh p)
    have ht := L.sub_mem (hi (B.tile p) hp) hc
    rw [sub_sub_cancel] at ht
    exact ht
  rw [←B.local_eq (base Q) x n]
  unfold localSize
  rw [B.pull_local]
  exact congrArg (fun I : Ideal (Ext E) => finrank E (Ext E ⧸ I)) hloc

end Aster71.Pole
end


/-! Filtered rank on the derivative graph. A layer with W exponent k
has the forced factor S^(2*k-m) when k is above m/2. Multiples of D in
this layer reduce to the preceding layer by D W = A. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y

section Subspace
variable {E U : Type} [Field E] [CommRing U] [Algebra E U]

def times (x : U) (V : Submodule E U) := V.map (LinearMap.mul E U x)

instance times_finite {x : U} {V : Submodule E U} [FiniteDimensional E V] :
    FiniteDimensional E (times x V) := by unfold times;infer_instance

theorem times_rank [IsDomain U] {x : U} (hx : x ≠ 0) (V : Submodule E U) :
    finrank E (times x V) = finrank E V :=
  (Submodule.equivMapOfInjective (LinearMap.mul E U x)
    (fun _ _ h => mul_left_cancel₀ hx h) V).finrank_eq.symm

theorem residual_rank [IsDomain U] {D x : U} (hD : D ≠ 0)
    {V M P : Submodule E U} [FiniteDimensional E V] [FiniteDimensional E M]
    (h₁ : ∀ z ∈ P, D*z ∈ V) (h₂ : ∀ z ∈ P, x*(D*z) ∈ M) :
    finrank E (M ⊔ times x V : Submodule E U) + finrank E P ≤ finrank E M + finrank E V := by
  by_cases hx : x = 0
  · have h : times x V = ⊥ := by simp [times,hx]
    rw [h,sup_bot_eq]
    have h' : times D P ≤ V := by rintro _ ⟨z,hz,rfl⟩;exact h₁ z hz
    exact Nat.add_le_add_left ((times_rank hD P).ge.trans (Submodule.finrank_mono h')) _
  have hi : times (x*D) P ≤ M ⊓ times x V := by
    rintro _ ⟨z,hz,rfl⟩
    change x*D*z ∈ M ⊓ times x V
    rw [mul_assoc]
    exact ⟨h₂ z hz,D*z,h₁ z hz,rfl⟩
  have he := Submodule.finrank_sup_add_finrank_inf_eq M (times x V)
  have hr := Submodule.finrank_mono hi
  rw [times_rank (mul_ne_zero hx hD)] at hr
  rw [times_rank hx V] at he
  omega
end Subspace

variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {R : Driver E} {D A S F : Poly E} {Q : Ideal (Ext E)} {x y : Ext E ⧸ Q}
  {s v a w l m n i j k z r t : ℕ} {B : Box J}

abbrev up (Q : Ideal (Ext E)) (F : Poly E) := Ideal.Quotient.mk Q (inc E F)
abbrev pole (Q : Ideal (Ext E)) := Ideal.Quotient.mk Q (W E)

def level (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (n : ℕ) :=
  (B.view (base Q) (B.a*n/(500*l)) (B.b*n/(500*l))).map (inclusion Q).toLinearMap

def H (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (n : ℕ) := finrank E (level B l Q n)

instance level_finite : FiniteDimensional E (level B l Q n) := by unfold level;infer_instance

theorem level_iff : x ∈ level B l Q n ↔
    ∃ f ∈ B.frame E (B.a*n/(500*l)) (B.b*n/(500*l)), up Q f = x := by
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨f,hf,rfl⟩ := B.mem_view.mp hu
    exact ⟨f,hf,rfl⟩
  · rintro ⟨f,hf,rfl⟩
    exact ⟨_,B.mem_view.mpr ⟨f,hf,rfl⟩,rfl⟩

theorem H_eq : H B l Q n =
    B.size (base Q) (B.a*n/(500*l)) (B.b*n/(500*l)) :=
  (Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) _).finrank_eq.symm

theorem H_chart (hl : 0 < l) (B : Box J) (Q : Ideal (Ext E)) (n : ℕ) :
    H B l Q (n*(500*l)) = affineHilbertFunction ((B.chart E).pull (base Q)) n := by
  rw [H_eq,←mul_assoc B.a n,←mul_assoc B.b n, Nat.mul_div_cancel _ (by omega : 0 < 500*l),
    Nat.mul_div_cancel _ (by omega : 0 < 500*l),B.size_chart]

theorem level_mono (hm : n ≤ m) : level B l Q n ≤ level B l Q m :=
  Submodule.map_mono (B.view_mono
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ hm))
    (Nat.div_le_div_right (Nat.mul_le_mul_left _ hm)))

theorem H_mono (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) : Monotone (H B l Q) :=
  fun _ _ h => Submodule.finrank_mono (level_mono h)

theorem level_mul (hl : 0 < l) (hx : x ∈ level B l Q i) (hy : y ∈ level B l Q j) :
    x*y ∈ level B l Q (i+j) := by
  obtain ⟨p,hp,rfl⟩ := level_iff.mp hx
  obtain ⟨q,hq,rfl⟩ := level_iff.mp hy
  have hb (b : ℕ) : b*i/(500*l) + b*j/(500*l) ≤ b*(i+j)/(500*l) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 500*l),add_mul,mul_add]
    exact Nat.add_le_add (Nat.div_mul_le_self ..) (Nat.div_mul_le_self ..)
  exact level_iff.mpr ⟨_,B.frame_mono (hb _) (hb _) (B.frame_mul hp hq),
    by simp only [up,map_mul]⟩

theorem level_one (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (n : ℕ) :
    (1 : Ext E ⧸ Q) ∈ level B l Q n :=
  level_iff.mpr ⟨_,B.one_frame E _ _,by simp [up]⟩

theorem level_pow (hl : 0 < l) (hx : x ∈ level B l Q i) (n : ℕ) :
    x^n ∈ level B l Q (n*i) := by
  induction n with
  | zero => rw [pow_zero];exact level_one ..
  | succ n ih => rw [pow_succ,Nat.succ_mul];exact level_mul hl ih hx

theorem level_of_cap (hs : Speeds B l s v) (ho : WeightCap (fun _ => 1) a F)
    (ht : WeightCap Fin.val w F) (ha : 500*a ≤ n*s) (hw : 500*w ≤ n*v) :
    up Q F ∈ level B l Q n := by
  have hl : 0 < 500*l := by have := hs.pos;omega
  refine level_iff.mpr ⟨F,B.mem_frame.mpr ⟨?_,?_⟩,rfl⟩
  · rw [hs.first]
    apply ho.mono
    rw [Nat.le_div_iff_mul_le hl]
    calc
      _ = l*(500*a) := by ring
      _ ≤ l*(n*s) := Nat.mul_le_mul_left _ ha
      _ = l*s*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hs.horizontal
  · rw [hs.second]
    apply ht.mono
    rw [Nat.le_div_iff_mul_le hl]
    calc
      _ = l*(500*w) := by ring
      _ ≤ l*(n*v) := Nat.mul_le_mul_left _ hw
      _ = l*v*n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hs.vertical

/-- D and A can use the wider allowance 261. S always fits in 252. -/
structure Room (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (D A S : Poly E) : Prop where
  pos : 0 < l
  nonzero : up Q D ≠ 0
  graph : pole Q * up Q D = up Q A
  den : up Q D ∈ level B l Q 261
  num : up Q A ∈ level B l Q 261
  lastSlot : up Q S ∈ level B l Q 252

theorem room (hs : Speeds B l s v) (hs' : 161 ≤ s) (hv : 161 ≤ v)
    (hz : Data R (s/2) ((v+1)/2)) (hd : sep R ∉ base Q) (he : eqn (sep R) (num d R) ∈ Q) :
    Room B l Q (sep R) (num d R) (last R) := by
  refine ⟨hs.pos,fun h => hd (show inc E (sep R) ∈ Q from Ideal.Quotient.eq_zero_iff_mem.mp h),?_,?_,?_,?_⟩
  · rw [mul_comm]
    exact (show up Q (sep R) * pole Q = up Q (num d R) by
      unfold up pole
      rw [←map_mul]
      exact Ideal.Quotient.eq.mpr he)
  · exact level_of_cap hs hz.sep_bounds.1 hz.sep_bounds.2 (by omega) (by omega)
  · exact level_of_cap hs (hz.num_bounds d).1 (hz.num_bounds d).2 (by omega) (by omega)
  · exact level_of_cap hs hz.last_bounds.1 hz.last_bounds.2 (by omega) (by omega)

/-- Exponent of S that is present after combining W and V powers. -/
def need (m k : ℕ) := 2*k-m
def width (m k : ℕ) := 252*(m-need m k)
def factor (Q : Ideal (Ext E)) (S : Poly E) (m k : ℕ) := pole Q ^ k * up Q S ^ need m k
def layer (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (S : Poly E) (m z k : ℕ) :=
  times (factor Q S m k) (level B l Q (width m k + 261*(z+1)))

def rows (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (S : Poly E) (m z : ℕ) :
    ℕ → Submodule E (Ext E ⧸ Q)
  | 0 => layer B l Q S m z 0
  | k+1 => rows B l Q S m z k ⊔ layer B l Q S m z (k+1)

instance layer_finite : FiniteDimensional E (layer B l Q S m z k) := by unfold layer;infer_instance
instance rows_finite : FiniteDimensional E (rows B l Q S m z k) := by
  induction k with
  | zero => rw [rows];infer_instance
  | succ k ih => rw [rows];infer_instance

theorem inside_rows (h : i ≤ k) : layer B l Q S m z i ≤ rows B l Q S m z k := by
  induction k with
  | zero => rw [show i=0 by omega,rows]
  | succ k ih =>
    rw [rows]
    rcases eq_or_lt_of_le h with he|he
    · rw [he];exact le_sup_right
    exact (ih (by omega)).trans le_sup_left

theorem Room.reduction (h : Room B l Q D A S) (hk : k+1 ≤ m)
    (hx : x ∈ level B l Q (width m (k+1)+261*z)) :
    factor Q S m (k+1) * (up Q D*x) ∈ rows B l Q S m z k := by
  let j := need m (k+1)-need m k
  have hsum : need m k+j = need m (k+1) := by unfold j need;omega
  have hn : 252*j+(261+(width m (k+1)+261*z)) ≤ width m k + 261*(z+1) := by
    unfold width j need
    omega
  have hy := level_mul h.pos (level_pow h.pos h.lastSlot j) (level_mul h.pos h.num hx)
  apply inside_rows (le_refl k)
  refine ⟨_,level_mono (by rw [mul_comm j];exact hn) hy,?_⟩
  change factor Q S m k * _ = _
  rw [factor,factor,←hsum,pow_add,pow_succ,←h.graph]
  ring

theorem Room.bound [Q.IsPrime] (h : Room B l Q D A S) (hk : k ≤ m) (z : ℕ) :
    finrank E (rows B l Q S m z k) +
        ∑ i ∈ range k, H B l Q (width m (i+1)+261*z) ≤
      H B l Q (252*m+261*(z+1)) + ∑ i ∈ range k, H B l Q (width m (i+1)+261*(z+1)) := by
  induction k with
  | zero =>
    have he : factor Q S m 0 = 1 := by simp [factor,need]
    rw [rows,layer,he,times_rank one_ne_zero,
      show width m 0 = 252*m by unfold width need;omega]
    simp [H]
  | succ k ih =>
    have step := residual_rank (M:=rows B l Q S m z k)
      (V:=level B l Q (width m (k+1)+261*(z+1)))
      (P:=level B l Q (width m (k+1)+261*z)) h.nonzero
      (fun _ hx => level_mono (by omega) (level_mul h.pos h.den hx))
      (fun _ hx => h.reduction hk hx)
    rw [rows,sum_range_succ,sum_range_succ]
    simp only [layer,H] at *
    have hb := ih (by omega)
    omega

/-- Products of chart slots, before collecting equal powers of W. -/
inductive Cover (B : Box J) (l : ℕ) (Q : Ideal (Ext E)) (S : Poly E) (m : ℕ) :
    (Ext E ⧸ Q) → Prop
  | single (r j : ℕ) (x : Ext E ⧸ Q) (hr : 2*r+j ≤ m)
      (hx : x ∈ level B l Q (252*(m-j))) :
      Cover B l Q S m (pole Q ^ r * (up Q S * pole Q)^j * x)
  | add {x y : Ext E ⧸ Q} (hx : Cover B l Q S m x) (hy : Cover B l Q S m y) :
      Cover B l Q S m (x+y)

namespace Cover
theorem mul_single (hl : 0 < l) (hx : Cover B l Q S m x) (hr : 2*r+j ≤ n)
    (hy : y ∈ level B l Q (252*(n-j))) :
    Cover B l Q S (m+n) (x * (pole Q ^ r * (up Q S*pole Q)^j * y)) := by
  induction hx with
  | single p q u hp hu =>
    have hz := single (S:=S) (m:=m+n) (p+r) (q+j) (u*y)
      (by omega) (level_mono (by omega) (level_mul hl hu hy))
    rw [pow_add,pow_add] at hz
    convert hz using 1
    ring
  | add _ _ ih iq => rw [add_mul];exact ih.add iq

theorem mul (hl : 0 < l) (hx : Cover B l Q S m x) (hy : Cover B l Q S n y) :
    Cover B l Q S (m+n) (x*y) := by
  induction hy with
  | single r j u hr hu => exact mul_single hl hx hr hu
  | add _ _ ih iq => rw [mul_add];exact ih.add iq

theorem collect (hl : 0 < l) (hS : up Q S ∈ level B l Q 252) (hx : Cover B l Q S m x) (z : ℕ) :
    x ∈ rows B l Q S m z m := by
  induction hx with
  | single r j u hr hu =>
    let k := r+j
    have hk : k ≤ m := by unfold k;omega
    have hj : need m k ≤ j := by unfold need k;omega
    let p := j-need m k
    have hj' : need m k+p=j := by unfold p;omega
    have hv := level_mul hl (level_pow hl (show up Q S ∈ level B l Q 252 from by
      exact hS) p) hu
    have hw : p*252+252*(m-j) ≤ width m k+261*(z+1) := by unfold width;omega
    apply inside_rows hk
    refine ⟨_,level_mono hw hv,?_⟩
    change factor Q S m k * _ = _
    rw [factor,show k = r+j from rfl,pow_add,mul_pow]
    have he : up Q S ^ need m k * up Q S ^ p = up Q S ^ j := by rw [←pow_add,hj']
    rw [←he]
    ring
  | add _ _ ih iq => exact Submodule.add_mem _ ih iq

theorem slot (hl : 0 < l) (i : Slots B l) :
    Cover B l Q (last R) (500*l) (Ideal.Quotient.mk Q ((chart B hl R).tile (MvPolynomial.X i))) := by
  have he : (chart B hl R).tile (MvPolynomial.X i) = tile B l R i := aeval_X ..
  rw [he]
  cases i with
  | inr j =>
    have h := single (S:=last R) (m:=500*l) 0 j.val 1 (by omega)
      (level_one B l Q (252*(500*l-j.val)))
    simpa [tile,V,up,pole] using h
  | inl z =>
    obtain ⟨p,i⟩ := z
    have hm : monomial p.val 1 ∈ B.frame E (B.a*252) (B.b*252) := by
      rw [Box.frame,mem_restrictSupport_iff]
      rw [support_monomial,ite_eq_right one_ne_zero,Finset.coe_singleton,Set.singleton_subset_iff]
      exact p.property
    have hz : up Q (monomial p.val 1) ∈ level B l Q (252*(500*l-0)) := by
      apply level_iff.mpr
      rw [Nat.sub_zero,←mul_assoc B.a 252,←mul_assoc B.b 252,Nat.mul_div_cancel _ (by omega : 0 < 500*l),
        Nat.mul_div_cancel _ (by omega : 0 < 500*l)]
      exact ⟨_,hm,rfl⟩
    have h := single (S:=last R) (m:=500*l) i.val 0 _ (by omega) hz
    simpa [tile,up,pole,mul_comm] using h

theorem polynomial (hl : 0 < l) {p : MvPolynomial (Slots B l) E} (hp : p.totalDegree ≤ n) :
    Cover B l Q (last R) (n*(500*l)) (Ideal.Quotient.mk Q ((chart B hl R).tile p)) := by
  refine degree_induct (fun k f =>
    Cover B l Q (last R) (k*(500*l)) (Ideal.Quotient.mk Q ((chart B hl R).tile f))) ?_ ?_ ?_ hp
  · intro k c
    have hh : up Q (C c) ∈ level B l Q (252*(k*(500*l)-0)) := by
      exact level_iff.mpr ⟨_,B.mem_frame.mpr ⟨(WeightCap.const c).mono (Nat.zero_le _),
        (WeightCap.const c).mono (Nat.zero_le _)⟩,rfl⟩
    have h := single (S:=last R) (m:=k*(500*l)) 0 0 _ (by omega) hh
    rw [show (chart B hl R).tile (C c) = C c from (chart B hl R).tile.commutes c]
    simpa [up,inc] using h
  · intro k p q hp hq
    rw [map_add,map_add]
    exact hp.add hq
  · intro k p i hp
    rw [map_mul,map_mul,Nat.succ_mul]
    exact mul hl hp (slot hl i)

end Cover

def graph_view (hl : 0 < l) (R : Driver E) (Q : Ideal (Ext E)) (n : ℕ) :=
  (quotientDegreeLE ((chart B hl R).pull Q) n).map ((chart B hl R).factor Q).toLinearMap

instance graph_finite {hl : 0 < l} :
    FiniteDimensional E (graph_view (B:=B) hl R Q n) := by unfold graph_view;infer_instance

def graphH (B : Box J) (hl : 0 < l) (R : Driver E) (Q : Ideal (Ext E)) (n : ℕ) :=
  affineHilbertFunction ((chart B hl R).pull Q) n

theorem graphH_rank (hl : 0 < l) (R : Driver E) (Q : Ideal (Ext E)) (n : ℕ) :
    graphH B hl R Q n = finrank E (graph_view (B:=B) hl R Q n) :=
  (Submodule.equivMapOfInjective ((chart B hl R).factor Q).toLinearMap
    ((chart B hl R).factor_bij Q).1 _).finrank_eq

theorem graphH_lower (hl : 0 < l) (B : Box J) (R : Driver E) (Q : Ideal (Ext E)) (n : ℕ) :
    affineHilbertFunction ((B.chart E).pull (base Q)) (252*n) ≤ graphH B hl R Q n := by
  rw [← B.size_chart,graphH_rank]
  have hle : (B.view (base Q) (B.a*(252*n)) (B.b*(252*n))).map
      (inclusion Q).toLinearMap ≤ graph_view (B:=B) hl R Q n := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨p,hp,rfl⟩ := B.mem_view.mp hx
    obtain ⟨hp₁,hp₂⟩ := B.mem_frame.mp hp
    obtain ⟨g,hg,he⟩ := chart_base B (R:=R) hl hp₁ hp₂ (r:=0) (by omega)
    rw [pow_zero,mul_one] at he
    refine ⟨_,mk_mem_quotientDegreeLE hg,?_⟩
    change Ideal.Quotient.mk Q ((chart B hl R).tile g) = Ideal.Quotient.mk Q (inc E p)
    rw [he]
  exact (Submodule.equivMapOfInjective (inclusion Q).toLinearMap (inclusion_inj Q) _).finrank_eq.trans_le
    (Submodule.finrank_mono hle)

theorem Room.raw [Q.IsPrime] (h : Room B l Q D A (last R)) (n z : ℕ) :
    graphH B h.pos R Q n + ∑ i ∈ range (n*(500*l)), H B l Q (width (n*(500*l)) (i+1)+261*z) ≤
      H B l Q (252*(n*(500*l))+261*(z+1)) +
      ∑ i ∈ range (n*(500*l)), H B l Q (width (n*(500*l)) (i+1)+261*(z+1)) := by
  have hle : graph_view (B:=B) h.pos R Q n ≤ rows B l Q (last R) (n*(500*l)) z (n*(500*l)) := by
    rintro _ ⟨u,hu,rfl⟩
    obtain ⟨p,hp,rfl⟩ := mem_quotientDegreeLE.mp hu
    exact Cover.collect h.pos h.lastSlot (Cover.polynomial h.pos hp) z
  rw [graphH_rank]
  exact (Nat.add_le_add_right (Submodule.finrank_mono hle) _).trans (h.bound le_rfl z)

theorem Room.telescope [Q.IsPrime] (h : Room B l Q D A (last R)) (n z : ℕ) :
    z*graphH B h.pos R Q n + ∑ i ∈ range (n*(500*l)), H B l Q (width (n*(500*l)) (i+1)) ≤
      z*H B l Q (252*(n*(500*l))+261*z) +
      ∑ i ∈ range (n*(500*l)), H B l Q (width (n*(500*l)) (i+1)+261*z) := by
  induction z with
  | zero => simp
  | succ z ih =>
    have hm := Nat.mul_le_mul_left z (H_mono B l Q
      (show 252*(n*(500*l))+261*z ≤ 252*(n*(500*l))+261*(z+1) by omega))
    have hs := h.raw n z
    rw [Nat.succ_mul z,Nat.succ_mul z]
    omega

end Aster71.Pole
end


/-! A common shift of all layers makes the lost ranks telescope before
we round to the original chart. This removes the need to control any
quasipolynomial of the fractional degree. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry
open scoped Classical

section Estimates
open Polynomial
variable {P : Polynomial ℚ}

theorem eval_quad (h : P.natDegree ≤ 2) (x : ℚ) :
    P.eval x = P.coeff 2*x^2 + P.coeff 1*x + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (show P.natDegree < 3 by omega)]
  simp [sum_range_succ]
  ring

theorem eval_line (h : P.natDegree ≤ 1) (x : ℚ) :
    P.eval x = P.coeff 1*x + P.coeff 0 := by
  rw [Polynomial.eval_eq_sum_range' (show P.natDegree < 2 by omega)]
  simp [sum_range_succ]
  ring

theorem coeff_quad_le (h : P.natDegree ≤ 2) {a b c : ℚ}
    (he : ∀ᶠ n : ℕ in atTop, P.eval (n:ℚ) ≤ a*(n:ℚ)^2+b*n+c) :
    P.coeff 2 ≤ a := by
  let M := Polynomial.monomial 2 a + Polynomial.monomial 1 b + Polynomial.C c
  have hm : M.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_add_le ..).trans (max_le ?_ (by simp))
    exact (Polynomial.natDegree_add_le ..).trans
      (max_le (Polynomial.natDegree_monomial_le _) ((Polynomial.natDegree_monomial_le _).trans (by decide)))
  have hh : ∀ᶠ n : ℕ in atTop, P.eval (n:ℚ) ≤ M.eval (n:ℚ) := by
    simpa only [M,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_C,pow_one] using he
  have ht := Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le h hm hh
  simpa [M,Polynomial.coeff_monomial] using ht

theorem coeff_line_ge (h : P.natDegree ≤ 1) {a b : ℚ}
    (he : ∀ᶠ n : ℕ in atTop, a*(n:ℚ)+b ≤ P.eval (n:ℚ)) :
    a ≤ P.coeff 1 := by
  let M := Polynomial.monomial 1 a + Polynomial.C b
  have hm : M.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le ..).trans (max_le (Polynomial.natDegree_monomial_le _) (by simp))
  have hh : ∀ᶠ n : ℕ in atTop, M.eval (n:ℚ) ≤ P.eval (n:ℚ) := by
    simpa only [M,Polynomial.eval_add,Polynomial.eval_monomial,Polynomial.eval_C,pow_one] using he
  have ht := Polynomial.coeff_le_of_natDegree_le_of_eventually_eval_natCast_le hm h hh
  simpa [M,Polynomial.coeff_monomial] using ht

theorem ramp_sum (n : ℕ) :
    (∑ i ∈ range n, ((n:ℚ) - i - 1)) = n*(n-1:ℚ)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have hh : ∑ i ∈ range n, ((n:ℚ)+1-i-1) =
        ∑ i ∈ range n, (((n:ℚ)-i-1)+1) := by
      exact sum_congr rfl fun i _ => by ring
    rw [hh,sum_add_distrib,ih,sum_const,card_range,nsmul_eq_mul]
    ring

theorem area (n : ℕ) :
    (∑ i ∈ range (n+n), (width (n+n) (i+1) : ℚ)) ≤ 252*3*((n+n:ℕ):ℚ)^2/4 := by
  rw [sum_range_add]
  have hf : (∑ i ∈ range n, (width (n+n) (i+1) : ℚ)) = n*(252*(n+n:ℚ)) := by
    have hh (i : ℕ) (hi : i ∈ range n) : width (n+n) (i+1) = 252*(n+n) := by
      have := mem_range.mp hi
      unfold width need
      omega
    rw [sum_congr rfl (fun i hi => Nat.cast_inj (R:=ℚ) |>.mpr (hh i hi)),sum_const,card_range,nsmul_eq_mul]
    push_cast
    rfl
  have ht : (∑ i ∈ range n, (width (n+n) (n+i+1) : ℚ)) =
      504*(∑ i ∈ range n, ((n:ℚ)-i-1)) := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro i hi
    have he := mem_range.mp hi
    have hh : width (n+n) (n+i+1) = 504*(n-(i+1)) := by unfold width need;omega
    rw [hh,Nat.cast_mul,Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hf,ht,ramp_sum]
  push_cast
  linarith [Nat.cast_nonneg (α:=ℚ) n]

/-- Bound the error of one long difference. Only finitely many initial
values can be off the Hilbert polynomial. -/
theorem difference {f : ℕ → ℕ} (hm : Monotone f) (hp : P.natDegree ≤ 2)
    (he : ∀ᶠ n : ℕ in atTop, P.eval (n:ℚ) = (f n:ℚ)) :
    ∃ d : ℚ, ∀ n : ℕ, (f (n+26101):ℚ) ≤ (f n:ℚ) + 2*P.coeff 2*26101*n + d := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 he
  let D := fun n : ℕ => (f (n+26101):ℚ) - f n - 2*P.coeff 2*26101*n
  let u := P.coeff 2 * 26101^2 + P.coeff 1 * 26101
  refine ⟨max u (∑ i ∈ range k, |D i|),fun n => ?_⟩
  by_cases h : n < k
  · have hh : |D n| ≤ ∑ i ∈ range k, |D i| :=
      single_le_sum (f:=fun i => |D i|) (fun _ _ => abs_nonneg _) (mem_range.mpr h)
    have hx := (le_abs_self (D n)).trans (hh.trans (le_max_right u _))
    unfold D at hx ⊢
    linarith only [hx]
  have h₁ := hk n (by omega)
  have h₂ := hk (n+26101) (by omega)
  rw [←h₁,←h₂,eval_quad hp,eval_quad hp]
  push_cast
  have hh := le_max_left u (∑ i ∈ range k, |D i|)
  unfold u at hh ⊢
  linarith only [hh]

end Estimates

local notation "J" => Fin 4
local notation "Y" => Option J
variable {E : Type} [Field E] {Q : Ideal (MvPolynomial Y E)}
  {R : Driver E} {D A : MvPolynomial J E} {B : Box J} {l : ℕ}

theorem H_diff (hl : 0 < l) (hd : dim (base Q) = 2) (B : Box J) :
    ∃ d : ℚ, ∀ t : ℕ, (H B l Q (t+261*(100*(500*l))):ℚ) ≤
      H B l Q t + (2 * coeff (B.chart E) (base Q) 2 * 26101 / (500*l:ℚ))*t + d := by
  let P := (B.chart E).pull (base Q)
  have hm : Monotone (affineHilbertFunction P) := by
    intro i j h
    unfold P
    rw [←H_chart hl,←H_chart hl]
    exact H_mono B l Q (Nat.mul_le_mul_right _ h)
  have hp : dim P = 2 := ((B.chart E).dimension (base Q)).trans hd
  obtain ⟨d,h⟩ := difference hm hp.le (eventually_eval_affineHilbertPolynomial P)
  refine ⟨d,fun t => ?_⟩
  let n := t/(500*l)
  have h₁ : n*(500*l) ≤ t := Nat.div_mul_le_self ..
  have h₂ : t < (n+1)*(500*l) := by
    rw [mul_comm]
    exact Nat.lt_mul_div_succ _ (by omega)
  have hu := H_mono B l Q
    (show t+261*(100*(500*l)) ≤ (n+26101)*(500*l) by
      rw [add_mul] at h₂ ⊢
      omega)
  have hv := H_mono B l Q h₁
  rw [H_chart hl] at hu hv
  let c := coeff (B.chart E) (base Q) 2
  have hc : 0 ≤ c := coeff_nonneg hd.le
  have ht : (n:ℚ) ≤ t/(500*l:ℚ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast h₁
  have hz := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*c*26101 by positivity)
  rw [←mul_div_assoc,mul_comm (2*c*26101) (t:ℚ),mul_div_assoc,mul_comm (t:ℚ)] at hz
  exact (Nat.cast_le.mpr hu).trans ((h n).trans
    (add_le_add (add_le_add (Nat.cast_le.mpr hv) hz) le_rfl))

theorem fraction_bound {N m n : ℕ} (hN : 0 < N) (hm : m = n*N)
    (h2 : ∃ z, m=z+z) {c d b u f : ℚ} (hc : 0 ≤ c)
    (hs : (100*N:ℚ)*f ≤
      (100*N:ℚ)*(c*(252*n+26100:ℚ)^2+b*(252*n+26100:ℚ)+u) +
      (2*c*26101/N)*(∑ i ∈ range m,(width m (i+1):ℚ)) + m*d) :
    f ≤ (162200*c)*(n:ℚ)^2 +
        (2*c*252*26100 + b*252+d/100)*(n:ℚ) +
        (c*26100^2 + b*26100+u) := by
  have hw : (∑ i ∈ range m,(width m (i+1):ℚ)) ≤ 252*3*(m:ℚ)^2/4 := by
    obtain ⟨z,hz⟩ := h2
    rw [hz]
    exact area z
  have ht := mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*c*26101/(N:ℚ) by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (100*N:ℚ))
  refine hs.trans ?_
  refine (add_le_add (add_le_add le_rfl ht) le_rfl).trans ?_
  rw [hm,Nat.cast_mul]
  have he : (2*c*26101/N)*(252*3*((n:ℚ)*N)^2/4) =
      2*c*26101*252*3*(n:ℚ)^2*N/4 := by
    field_simp
    <;> ring
  rw [he]
  linarith only [show 0 ≤ c*(n:ℚ)^2*N by positivity]

theorem Room.estimate [Q.IsPrime] (h : Room B l Q D A (last R))
    (hd : dim (base Q) = 2) :
    ∃ a b : ℚ, ∀ᶠ n : ℕ in atTop, (graphH B h.pos R Q n : ℚ) ≤
      (162200*coeff (B.chart E) (base Q) 2)*(n:ℚ)^2+a*n+b := by
  let N := 500*l
  let T := 100*N
  let p := affineHilbertPolynomial ((B.chart E).pull (base Q))
  let c := coeff (B.chart E) (base Q) 2
  have hc : 0 ≤ c := coeff_nonneg hd.le
  have hp : p.natDegree ≤ 2 := ((B.chart E).dimension _).trans_le hd.le
  have hl := h.pos
  have hN : 0 < N := by unfold N;omega
  obtain ⟨d,hf⟩ := H_diff h.pos hd B
  refine ⟨2*c*252*26100+p.coeff 1*252+d/100,
    c*26100^2+p.coeff 1*26100+p.coeff 0,?_⟩
  obtain ⟨r,hr⟩ := eventually_atTop.1 (eventually_eval_affineHilbertPolynomial
    ((B.chart E).pull (base Q)))
  filter_upwards [eventually_ge_atTop r] with n hn
  let m := n*N
  have hm : ∃ z,m=z+z := ⟨n*(250*l),by unfold m N;ring⟩
  refine fraction_bound (N:=N) (m:=m) hN rfl hm hc ?_
  have ht := h.telescope n T
  have hv : (H B l Q (252*m+261*T):ℚ) =
      c*(252*n+26100:ℚ)^2+p.coeff 1*(252*n+26100:ℚ)+p.coeff 0 := by
    rw [show 252*m+261*T = (252*n+26100)*(500*l) by unfold m T N;ring,H_chart h.pos,
        ←hr _ (show r ≤ 252*n+26100 by omega)]
    rw [eval_quad hp]
    push_cast
    rfl
  have hsum : (∑ i ∈ range m,(H B l Q (width m (i+1)+261*T):ℚ)) ≤
      ∑ i ∈ range m, ((H B l Q (width m (i+1)):ℚ) +
        (2*c*26101/(N:ℚ))*(width m (i+1):ℚ)+d) := by
    refine sum_le_sum fun i hi => ?_
    have h' := hf (width m (i+1))
    simpa only [T,N,Nat.cast_mul,Nat.cast_ofNat] using h'
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at hsum
  have ht' : (T:ℚ)*graphH B h.pos R Q n + (∑ i ∈ range m, (H B l Q (width m (i+1)):ℚ)) ≤
      T*(H B l Q (252*m+261*T):ℚ) +
      ∑ i ∈ range m, (H B l Q (width m (i+1)+261*T):ℚ) := by
    exact_mod_cast ht
  rw [hv] at ht'
  rw [show (100:ℚ)*N = T by unfold T;push_cast;rfl]
  linarith only [ht',hsum]

theorem Room.upper [Q.IsPrime] (h : Room B l Q D A (last R))
    (hd : dim (base Q) = 2) (hq : dim Q = 2) :
    coeff (chart B h.pos R) Q 2 ≤ 162200 * coeff (B.chart E) (base Q) 2 := by
  obtain ⟨a,b,he⟩ := h.estimate hd
  let I := (chart B h.pos R).pull Q
  have hi : (affineHilbertPolynomial I).natDegree ≤ 2 :=
    ((chart B h.pos R).dimension Q).trans_le hq.le
  apply coeff_quad_le hi (b:=a) (c:=b)
  filter_upwards [he,eventually_eval_affineHilbertPolynomial I] with n hn hl
  rw [hl]
  exact hn

theorem lower (hl : 0 < l) (B : Box J) (R : Driver E)
    (hd : dim (base Q) = 1) (hq : dim Q = 1) :
    251 * coeff (B.chart E) (base Q) 1 ≤ coeff (chart B hl R) Q 1 := by
  let I := (chart B hl R).pull Q
  let P := (B.chart E).pull (base Q)
  have hi : (affineHilbertPolynomial I).natDegree ≤ 1 :=
    ((chart B hl R).dimension Q).trans_le hq.le
  have hp : (affineHilbertPolynomial P).natDegree ≤ 1 :=
    ((B.chart E).dimension _).trans_le hd.le
  refine le_trans (mul_le_mul_of_nonneg_right (by norm_num : (251:ℚ) ≤ 252)
    (coeff_nonneg (B:=B.chart E) hd.le)) ?_
  apply coeff_line_ge hi (b:=(affineHilbertPolynomial P).coeff 0)
  obtain ⟨r,hr⟩ := eventually_atTop.1 (eventually_eval_affineHilbertPolynomial P)
  filter_upwards [eventually_ge_atTop r,eventually_eval_affineHilbertPolynomial I] with n hn he
  have ht := hr (252*n) (by omega)
  rw [eval_line hp] at ht
  push_cast at ht
  rw [he]
  have hu : (affineHilbertFunction P (252*n):ℚ) ≤ affineHilbertFunction I n :=
    Nat.cast_le.mpr (graphH_lower hl B R Q n)
  change 252*(affineHilbertPolynomial P).coeff 1*n+(affineHilbertPolynomial P).coeff 0 ≤ _
  linarith only [ht,hu]

end Aster71.Pole
end


/-!
The graph of the fourth derivative gives a second chart on each regular
surface. This file works in the original chart. A graph cut that exceeds
its budget supplies a curve with half the graph threshold in this chart
and a string of vanishing derivatives of the shifted determinant. These are
the only two inputs needed from the graph in the curve argument.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P I : Ideal (MvPolynomial Coord E)}
  {R H : MvPolynomial Coord E} {s v l r : ℕ}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

theorem graph_window {a b : ℚ} {m : ℕ}
    (ha : 0 < a) (ha' : a ≤ 1891000) (hm : a ≤ 247*m)
    (hb : 40000 ≤ b) (hb' : b ≤ 5000*a) :
    ∃ n c k j : ℕ, 2*n ≤ k*161 ∧ k+j ≤ 39000 ∧ j ≤ 33500 ∧ c ≤ m ∧ c ≤ n/4 ∧
      (n:ℚ)*a < j*b ∧ ((n:ℚ)*b+1 < c*(n:ℚ)^2/3 ∨
        c ≤ n/20 ∧ (n:ℚ)*b+1 < 19*c*(n:ℚ)^2/40) := by
  by_cases hhi : 1200*a ≤ b
  · refine ⟨2935000,min m 146750,36500,2450,by decide,by decide,by decide,
      min_le_left _ _,by omega,?_,?_⟩
    · push_cast;linarith
    right
    refine ⟨by omega,?_⟩
    rcases le_total m 146750 with h|h
    · rw [min_eq_left h];push_cast;linarith
    rw [min_eq_right h];push_cast;linarith
  by_cases hmid : 550*a ≤ b
  · refine ⟨640000,min m 32000,14000,1200,by decide,by decide,by decide,
      min_le_left _ _,by omega,?_,?_⟩
    · push_cast;linarith
    right
    refine ⟨by omega,?_⟩
    rcases le_total m 32000 with h|h
    · rw [min_eq_left h];push_cast;linarith
    rw [min_eq_right h];push_cast;linarith
  let t := min 108000 ⌊8350*b/a⌋₊
  have ht : t ≤ 108000 := min_le_left _ _
  have hta : (t:ℚ)*a ≤ 8350*b :=
    (le_div_iff₀ ha).mp ((Nat.cast_le.mpr (min_le_right _ _)).trans
      (Nat.floor_le (by have : 0 < b := (by linarith); positivity)))
  have hlo : 176 ≤ (t:ℚ) := by
    have hh : (176:ℚ) ≤ 8350*b/a := (le_div_iff₀ ha).mpr (by linarith)
    exact_mod_cast (le_min (by decide : 176 ≤ 108000) (Nat.le_floor hh))
  have hm' : 3*b+3 < 4*(t:ℚ)*m ∧ 3*b+3 < 4*(t:ℚ)*t := by
    have hx := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℚ) t)
    rcases le_total 108000 ⌊8350*b/a⌋₊ with hh|hh
    · have he : (t:ℚ) = 108000 := by rw [show t = 108000 from min_eq_left hh];norm_num
      rw [he] at hx ⊢
      constructor <;> linarith
    have hh' := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (8350*b/a))
    rw [show ⌊8350*b/a⌋₊ = t from (min_eq_right hh).symm] at hh'
    have hta' := mul_le_mul_of_nonneg_left ha' (Nat.cast_nonneg (α:=ℚ) t)
    have ht' := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α:=ℚ) t)
    constructor <;> linarith
  refine ⟨4*t,min m t,5500,33500,by omega,by decide,by decide,min_le_left _ _,by omega,?_,?_⟩
  · push_cast; linarith
  left
  have hc : 3*b+3 < 4*(t:ℚ)*(min m t:ℕ) := by
    rcases le_total m t with h|h
    · rw [min_eq_left h];exact hm'.1
    rw [min_eq_right h];exact hm'.2
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hlo,mul_lt_mul_of_pos_left hc (show (0:ℚ)<t by linarith)]

theorem graph_tangent_mid [CharP E 2130706433] [Infinite E] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hi : I.IsPrime) (hd : dim I = 2)
    (hip : I ≤ P) (ht : Tangent D I) (hr : Prime R) (hm : R ∈ I)
    (hr' : pderiv 3 R ≠ 0) (h₀ : R.totalDegree ≤ 247)
    (hh : H ∈ I) (hh' : pderiv 3 H ∉ I)
    (ha : affineDegree I ≤ 1891000)
    (hz : 40000 ≤ affineDegree P) (hx : affineDegree P ≤ 5000*affineDegree I)
    (hs : 161 ≤ s) (hv : 161 ≤ v) (hf : 39000 ≤ r) : Tangent D P := by
  have he := Projection.base_dim hi hd hh hh'
  have hb : (Projection.base I).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨p,hp,hp'⟩ := Projection.prime_surface hb he
  have hp₀ : Projection.lower E p ∈ I := by
    change p ∈ Projection.base I
    rw [hp'];exact Ideal.mem_span_singleton_self _
  have hp₁ : Projection.lower E p ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr hp.ne_zero
  have hbound : affineDegree I ≤ 247*p.totalDegree := by
    apply (joint_degree hd hr hm (Projection.independent hp₁ (Projection.lower_degree3 _) hr') hp₀).trans
    exact mul_le_mul (by exact_mod_cast h₀) (Nat.cast_le.mpr (totalDegree_rename_le _ _))
      (by positivity) (by norm_num)
  obtain ⟨n,c,k,j₁,hn,hkj,hj,hm',hn',ht',hspace⟩ :=
    graph_window (affineDegree_pos hi.ne_top) ha hbound hz hx
  have hne : T.Nonempty := by
    by_contra hh
    rw [not_nonempty_iff_eq_empty] at hh
    apply h.excess
    exact load_unit h.dim_eq (by rw [hh,card_empty,Nat.cast_zero]; positivity)
  obtain ⟨z,hz⟩ := hne
  have hsmall := curve_section_bound h.prime h.dim_eq (h.sites z hz) n
  have hlarge : (n:ℚ)*affineDegree P+1 <
      (affineHilbertFunction (Ideal.span {p}) n:ℚ) := by
    rcases hspace with h₀|⟨hd₀,h₀⟩
    · exact h₀.trans_le (section_min hp.ne_zero (Nat.cast_le.mpr hm') hn')
    exact h₀.trans_le (section_deep hp.ne_zero (Nat.cast_le.mpr hm') hd₀)
  rw [affineDegree,show (affineHilbertPolynomial P).natDegree = 1 from h.dim_eq] at hlarge
  norm_num [Nat.factorial] at hlarge
  rw [←hp'] at hlarge
  have hrank := ((Nat.cast_le.mpr (Projection.base_bound P n) :
      (affineHilbertFunction (Projection.base P) n:ℚ) ≤ affineHilbertFunction P n).trans
      hsmall).trans_lt hlarge
  have hsub : Projection.base I ≤ Projection.base P := fun _ hg => hip hg
  obtain ⟨g,hg,hg',hdg⟩ := shrink_section hsub (Nat.cast_lt.mp hrank)
  let L := Projection.lower E g
  have hdg' : L.totalDegree ≤ n := (totalDegree_rename_le _ _).trans hdg
  have hcost : Tariff B s v L k := by
    have hk : 2*n ≤ k*s := hn.trans (Nat.mul_le_mul_left k hs)
    have hk' : 2*n ≤ k*v := hn.trans (Nat.mul_le_mul_left k hv)
    constructor
    · rw [h.speeds.first]
      exact WeightCap.of_total (by omega)
    rw [h.speeds.second]
    have hcap : WeightCap (fun i : Fin 3 => i.val) (g.totalDegree*2) g :=
      weight_ordinary (k:=2) (fun i : Fin 3 => show i.val ≤ 2 by omega) g
    apply (hcap.mono (show g.totalDegree*2 ≤ k*v by omega)).substitute (Projection.lower E).toRingHom
    · intro x
      change WeightCap Fin.val 0 (rename Fin.castSucc (C (σ:=Fin 3) x))
      rw [rename_C];exact WeightCap.const _
    intro i
    change WeightCap Fin.val i.val (rename Fin.castSucc (MvPolynomial.X (R:=E) i))
    rw [rename_X];exact WeightCap.var _
  have hc' : Still D P j₁ L := h.still hcost (t:=1) (by decide) (by omega)
    (fun z hz => thick_one.mpr (h.sites z hz L hg)) hc.samples hc.deriv
  apply trace_tangent hi hd hip h.prime h.dim_eq ht (show L ∉ I from hg') hc' (by omega)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdg')
    (affineDegree_pos hi.ne_top).le) ht'

end Aster71.Trace
end
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Trace
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P : Ideal (MvPolynomial Coord E)}
  {F G : MvPolynomial Coord E} {s v l r : ℕ} {i : Coord} {w : Set Coord}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}
  {B : Box Coord} {j : K → Coord → E} {T : Finset K}

theorem graph_tangent_small [CharP E 2130706433] (h : Trace B P T j l s v r)
    (hc : Controlled B D T j s v) (hz : affineDegree P ≤ 40000)
    (hs : 161 ≤ s) (hv : 161 ≤ v) (hf : 39000 ≤ r) (hl : l ≤ r)
    (hj : Set.InjOn (fun z => j z 0) (T : Set K)) : Tangent D P := by
  have hmany : 1 < T.card := by
    by_contra! h'
    apply h.excess
    have he : 1 ≤ (r:ℚ)/l := by
      rw [le_div_iff₀ (by exact_mod_cast h.speeds.pos),one_mul]
      exact_mod_cast hl
    exact load_unit h.dim_eq ((show (T.card:ℚ) ≤ 1 by exact_mod_cast h').trans he)
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hmany
  have hm : j x 0 ≠ j y 0 := fun he => hne (hj hx hy he)
  have hu : ∀ w : Finset Coord, ∀ g ∈ supported E (insert 0 (w:Set Coord)), g ∈ P → D g ∈ P := by
    intro w
    induction w using Finset.induction_on with
    | empty =>
      intro g hg hgp
      rw [Finset.coe_empty,show insert (0:Coord) (∅ : Set Coord) = {0} by ext; simp] at hg
      rw [base_vanish h.prime (h.sites _ hx) (h.sites _ hy) hm hg hgp,map_zero]
      exact Ideal.zero_mem _
    | @insert i w hi ih =>
      rw [coe_insert,Set.insert_comm]
      by_cases hed : i = 0
      · subst i
        simpa using ih
      let u := insert (0:Coord) (w:Set Coord)
      have hw₀ : (0:Coord) ∈ u := Set.mem_insert _ _
      have hi' : i ∉ u := by simp [u,hi,hed]
      obtain ⟨g,hg,hwg,hg₀,hdg⟩ := on_pair h.prime h.dim_eq (h.sites _ hx) hz hed
      obtain ⟨f,hf',hfw,hfd,hfp⟩ :=
        pair_rel h.prime (h.sites _ hx) (h.sites _ hy) hm hwg hg hg₀ hdg
      have hd := h.impose hc hf' (k:=2640) (n:=2) (by omega) (by omega) (by omega)
      have hh : f ∈ supported E (insert i u) :=
        supported_mono (Set.insert_subset_insert (Set.singleton_subset_iff.mpr hw₀)) hfw
      exact insert_variable h.prime ih hi' hh hf' hfp (hd 1 (by decide))
  intro g hg
  exact hu univ g (mem_supported.mpr (by simp)) hg

end Aster71.Trace
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}

theorem Trace.graph_long [CharP E 2130706433] (h : Trace B₀ D T j₀ l s v₀ 39000)
    {i : Coord} (hjet : JetData f ι u d j₀ T i n) (h₀ : M.value = 0)
    (hreg : ∀ z ∈ T, M.Regular d (j₀ z))
    (h₁ : M.Small B₀.S s) (h₂ : M.Small B₀.T v₀)
    (hr : r.Valid b.d) (hn : 2*r.x ≤ n) (hmax : r.surface ≤ 75084)
    (hs : 161 ≤ s) (hv : 161 ≤ v₀) (hs' : s ≤ 395) (hl : l ≤ 34000)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 1891000) (hle : G ≤ D)
    (ht : Tangent (M.differential d) G)
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 247)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hcheck : M.check d b ι u n r.x ∉ G)
    (hstill : Still (M.differential d) D (5980*(r.x-18768)) (M.check d b ι u n r.x)) :
    M.check d b ι u n r.x ∈ D ∧
      Tangent (M.differential d) D := by
  let H := M.check d b ι u n r.x
  obtain ⟨hb,hx,hx',_⟩ := hr.bounds
  change b.d ≤ 18768 at hb
  have h' : b.d ≤ r.x := by omega
  have hfee : Tariff B₀ s v₀ H (r.wt b.d) :=
    ⟨h₁.check _ _ _ _ h' hn,h₂.check _ _ _ _ h' hn⟩
  have hc := Motion.controlled h₁ h₂ hreg
  have hc' := hr.charges.1
  change r.wt b.d < r.surface * (r.x - 18768) at hc'
  generalize hδ : (18768:ℕ) = δ at hc' hb hstill
  let t := r.x-δ
  have ht' : 0 < t := by unfold t;omega
  have hlen : 5980*t < 2130706433 := by unfold t;omega
  have hw : r.wt b.d ≤ 75084*t :=
    hc'.le.trans (Nat.mul_le_mul_right t hmax)
  refine ⟨by simpa using hstill 0 (by omega),?_⟩
  by_cases hz : affineDegree D ≤ 40000
  · exact h.graph_tangent_small hc hz hs hv (by decide) (by omega) hjet.values
  by_cases hmid : affineDegree D ≤ 5000*affineDegree G
  · exact h.graph_tangent_mid hc hp hd hle ht hU hU' hU'' hdeg hR hR' hgd
      (le_of_not_ge hz) hmid hs hv (by decide)
  refine trace_tangent hp hd hle h.prime h.dim_eq ht hcheck hstill hlen ?_
  have hcost : H.totalDegree ≤ 5980*t*5000 := by
    have hh := hfee.first
    rw [h.speeds.first] at hh
    exact (total_of_cap hh).trans ((Nat.mul_le_mul hw hs').trans (by omega))
  calc
    _ ≤ ((5980*t*5000:ℕ):ℚ)*affineDegree G :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcost) (affineDegree_nonneg _)
    _ = ((5980*t:ℕ):ℚ)*(5000*affineDegree G) := by push_cast;ring
    _ < _ := mul_lt_mul_of_pos_left (lt_of_not_ge hmid) (by positivity)

end Aster71
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

theorem Trace.graph_closed (h : Trace B₀ D T j₀ l s v₀ 39000)
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (hlaw : R ∈ D) (hsep : pderiv 3 R ∉ D)
    (hreg : ∀ z ∈ T, (scalarMotion d R).Regular d (j₀ z))
    (hsp : (scalarMotion d R).Small B₀.T 207)
    (htan : Tangent ((scalarMotion d R).differential d) D)
    (hsing : (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∈ D)
    (haux : ∃ S ∈ D, active S 2 ∧ ∀ z ∈ T, eval (j₀ z) (pderiv 2 S) ≠ 0)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 0 < v₀) (hl : l ≤ 34000) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : Trace.Cut k D ((scalarMotion d R).differential d) ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 0) :
    False := by
  have hl' := h.speeds.pos
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point D h.prime
  have hD : φ (scalarMotion d R).D ≠ 0 := by
    have h₀ : φ (pderiv 3 R) ≠ 0 := hsep
    simpa only [scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh htan hD (by rw [_root_.Aster71.scalar_rate,map_mul])
  have hm : ∀ a, φ (MvPolynomial.X 0) ≠ baseMap φ a := by
    intro a ha'
    have hx : MvPolynomial.X 0 - C a ∈ RingHom.ker φ := by
      rw [RingHom.mem_ker,map_sub]
      exact sub_eq_zero.mpr ha'
    have he (z : K) (hz : z ∈ T) : j₀ z 0 = a := by
      have h' := h.sites z hz _ hx
      rwa [aeval_eq_eval,eval_sub,eval_X,eval_C,sub_eq_zero] at h'
    have ht : T.card ≤ 1 := card_le_one.mpr fun z hz y hy => hjet.values hz hy
      ((he z hz).trans (he y hy).symm)
    refine h.excess (load_unit h.dim_eq ?_)
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (show T.card*l ≤ 39000 from
      (Nat.mul_le_mul_right l ht).trans (by omega))
  obtain ⟨hd',hx,_⟩ := hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=b) hjet.constant hjet.unit
    hjet.char hjet.fresh hm (by omega : b.d < r.x) (by omega : 2*r.x ≤ n)
    (RingHom.mem_ker.mp hsing)
  let g : Reconstruction φ b ι (ν Polynomial.X) (scalarMotion d R) d n r.x :=
    ⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase hjet rfl hreg hs h.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 1 (4*L) := by
    refine g.orbit_rank hbase hι hd hjet.fresh hchar hr hn hn' hsp
      (fun i hi' => by rw [hi];omega) (by decide : 0 < 207) hlaw hR hcut h.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 1 t := by
    obtain ⟨S,hS,hA,hV⟩ := haux
    refine Trace.regular_curve h.prime h.dim_eq (h.sites z hz) hlaw ?_ hS hA (hV z hz)
    have hi' := (hreg z hz).unit
    change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  have hm' := hg.mass h.prime h.dim_eq (by decide) he hu
    (b:=45*L) (by
      norm_num [Nat.factorial]
      linarith only [hp])
  apply h.excess
  refine cap_mono hm' (fun _ => le_rfl) ?_
  obtain ⟨w,hw⟩ := h3
  have hw' : 0 < w := by omega
  have hbase' : L * (w:ℚ)^1 ≤ coeff (B₀.chart E) (RingHom.ker φ) 1 := by
    apply Box.grow_coeff hw' _ _ h.dim_eq
    · exact fun i => (Nat.mul_le_mul_right _ (show w ≤ l*v₀ from
        (show w ≤ l by omega).trans (Nat.le_mul_of_pos_right l hv))).trans (ha i)
    intro i
    rw [hi,mul_comm]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rw [←hw]
    exact (Nat.le_mul_of_pos_right l hv).trans hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hbase' (by positivity))
  rw [pow_one,div_mul_eq_mul_div,le_div_iff₀ (by positivity),hw]
  push_cast
  linarith only [show 0 < L*(w:ℚ) by positivity]

end Aster71
end
set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

theorem Trace.graph_absurd [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75084) (hl : l ≤ 34000) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 161 ≤ s) (hv : 161 ≤ v₀) (hs' : s ≤ 395)
    (hp : G.IsPrime) (hd : dim G = 2) (hgd : affineDegree G ≤ 1891000)
    {M : Motion E Coord} (h₀ : M.value = 0)
    (ht : Tangent (M.differential d) G)
    (h₁ : M.Small B₀.S s) (h₂ : M.Small B₀.T v₀)
    (hm : ∀ z ∈ T, M.Regular d (j₀ z))
    (hM : Normal d M) (hcros : Parallel d G M (scalarMotion d R))
    (hsp : (scalarMotion d R).Small B₀.T 207)
    (hreg : ∀ z ∈ T, (scalarMotion d R).Regular d (j₀ z))
    (hU : Prime U) (hU' : U ∈ G) (hU'' : pderiv 3 U ≠ 0) (hdeg : U.totalDegree ≤ 247)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G)
    (hV : V ∉ Ideal.span {U}) (hV' : V ∈ G)
    (hRk : ShortEq k R) (hUk : ShortEq k U) (hVk : ShortEq k V)
    (hL : ∀ z ∈ T, eval (j₀ z) L ≠ 0)
    (haux : ∃ S ∈ G, active S 2 ∧ ∀ x, eval x L ≠ 0 → eval x (pderiv 2 S) ≠ 0)
    (hsep : ∀ J : Ideal (MvPolynomial Coord E), J.IsPrime → dim J = 2 → R ∈ J →
      pderiv 3 R ∉ J → Tangent ((scalarMotion d R).differential d) J →
      U ∈ J → V ∈ J → L ∉ J → J ≤ G)
    (hcheck : (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ G)
    (hle : G ≤ D) (h : Trace B₀ D (incident D T j₀) j₀ l s v₀ 39000)
    (hnc : M.check d b ι (ν Polynomial.X) n r.x ∉ G)
    (hstill : Still (M.differential d) D (5980*(r.x-18768))
      (M.check d b ι (ν Polynomial.X) n r.x)) :
    False := by
  let U₁ := incident D T j₀
  have hY : U₁ ⊆ T := incident_sub
  have hj := hjet.sub hY (le_refl 3)
  have hex := h.excess
  have hdim := h.dim_eq
  have hy : U₁.Nonempty := by
    by_contra! hh
    exact hex (load_unit hdim (by change (U₁.card:ℚ) ≤ _;rw [hh,card_empty,Nat.cast_zero];positivity))
  obtain ⟨y,hy⟩ := hy
  have hz := h.sites y hy
  have hrd : pderiv 3 R ∉ D := by
    intro h'
    have hu : eval (j₀ y) (pderiv 3 R * pderiv 3 R) ≠ 0 := (hreg y (hY hy)).unit
    rw [map_mul,←aeval_eq_eval,hz _ h',zero_mul] at hu
    exact hu rfl
  have hld : L ∉ D := fun h' => hL _ (hY hy) (by rw [←aeval_eq_eval];exact hz _ h')
  have hreg' := fun z hz => hreg z (hY hz)
  have hmD : M.D ∉ D := fun h' => (hm y (hY hy)).unit (by rw [←aeval_eq_eval];exact hz _ h')
  have hsD : (scalarMotion d R).D ∉ D := fun h' => (hreg' y hy).unit (by rw [←aeval_eq_eval];exact hz _ h')
  obtain ⟨hc,hc'⟩ := h.graph_long hj h₀ (fun z hz => hm z (hY hz)) h₁ h₂ hr (by omega) hmax hs hv hs' hl hp hd hgd hle
    ht hU hU' hU'' hdeg hR hR' hnc hstill
  obtain ⟨Z₀,hZ,hZ',hZ''⟩ := haux
  have htD := hcros.tangent h.prime hle hmD hc'
  obtain ⟨hb₀,hx,_⟩ := hr.bounds
  have hcD := (hcros.check h.prime hle hmD hsD hc' hM (Aster71.scalar_rate d R)
    (show M.value = (scalarMotion d R).value from h₀)
    hj.char b ι (ν Polynomial.X) (y:=r.x) (by omega) (by omega)).mp hc
  refine h.graph_closed hj (hle hR) hrd hreg' hsp htD hcD
    ⟨Z₀,hle hZ,hZ',fun z hz => hZ'' _ (hL z (hY hz))⟩ hι hd' hchar hr hn hn'
    he.index hl h3 he.second (by intro i;rwa [he.first,mul_one]) he.vertical hRk ?_
  intro J hjp hjd hgen hcheck' hjt
  have hju := hgen _ (hle hU') hUk
  have hjv := hgen _ (hle hV') hVk
  have hjdim := prime_second hU hju hV hjv
  by_contra! hdim'
  have hjg := hsep J hjp (by omega) (hgen _ (hle hR) hRk) (fun h' => hrd (hjd h'))
    hjt hju hjv (fun h' => hld (hjd h'))
  exact hcheck (hjg hcheck')

end Aster71
end


/- Tangency at the lower surface threshold for the derivative graph. A
   degree-200 split lets us use 10000 derivative steps on both branches. -/
section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {R : MvPolynomial Coord E} {c : ℚ} {m : ℕ}


variable {H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

theorem Heavy.graph_scalar_tangent [CharP E p] [Infinite E]
    (h : Heavy B P T j s v l c m) (hs : Speeds B l s v) (hc : Controlled B D T j s v)
    (hp : 10000 < p) (hr : 34000 ≤ m)
    (hH : H ∈ P) (hH' : pderiv 3 H ∉ P) (hb : H.totalDegree ≤ 247)
    (haux : ∀ Q ∈ P, Prime Q → Q ∣ H → pderiv 3 Q ∉ P →
      ∃ F, F ∉ Ideal.span {Q} ∧ F.totalDegree ≤ 7652 ∧ ∀ z ∈ T, eval (j z) F = 0) :
    Tangent D P := by
  have ht := h.impose hs hc (F:=H) (n:=10000)
    (fun z hz => by rw [←aeval_eq_eval]; exact h.sites z hz H hH) (by omega)
  obtain ⟨Q,hq,hq',hd,hq₁,hq₂⟩ := regular_factor h.prime hH hH' ht
  have h₀ : H ≠ 0 := by rintro rfl; exact hH' (by simp)
  have hb' := (totalDegree_le_of_dvd_of_isDomain hd h₀).trans hb
  by_cases he : affineDegree P ≤ 200
  · apply Tangent.low h.prime h.dim_eq hq' hq hq₁ hq₂ hp (by omega)
    intro F hf hf'
    have hl : F.totalDegree ≤ 200 := by exact_mod_cast hf'.trans he
    exact h.impose hs hc (fun z hz => by rw [←aeval_eq_eval]; exact h.sites z hz F hf) (by omega)
  obtain ⟨F,hf,hf',hfv⟩ := haux Q hq hq' hd hq₁
  have t := h.impose hs hc hfv (n:=10000) (by omega)
  apply Tangent.test h.prime h.dim_eq hq' hf hq₂ t hp
  have h₁ : (Q.totalDegree:ℚ) ≤ 247 := by exact_mod_cast hb'
  have h₂ : (F.totalDegree:ℚ) ≤ 7652 := by exact_mod_cast hf'
  have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  norm_num
  linarith only [h₃,he]


theorem Heavy.graph_implies_tangent [CharP E p] [Infinite E]
    (h : Heavy B P T j s v l c m) (hs : Speeds B l s v) (hp : 10000 < p)
    (hr : 34000 ≤ m)
    {M : Motion E Coord} (hQ : Law Q 3 b w)
    (h₁ : M.Small B.S s) (h₂ : M.Small B.T v) (hx : ∀ z ∈ T, M.Regular d (j z))
    (hH : Q ∈ P) (hH' : pderiv 3 Q ∉ P) (bmax : b ≤ 247)
    (hR : R ∈ P) (hR' : Prime R) (hR'' : R.totalDegree ≤ 247)
    (haux : ∃ F, F ∉ Ideal.span {R} ∧ F.totalDegree ≤ 7652 ∧
      ∀ z ∈ T, eval (j z) F = 0) :
    Tangent (M.differential d) P := by
  refine h.graph_scalar_tangent hs (Motion.controlled h₁ h₂ hx) hp hr hH hH'
    (hQ.ordinary.trans bmax) ?_
  intro F _ hF _ _
  by_cases hd : F ∣ R
  · obtain ⟨L,hL,hL',hs⟩ := haux
    have hd' : R ∣ F := (hF.irreducible.associated_of_dvd hR'.irreducible hd).symm.dvd
    exact ⟨L,fun he => hL (Ideal.mem_span_singleton.mpr (hd'.trans
      (Ideal.mem_span_singleton.mp he))),hL',hs⟩
  exact ⟨R,fun he => hd (Ideal.mem_span_singleton.mp he),hR''.trans (by decide),
    fun z hz => by rw [←aeval_eq_eval];exact h.sites z hz R hR⟩

end Aster71
end
end


/-!
Apply the graph cut on the regular component. The two exceptional loci use
the old curve estimate. The preliminary tangency test costs 34000 on this
chart. All the geometric work specific to the new chart is isolated in the
hypothesis GraphCut of JetData.graph_reduced.
-/
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {Z₀ : MvPolynomial Coord (Polynomial k)} {w₀ h₀ : ℕ}

theorem PolyBox.graph_short (h : PolyBox k w₀ R)
    (hw : w₀ ≤ 1100000000) (ht : R.totalDegree ≤ 247) : ShortEq k R := by
  obtain ⟨F,rfl,hF⟩ := h.descent
  have hf : F.support = (MvPolynomial.map ν F).support :=
    (support_map_of_injective _ (IsFractionRing.injective ..)).symm
  have hm (i) (hi : i ∈ F.support) : Finsupp.degree i ≤ 247 :=
    (le_totalDegree (hf ▸ hi)).trans ht
  refine ⟨F,988,1150000000,⟨?_,?_⟩,by decide,rfl⟩
  · intro i hi
    have he := hm i hi
    have hw' := hF i
    omega
  · intro i hi
    have ht' : WeightCap Fin.val (247*3) (MvPolynomial.map ν F) :=
      (weight_ordinary (k:=3) (fun j : Coord => by omega) _).mono
        (Nat.mul_le_mul_right _ ht)
    have hx := ht' i (hf ▸ hi)
    have hdeg := hm i hi
    omega

theorem Derived.graph_short (h : Derived d R S) (hd : NaturalDeriv k d)
    (hR : PolyBox k w₀ R) (hw : w₀ ≤ 1100000000) (ht : R.totalDegree ≤ 247) :
    ShortEq k S := (h.polyBox hd hR).graph_short hw (h.total ht)

end Aster71
end

section GraphGuardProof
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical

local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {n b s v l w p : ℕ} {Q : MvPolynomial Coord E} {x : Coord → E} {i : Coord}
  {f : Family} {ι : K →+* E} {u : E} {j : K → Coord → E}
  {T S : Finset K} {B : Box Coord} {r : Rate} {basis : f.Basis}
  {P : Ideal (MvPolynomial Coord E)}

variable {F : Type} [Field F] {φ : MvPolynomial Coord E →+* F} {c : ℚ} {m : ℕ}

structure GraphStable (P : Ideal (MvPolynomial Coord E)) (S : Finset K)
    (basis : f.Basis) (ι : K →+* E) (u : E) (d : Derivation ℤ E E)
    (j : K → Coord → E) (n : ℕ) (r : Rate) (B : Box Coord) (l s v : ℕ)
    (Q : MvPolynomial Coord E) : Prop where
  heavy : Heavy B P S j s v l ((r.c+1:ℚ)/l) 34000
  jets : JetData f ι u d j S 3 n
  law : Q ∈ P
  sep : pderiv 3 Q ∉ P
  regular : ∀ z ∈ S, (scalarMotion d Q).Regular d (j z)
  speed₂ : (scalarMotion d Q).Small B.T 207
  tangent : Tangent ((scalarMotion d Q).differential d) P
  singular : (scalarMotion d Q).check d basis ι u n r.x ∈ P

theorem GraphStable.reconstruct (h : GraphStable P T basis ι u d j n r B l s v Q)
    (hr : r.Valid basis.d) (hn : 2*r.x ≤ n) (hl : l ≤ r.c) (ht : l ≤ 34000) :
    ∃ (F : Type) (_ : Field F) (φ : MvPolynomial Coord E →+* F), P = RingHom.ker φ ∧
      Nonempty (Reconstruction φ basis ι u (scalarMotion d Q) d n r.x) := by
  obtain ⟨F,inst,φ,rfl,hh⟩ := fraction_point P h.heavy.prime
  have hD : φ (scalarMotion d Q).D ≠ 0 := by
    have h₀ : φ (pderiv 3 Q) ≠ 0 := h.sep
    simpa only [scalarMotion,Implicit.motion,map_mul,mul_ne_zero_iff,and_self] using h₀
  obtain ⟨δ,hδ⟩ := Orbit.exists_orbit hh h.tangent hD (by rw [_root_.Aster71.scalar_rate,map_mul])
  have hl' := h.heavy.scale
  have h₁ : 1 ≤ (r.c+1:ℚ)/l := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast (show l ≤ r.c+1 by omega)
  have h₂ : 1 ≤ (34000:ℚ)/l := by rw [le_div_iff₀ (by positivity),one_mul];exact_mod_cast ht
  have hm := h.heavy.moving (one_le_mul_of_one_le_of_one_le h₁ h₂) h.jets.values
  obtain ⟨hd,hx,_⟩ := hr.bounds
  obtain ⟨y,hy,hy',q,hq,hq'⟩ := hδ.pair (b:=basis) h.jets.constant h.jets.unit
    h.jets.char h.jets.fresh hm (by omega : basis.d < r.x) hn (RingHom.mem_ker.mp h.singular)
  exact ⟨F,inst,φ,rfl,⟨⟨δ,hδ,hm,hh,y,hy,hy',q,hq,hq'⟩⟩⟩

end Aster71
end
end GraphGuardProof

section
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open Polynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

theorem graph_scale_price (c r l q v : ℕ) (L C₀ : ℚ)
    (hc : 95000 ≤ c) (hr : 34000 ≤ r) (hl : 0 < l)
    (hs : l = 3*q) (hv : 0 < v) (hp : 0 < L) (he : L*((q*v:ℕ):ℚ)^2 ≤ C₀) :
    60000000*v*L ≤ ((c+1:ℚ)/l)*(r/l)*C₀ := by
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity :
      0 ≤ ((c+1:ℚ)/l)*(r/l)))
  rw [div_mul_div_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [hs]
  push_cast
  have hc' : (95000:ℚ) ≤ c := by exact_mod_cast hc
  have hr' : (34000:ℚ) ≤ r := by exact_mod_cast hr
  have hv' : (1:ℚ) ≤ v := by exact_mod_cast (show 1 ≤ v from hv)
  have hh : (540000000 : ℚ) ≤ (c+1:ℚ)*r*v :=
    calc
      _ ≤ (95000:ℚ)*34000*1 := by norm_num
      _ ≤ _ := mul_le_mul (mul_le_mul (by linarith only [hc']) hr'
          (by norm_num) (by positivity)) hv' (by norm_num) (by positivity)
  calc
    _ = 540000000*(L*q^2*v) := by ring
    _ ≤ ((c+1:ℚ)*r*v)*(L*q^2*v) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = _ := by ring

theorem GraphStable.closed (h : GraphStable D T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R)
    (hι : ι = (lifted E).comp κ₀) (hd : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hv : 161 ≤ v₀) (hl : l ≤ 34000) (h3 : 3 ∣ l) (hi : B₀.T = Fin.val)
    (ha : ∀ i,l*v₀*B₀.S i ≤ B₀.a) (hb : l*v₀ ≤ B₀.b)
    (hR : ShortEq k R)
    (hcut : ChartBound k D ((scalarMotion d R).check d b ι (ν Polynomial.X) n r.x) 1) :
    False := by
  have hc := hr.bounds.2.2.2.1
  have ht : 34000 ≤ 34000 := by decide
  obtain ⟨F,inst,φ,rfl,⟨g⟩⟩ := h.reconstruct hr (by omega) (by omega) (by omega)
  letI := ((baseMap φ).comp (lifted E : k →+* E)).toAlgebra
  have hbase : ∀ c : k,baseMap φ (lifted E c) = algebraMap k F c := fun _ => rfl
  have hs : ∀ z ∈ T,Sees φ (scalarMotion d R) g.deriv (j₀ z) := by
    intro z _ A _ _ he
    exact point_le fun i => he i (g.orbit.lower i)
  have hg := g.covered (lifted E) hbase h.jets rfl h.regular hs h.heavy.sites
    hr.bounds.2.2.1 (by omega)
  let L := (MvPolynomial.affineHilbertPolynomial (RingHom.ker φ)).leadingCoeff
  have hp : 0 < L := MvPolynomial.leadingCoeff_affineHilbertPolynomial_pos h.heavy.prime.ne_top
  have hu : Cap (coeffRank k g.A g.B) 2 (204000*(207:ℚ)*L) := by
    refine g.scalar_rank hbase hι hd h.jets.fresh hchar hr hn hn' h.speed₂
      (fun i hi' => by rw [hi];omega) (by decide : 0 < 207) h.law hR hcut h.heavy.dim_eq
      (e:=2*L) (by change L<2*L;linarith) ?_
    push_cast
    apply le_of_eq
    ring
  have he (z : K) (hz : z ∈ T) : ∃ t,ReducedBy (RingHom.ker φ) (j₀ z) 2 t := by
    apply regular_two h.heavy.prime h.heavy.dim_eq (h.heavy.sites z hz) h.law
    have hi' := (h.regular z hz).unit
    change MvPolynomial.eval (j₀ z) (MvPolynomial.pderiv 3 R * MvPolynomial.pderiv 3 R) ≠ 0 at hi'
    rw [map_mul] at hi'
    exact left_ne_zero_of_mul hi'
  have hm := hg.mass h.heavy.prime h.heavy.dim_eq (by decide) he hu
    (b:=60000000*v₀*L) (by
      norm_num [Nat.factorial]
      have hv' : (161:ℚ)*L ≤ v₀*L := mul_le_mul_of_nonneg_right (by exact_mod_cast hv) hp.le
      linarith only [hp,hv'])
  apply h.heavy.excess
  refine cap_mono hm (fun _ => le_rfl) ?_
  have hl' := h.heavy.scale
  obtain ⟨q,hq⟩ := h3
  have hq' : 0 < q := by omega
  apply graph_scale_price _ _ _ q _ _ _ hc ht hl' hq (by omega) hp
  apply Box.grow_coeff (by positivity) _ _ h.heavy.dim_eq
  · exact fun i => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : q ≤ l))).trans (ha i)
  · intro i
    rw [hi,mul_comm (q*v₀)]
    refine (Nat.mul_le_mul_right _ (show i.val ≤ 3 by omega)).trans ?_
    rwa [←mul_assoc,←hq]

end Aster71
end

end
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Shadow
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {P J : Ideal (MvPolynomial Coord E)}
  {R F G Q : MvPolynomial Coord E} {B : Box Coord}
  {d : Derivation ℤ E E} {s v b w l : ℕ}

theorem graph_separate [Infinite E] [CharP E 2130706433]
    (hp : P.IsPrime) (hd : dim P = 2) (hm : R ∈ P) (hr : pderiv 3 R ∉ P)
    (ht : Tangent ((scalarMotion d R).differential d) P)
    (he : Speeds B l s v) (hs : 161 ≤ s) (hmax : s ≤ 395) (hv : 161 ≤ v)
    (hq : Prime Q) (ha : 3 ∈ Q.vars) (hl : Law Q 3 b w)
    (hb : 388 ≤ s) (hb' : b ≤ 247) (hw : w ≤ 106) (hwv : 165 ≤ v)
    (hF : F ∉ Ideal.span {Q}) (hF' : F.totalDegree ≤ 7652) (hfw : WeightCap Fin.val 3284 F)
    (hqp : Q ∈ P) (hfp : F ∈ P) :
    ∃ L ∉ P, Tariff B s v L 1400 ∧
      (∃ g ∈ P, active g 2 ∧ ∀ x, eval x L ≠ 0 → eval x (pderiv 2 g) ≠ 0) ∧
      ∀ J : Ideal (MvPolynomial Coord E),
      J.IsPrime → dim J = 2 → R ∈ J → pderiv 3 R ∉ J →
      Tangent ((scalarMotion d R).differential d) J →
      Q ∈ J → F ∈ J → L ∉ J → J ≤ P := by
  have hu : 0 < Q.degreeOf (Fin.last 3) := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp ha)
  have hn := exact_elim hq hu hF
  have pd := Projection.base_dim hp hd hm hr
  have pp : (Projection.base P).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨L,hL,hL',hsep⟩ := remove pp pd hn
  have hq' : WeightCap Fin.val w Q := hl.index
  have h₁ := order_cap hq'
  have h₂ := order_cap hfw
  change (roll E 3 Q).natDegree * 3 ≤ w at h₁
  change (roll E 3 F).natDegree * 3 ≤ 3284 at h₂
  have hfull : Tariff B s v (Projection.lower E ((roll E 3 Q).resultant (roll E 3 F))) 1400 := by
    refine ⟨?_,?_⟩
    · rw [he.first]
      apply charge (WeightCap.of_total hl.ordinary) (WeightCap.of_total hF') hn (dvd_refl _)
      have := Nat.mul_le_mul_right b (show (roll E 3 F).natDegree ≤ 1094 by omega)
      omega
    · rw [he.second]
      apply charge hq' hfw hn (dvd_refl _)
      have := Nat.mul_le_mul_right w (show (roll E 3 F).natDegree ≤ 1094 by omega)
      omega
  have hm' : (roll E 3 Q).resultant (roll E 3 F) ∈ Projection.base P := eliminate hqp hu hfp
  obtain ⟨a,heq⟩ := hL
  rw [heq] at hm' hn
  rw [heq,map_mul] at hfull
  have ha' : Projection.lower E a ∈ P := (pp.mem_or_mem hm').resolve_left hL'
  have hne : Projection.lower E a ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective Fin.castSucc (Fin.castSucc_injective 3))).mpr
      (right_ne_zero_of_mul hn)
  have hne' : Projection.lower E L ≠ 0 := fun h => hL' (show Projection.lower E L ∈ P by
    rw [h];exact Ideal.zero_mem _)
  have H := hfull.first
  have K := hfull.second
  rw [he.first] at H
  rw [he.second] at K
  have hd' := total_of_cap H
  have hw' : weightedTotalDegree Fin.val (Projection.lower E L*Projection.lower E a) ≤ 1400*v :=
    Finset.sup_le_iff.mpr K
  rw [totalDegree_mul_of_isDomain hne' hne] at hd'
  rw [weightedTotalDegree_mul _ _ _ hne' hne] at hw'
  obtain ⟨g,hg,hU,hV,hj,hk⟩ := Trace.parameter hp hr ht ha' hne (Projection.lower_degree3 _)
    (by omega)
  refine ⟨Projection.lower E L * pderiv 2 g,hp.mul_notMem hL' hV,⟨?_,?_⟩,⟨g,hg,hU,?_⟩,?_⟩
  · rw [he.first]
    exact WeightCap.of_total ((totalDegree_mul ..).trans (by omega))
  · rw [he.second]
    exact Finset.sup_le_iff.mp ((weightedTotalDegree_mul_le ..).trans (by omega))
  · intro x hx
    rw [map_mul] at hx
    exact right_ne_zero_of_mul hx
  intro J hj hjd hjr hjr' hjt hjq hjf hjl
  have pj : (Projection.base J).IsPrime := Ideal.comap_isPrime _ _
  have heq' := hsep _ pj (Projection.base_dim hj hjd hjr hjr') (eliminate hjq hu hjf)
    (fun h => hjl (Ideal.mul_mem_right _ _ h))
  exact Trace.transfer hp hj hr hjr' ht hjt heq' hg hU hV
end Aster71.Shadow
end

set_option maxHeartbeats 1250000
noncomputable section
namespace Aster71.Trace

theorem graph_costs {r : Rate} {l : ℕ} (hc : r.c+1 ≤ 117500) :
    ((r.c+1:ℚ)/l)*(34000/l) ≤ 4119000000/(l:ℚ)^2 ∧
    3949000000/(l:ℚ)^2 + ((r.c+1:ℚ)/l)*(1400/l) ≤ 4119000000/(l:ℚ)^2 ∧
    4119000000/(l:ℚ)^2 + ((r.c+1:ℚ)/l)*(2/l) ≤ 4120000000/(l:ℚ)^2 := by
  have hh : (r.c:ℚ)+1 ≤ 117500 := by exact_mod_cast hc
  rw [pow_two,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,←add_div,←add_div]
  refine ⟨div_le_div_of_nonneg_right ?_ (by positivity),
    div_le_div_of_nonneg_right ?_ (by positivity),div_le_div_of_nonneg_right ?_ (by positivity)⟩
  all_goals linarith only [hh]

end Aster71.Trace
end
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

variable {b₀ w₀ w₁ : ℕ}

/-- Persistence on a curve forced by a cut on the derivative graph. -/
def GraphCut (B₀ : Box Coord) (j₀ : K → Coord → E) (l s v₀ : ℕ)
    (d : Derivation ℤ E E) (b : f.Basis) (ι : K →+* E) (u : E) (n : ℕ) (r : Rate) : Prop :=
  ∀ (R : Pole.Driver E) (G : Ideal (MvPolynomial Coord E)) (T : Finset K),
    Pole.Data R (s/2) ((v₀+1)/2) →
    G.IsPrime → dim G = 2 → Pole.sep R ∉ G →
    (∀ z ∈ T, j₀ z ∈ zeroLocus E G) →
    (∀ z ∈ T, eval (j₀ z) (Pole.sep R) ≠ 0) →
    (∀ z ∈ T, (Pole.mover d R).Regular d (j₀ z)) →
    JetData f ι u d j₀ T 3 n →
    (Pole.mover d R).check d b ι u n r.x ∉ G →
    ¬ Cap (load G T j₀ (fun _ => 1)) 2 ((3949000000/(l:ℚ)^2)*coeff (B₀.chart E) G 2) →
    ∃ D, G ≤ D ∧ Trace B₀ D (incident D T j₀) j₀ l s v₀ 39000 ∧
      Still ((Pole.mover d R).differential d) D (5980*(r.x-18768))
        ((Pole.mover d R).check d b ι u n r.x)

end Aster71
end


/-! Transfer the determinant cuts through the regular graph and discharge
the hypothesis of JetData.graph_reduced. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Pole
open MvPolynomial Finset Filter Module Koala73.Geometry Koala73.Protocol
open scoped Classical
local notation "J" => Fin 4
local notation "Y" => Option J
local notation "Poly" => MvPolynomial J
local notation "Ext" => MvPolynomial Y

variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {D A F : Poly E} {R : Driver E} {P Q : Ideal (Ext E)} {g : Ext E}
  {x : J → E} {s v e l i t n N : ℕ} {B : Box J}
  {T : Finset K} {j : K → J → E} {r : Rate}
  {f : Family} {b : f.Basis} {ι : K →+* E} {u : E}

theorem graph_load (he : eqn D A ∈ Q) (hd : ∀ z ∈ T, eval (j z) D ≠ 0) :
    load Q T (liftPoint D A ∘ j) (fun _ => 1) = load (base Q) T j (fun _ => 1) := by
  funext n
  unfold load
  refine sum_congr rfl fun z hz => ?_
  rw [Function.comp_apply,local_size he (hd z hz)]

theorem graph_inj (D A : Poly E) (hj : Set.InjOn j (T : Set K)) :
    Set.InjOn (liftPoint D A ∘ j) (T : Set K) := by
  intro z hz y hy h
  exact hj hz hy (funext fun i => congrFun h (some i))

theorem lift_order
    (he : up Q (F^N) = up Q D ^ e * Ideal.Quotient.mk Q g)
    (hv : eval x D ≠ 0) (ht : 0 < t) (hn : 0 < N)
    (hf : F ∈ thick x t) (A : Poly E) :
    g ∈ Q ⊔ thick (liftPoint D A x) (t*N) := by
  let y := liftPoint D A x
  let I := Q ⊔ thick y (t*N)
  have h₁ : inc E (F^N) ∈ I := by
    apply Ideal.mem_sup_right
    apply inc_thick
    change F^N ∈ thick x (t*N)
    rw [thick_eq_pow,pow_mul]
    rw [thick_eq_pow] at hf
    exact Ideal.pow_mem_pow hf _
  have h₂ : inc E D ^ e * g - inc E (F^N) ∈ Q := by
    apply Ideal.Quotient.eq.mp
    rw [map_mul,map_pow]
    exact he.symm
  have h₃ : inc E D ^ e * g ∈ I := by
    have hh := I.add_mem (show inc E D ^ e * g - inc E (F^N) ∈ I from Ideal.mem_sup_left h₂) h₁
    rwa [sub_add_cancel] at hh
  have hv' : eval y (inc E D ^ e) ≠ 0 := by
    rw [map_pow,inc_eval]
    exact pow_ne_zero _ hv
  refine cancel_jet (n:=t*N-1) hv' ?_ h₃
  rw [Nat.sub_add_cancel (by exact Nat.mul_pos ht hn : 1 ≤ t*N)]
  exact le_sup_right

theorem lift_proper (hp : Q.IsPrime) (hf : F ∉ base Q)
    (he : up Q (F^N) = up Q D ^ e * Ideal.Quotient.mk Q g) : g ∉ Q := by
  intro hg
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg,mul_zero] at he
  have hz : inc E F ^ N ∈ Q := by
    rw [←map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mp he
  exact hf (hp.mem_of_pow_mem _ hz)

theorem lift_section (he : eqn (sep R) (num d R) ∈ Q)
    (hs : Speeds B l s v) (hs' : 161 ≤ s) (hv : 161 ≤ v)
    (hD : ∀ z ∈ T, eval (j z) (sep R) ≠ 0)
    (hh : Section d R (s/2) ((v+1)/2) e n F)
    (ht : 0 < t) (hf : ∀ z ∈ T,F ∈ thick (j z) t) :
    ∃ g, (chart B hs.pos R).lifts g (n+1) ∧
      (∀ z ∈ T,g ∈ Q ⊔ thick (liftPoint (sep R) (num d R) (j z)) (t*(500*l))) ∧
      ∀ P : Ideal (Ext E), Q ≤ P → P.IsPrime → F ∉ base P → g ∉ P := by
  have he' : up Q (sep R) * pole Q = up Q (num d R) := by
    unfold up pole
    rw [←map_mul]
    exact Ideal.Quotient.eq.mpr he
  obtain ⟨g,hg,hu⟩ := scaled_lift B hs hs' hv (Ideal.Quotient.mk Q) he' hh
  refine ⟨g,hg,fun z hz => lift_order hu (hD z hz) ht (by have := hs.pos;omega)
    (hf z hz) _,?_⟩
  intro P hP hp hF
  apply lift_proper (N:=500*l) (D:=sep R) (e:=500*l*e) hp hF
  have h := congrArg (Ideal.Quotient.factor hP) hu
  rw [map_mul,map_pow (Ideal.Quotient.factor hP)] at h
  exact h

theorem cost_surface (hl : 0 < l) {x y : ℚ} (hx : 0 ≤ x) (hy : y ≤ 162200*x) :
    (81064/(500*l:ℚ)) * (75084/(500*l:ℚ)) * y ≤ 3949000000/(l:ℚ)^2*x := by
  field_simp
  linarith only [hx,hy]

theorem cost_curve (hl : 0 < l) {x y : ℚ} (hx : 0 ≤ x) (hy : 251*x ≤ y) :
    39000/(l:ℚ)*x ≤ 81064/(500*l:ℚ)*y := by
  field_simp
  linarith only [hx,hy]

theorem pay_surface (hl : 0 < l) (ht : n+1 ≤ 75084*t) :
    (81064/(500*l:ℚ))*(↑(n+1):ℚ) ≤ (↑(t*(500*l)):ℚ)*
      ((81064/(500*l:ℚ))*(75084/(500*l:ℚ))) := by
  have hh : (↑(n+1):ℚ) ≤ 75084*(t:ℚ) := by exact_mod_cast ht
  push_cast
  push_cast at hh
  field_simp
  linarith only [hh]

theorem pay_curve (hl : 0 < l) (ht : n+1 ≤ 81064*t) :
    (↑(n+1):ℚ) ≤ (↑(t*(500*l)):ℚ)*(81064/(500*l:ℚ)) := by
  have hh : (↑(n+1):ℚ) ≤ 81064*(t:ℚ) := by exact_mod_cast ht
  push_cast
  push_cast at hh
  field_simp
  linarith only [hh]

/-- A failed surface cut gives one expensive graph curve. -/
theorem expensive (hs : Speeds B l s v) (hs' : 161 ≤ s) (hv : 161 ≤ v)
    (h : Room B l Q (sep R) (num d R) (last R)) (hq : Q.IsPrime)
    (he : eqn (sep R) (num d R) ∈ Q)
    (hd : dim (base Q) = 2) (hq' : dim Q = 2)
    (hD : ∀ z ∈ T, eval (j z) (sep R) ≠ 0)
    (hh : Section d R (s/2) ((v+1)/2) e n F) (hne : F ∉ base Q)
    (ht : 0 < t) (ht' : n+1 ≤ 75084*t) (hf : ∀ z ∈ T,F ∈ thick (j z) t)
    (hex : ¬ Cap (load (base Q) T j (fun _ => 1)) 2
      ((3949000000/(l:ℚ)^2)*coeff (B.chart E) (base Q) 2)) :
    ∃ P : Ideal (Ext E), Q ≤ P ∧ P.IsPrime ∧ dim P = 1 ∧
      ¬ Cap (load P T (liftPoint (sep R) (num d R) ∘ j) (fun _ => 1)) 1
        ((81064/(500*l:ℚ))*coeff (chart B hs.pos R) P 1) := by
  have hl := hs.pos
  by_contra! H
  have hu : RateCap (chart B hl R) Q T (liftPoint (sep R) (num d R) ∘ j)
      (fun _ => 1) 1 (81064/(500*l:ℚ)) := H
  obtain ⟨g,hg,hg',hg₀⟩ := lift_section he hs hs' hv hD hh ht hf
  have hc := hu.uniform (P:=Q) (d:=2) (by positivity) (by decide) le_rfl hq hq'
    (hg₀ Q le_rfl hq hne) (lift_allowed hg) hg' (by positivity) (pay_surface hl ht')
  rw [graph_load he hD] at hc
  exact hex (cap_mono hc (fun _ => le_rfl) (cost_surface hl (coeff_nonneg hd.le) (h.upper hd hq')))

/-- Every affordable graph section specializing to a shifted determinant
vanishes on an expensive curve. The curve need not yet be tangent. -/
theorem force (hs : Speeds B l s v) (hs' : 161 ≤ s) (hv : 161 ≤ v)
    (he : eqn (sep R) (num d R) ∈ Q) (hj : Set.InjOn j (T : Set K))
    (hD : ∀ z ∈ T, eval (j z) (sep R) ≠ 0)
    (hp : Q.IsPrime) (hd : dim Q = 1)
    (hex : ¬ Cap (load Q T (liftPoint (sep R) (num d R) ∘ j) (fun _ => 1)) 1
        ((81064/(500*l:ℚ))*coeff (chart B hs.pos R) Q 1))
    (hh : Section d R (s/2) ((v+1)/2) e n F) (ht : 0 < t)
    (ht' : n+1 ≤ 81064*t) (hf : ∀ z ∈ T,F ∈ thick (j z) t) :
    F ∈ base Q := by
  by_contra hne
  have hl := hs.pos
  obtain ⟨g,hg,hg',hg₀⟩ := lift_section he hs hs' hv hD hh ht hf
  have hc := curve_cut (v:=fun _ => t*(500*l)*1) (graph_inj _ _ hj) hp hd
    (hg₀ Q le_rfl hp hne) (lift_allowed hg) (fun z hz => by simpa using hg' z hz)
  rw [load_scale (w:=fun _ => 1)] at hc
  apply hex
  refine cap_cancel hc (by positivity) ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (pay_curve hl ht') (coeff_nonneg hd.le)

theorem project_trace (hs : Speeds B l s v)
    (he : eqn (sep R) (num d R) ∈ Q) (hj : Set.InjOn j (T : Set K))
    (hD : ∀ z ∈ T, eval (j z) (sep R) ≠ 0)
    (hp : Q.IsPrime) (hd : dim Q = 1)
    (hex : ¬ Cap (load Q T (liftPoint (sep R) (num d R) ∘ j) (fun _ => 1)) 1
        ((81064/(500*l:ℚ))*coeff (chart B hs.pos R) Q 1)) :
    Trace B (base Q) (incident (base Q) T j) j l s v 39000 := by
  have hl := hs.pos
  have hsep : sep R ∉ base Q := by
    intro hz
    have hm : incident Q T (liftPoint (sep R) (num d R) ∘ j) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z h
      obtain ⟨hT,hj'⟩ := mem_incident.mp h
      apply hD z hT
      have hv := hj' (inc E (sep R)) hz
      rw [aeval_eq_eval,inc_eval] at hv
      exact hv
    apply hex
    rw [←load_incident Q,hm]
    exact load_unit hd (by rw [card_empty,Nat.cast_zero];positivity)
  have hh := (graph_dimension hp he hsep).trans hd
  have hb : (base Q).IsPrime := Ideal.comap_isPrime _ _
  refine ⟨hb,hh,hs,hj.mono incident_sub,fun z hz => (mem_incident.mp hz).2,?_⟩
  rw [load_incident]
  intro hx
  apply hex
  rw [graph_load he hD]
  exact cap_mono hx (fun _ => le_rfl)
    (cost_curve hl (coeff_nonneg hh.le) (lower hl B R hh hd))

/-- Both chart comparisons and the derivative filtration are now
instantiated on the law supplied by the preliminary surface test. -/
theorem graph_cut (hs : Speeds B l s v) (hs' : 161 ≤ s) (hv : 161 ≤ v)
    (hr : r.Valid b.d) (hmax : r.surface ≤ 75084) (hn : 2*r.x ≤ n) :
    GraphCut B j l s v d b ι u n r := by
  intro R G T hdata hp hd hsep _hsite hD hreg hj hcheck hex
  obtain ⟨Q,hq,hbase,he⟩ := graph_exists hp hsep (num d R)
  rw [←hbase] at hsep hd hcheck hex
  have hd' := (graph_dimension hq he hsep).symm.trans hd
  have hh := room hs hs' hv hdata hsep he
  have ht : 0 < r.x-18768 := by
    obtain ⟨_,hx,_⟩ := hr.bounds
    omega
  have hcost : r.wt b.d + 1 ≤ 75084*(r.x-18768) :=
    ((show r.wt b.d < r.surface * (r.x - 18768) from hr.charges.1)).trans_le (Nat.mul_le_mul_right _ hmax)
  generalize hδ : (18768:ℕ) = δ at ht hcost ⊢
  have hvan := hj.check hreg rfl b (y:=r.x) hδ (by omega) hn
  obtain ⟨P,hle,hprime,h₁,hheavy⟩ :=
    expensive hs hs' hv hh hq he hd hd' hD (hdata.check d b ι u hr hn)
      hcheck ht hcost hvan hex
  have h₀ : eqn (sep R) (num d R) ∈ P := hle he
  refine ⟨base P,?_,project_trace hs h₀ hj.inj hD hprime h₁ hheavy,?_⟩
  · rw [←hbase]
    exact Ideal.comap_mono hle
  intro i hi
  apply force hs hs' hv h₀ hj.inj hD hprime h₁ hheavy (hdata.persist d b ι u hr hn i) ht (by omega)
  intro z hz
  exact (Tangent.thickened (hreg z hz).velocity _).still (hvan z hz) _ i hi

end Aster71.Pole
end
end UnitFourthStable

section UnitFourthSurface
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.Fourth
open MvPolynomial Finset Module Koala73.Geometry
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {F G : MvPolynomial Coord E} {x : Coord → E} {w : Coord → ℕ}
  {T : Finset K} {f : Family} {ι : K →+* E} {u : E}
  {j : K → Coord → E} {B : Box Coord}
  {a b c s v l m n : ℕ}

def dir (F G : MvPolynomial Coord E) (i : Coord) :=
  if i = 3 then 24 * F else G * after 3 i

def engine (d : Derivation ℤ E E) (F G : MvPolynomial Coord E) : Motion E Coord where
  D := G * G
  R := dr d G (dir F G) G + dr d G (dir F G) G
  v := fun i => G * dir F G i
  value := 0

theorem small (d : Derivation ℤ E E) (hG : WeightCap w a G)
    (hF : WeightCap w (w 3 + b) F) (hab : a ≤ b) (h : a+b ≤ c) (hc : w 0 ≤ c)
    (hw : ∀ i, WeightCap w (w i + (b-a)) (after 3 i : MvPolynomial Coord E)) :
    (engine d F G).Small w c := by
  have hd (i) : WeightCap w (w i + b) (dir F G i) := by
    unfold dir
    split
    · subst i
      simpa only [zero_add,map_ofNat] using ((WeightCap.const (w:=w) (24:E)).mul hF)
    exact (hG.mul (hw i)).mono (by omega)
  have he := dr_cap d G (dir F G) (hG.mono hab) hd hG
  exact ⟨(hG.mul hG).mono (by omega),(he.add he).mono h,
    fun i => (hG.mul (hd i)).mono (by omega),hc⟩

theorem regular (h : Aligned d x 3) (hn : eval x G ≠ 0)
    (he : 24 * eval x F = eval x G * d (x 3)) : (engine d F G).Regular d x := by
  have hv (i : Coord) : eval x (dir F G i) = eval x G * d (x i) := by
    unfold dir
    split
    · subst i
      rw [eval_mul,map_ofNat,he]
    rename_i hi
    have hh := h.trimmed i hi
    rw [freeze_full] at hh
    rw [eval_mul,hh]
  refine ⟨?_,?_,?_⟩
  · exact show eval x (G*G) ≠ 0 by rw [map_mul];exact mul_ne_zero hn hn
  · simp only [engine,eval_add,dr_eval d _ _ x hv,eval_mul,Derivation.leibniz,smul_eq_mul]
  intro i
  simp only [engine,eval_mul,hv,mul_assoc]

structure Bounds (F G : MvPolynomial Coord E) : Prop where
  first : WeightCap (fun _ => 1) 195 F
  next : WeightCap Fin.val 85 F
  lead : WeightCap (fun _ => 1) 194 G
  endCap : WeightCap Fin.val 82 G

theorem Bounds.one (h : Bounds F G) (d : Derivation ℤ E E) (hb : 388 ≤ s) :
    (engine d F G).Small (fun _ => 1) s :=
  small d (a:=194) (b:=194) h.lead h.first le_rfl hb (by omega) (after_one 3)

theorem Bounds.idx (h : Bounds F G) (d : Derivation ℤ E E) (hb : 165 ≤ v) :
    (engine d F G).Small Fin.val v :=
  small d (a:=82) (b:=83) h.endCap (h.next.mono (by decide)) (by decide) hb
    ((show (0:Coord).val ≤ 165 by decide).trans hb) (after_index 3)

theorem Bounds.stream (h : Bounds F G) (hj : JetData f ι u d j T 3 n)
    (hc : Speeds B l s v) (hs : 388 ≤ s) (hv : 165 ≤ v)
    (hn : ∀ z ∈ T, eval (j z) G ≠ 0)
    (he : ∀ z ∈ T, 24 * eval (j z) F = eval (j z) G * d (j z 3)) :
    OnCurve f ι u j T B l n (engine d F G).D ((engine d F G).flow d) :=
  (engine d F G).onCurve (d:=d) (fun z hz => regular (hj.aligned z hz) (hn z hz) (he z hz))
    hj.init hj.constant hj.unit hj.char hj.fresh hj.inside hj.inj hc.pos
    (by rw [hc.first];exact h.one d hs) (by rw [hc.second];exact h.idx d hv)
    hc.horizontal hc.vertical

variable {basis : f.Basis} {r : Rate} {I₀ P : Ideal (MvPolynomial Coord E)}
theorem Bounds.allowed (h : Bounds F G) (hc : Speeds B l s v) (hs : 388 ≤ s)
    (hv : 165 ≤ v) : Allowed (B.chart E) G (1/(l:ℚ)) := by
  have hl := hc.pos
  refine ⟨l,1,hl,B.power (a:=s) (b:=v) ?_ ?_ hc.horizontal hc.vertical,?_⟩
  · rw [hc.first,one_mul]
    exact h.lead.mono (by omega)
  · rw [hc.second,one_mul]
    exact h.endCap.mono (by omega)
  rw [Nat.cast_one,mul_one_div,div_self (by positivity)]

theorem Bounds.curves [CharP E 2130706433] (h : Bounds F G)
    (hj : JetData f ι u d j T 3 n) (hc : Speeds B l s v)
    (hs : 388 ≤ s) (hv : 165 ≤ v) (hg : G ≠ 0)
    (he : ∀ z ∈ T, 24 * eval (j z) F = eval (j z) G * d (j z 3))
    (hr : r.Valid basis.d) (hn : 2*r.beta ≤ n) (hl : l ≤ r.c) :
    RateCap (B.chart E) I₀ T j (fun _ => 1) 1 ((r.c+1:ℚ)/l) := by
  intro P _ hp hd
  by_cases hG : G ∈ P
  · have hh := has_variable hp.ne_top hG hg
    let i := G.vars.max' hh
    have hi : i ∈ G.vars := max'_mem _ _
    have hlaw : Law G i 194 82 :=
      ⟨total_of_cap h.lead,h.endCap,fun _ ha => le_max' _ _ ha⟩
    exact (hj.sub (Subset.refl _) (by omega : i ≤ 3)).curve hlaw hi (by decide : 194 < 2130706433)
      hc (by omega) (by omega) hr hn hl P (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hG)) hp hd
  rw [←load_incident,add_div]
  let S := incident P T j
  have hi : S ⊆ T := incident_sub
  have hz : ∀ z ∈ S, j z ∈ zeroLocus E P := fun _ h => (mem_incident.mp h).2
  apply discard_one (hj.inj.mono hi) hp hd hG (h.allowed hc hs hv)
  let W := S.filter fun z => eval (j z) G ≠ 0
  have hw : W ⊆ S := filter_subset _ _
  have sub := hj.sub (hw.trans hi) (le_refl 3)
  have hc' := h.stream sub hc hs hv (fun z hz => (mem_filter.mp hz).2)
    (fun z hz => he z (hi (hw hz)))
  refine hc'.onPrime hr hn hl ?_ hp hd (fun z hz' => hz z (hw hz'))
  simpa only [Motion.flow,eval_X,engine] using sub.values


def driver (F G : MvPolynomial Coord E) : Pole.Driver E :=
  ⟨G,fun _ => -(24*F)⟩

theorem driver_mover (d : Derivation ℤ E E) (F G : MvPolynomial Coord E) :
    Pole.mover d (driver F G) = engine d F G := by
  have he : Pole.field d (driver F G) = dir F G := by
    funext i
    by_cases hi : i = 3
    · subst i
      simp [Pole.field,driver,Pole.sep,Pole.num,dir,after]
    simp [Pole.field,driver,Pole.sep,dir,hi]
  simp only [Pole.mover,Pole.vel,he,engine]
  rfl

theorem Bounds.data (h : Bounds F G) (hs : 388 ≤ s) (hv : 165 ≤ v) :
    Pole.Data (driver F G) (s/2) ((v+1)/2) := by
  refine ⟨by omega,by omega,⟨h.lead.mono (by omega),h.endCap.mono (by omega)⟩,fun d => ?_⟩
  change WeightCap _ _ (-(24*F)) ∧ WeightCap _ _ (-(24*F))
  rw [← neg_mul]
  have he : -(24:MvPolynomial Coord E) = C (-(24:E)) := by simp [map_ofNat]
  rw [he]
  exact ⟨(h.first.scal _).mono (by omega),(h.next.scal _).mono (by omega)⟩
end Aster71.Contact.JointSeed.Fourth

namespace Aster71.Pole
open MvPolynomial Koala73.Geometry

theorem mover_normal {E : Type} [Field E] (d : Derivation ℤ E E) (R : Driver E) :
    Normal d (mover d R) := by
  change deriv d R (sep R * sep R) = (sep R * sep R) * (vel d R (sep R) + vel d R (sep R))
  rw [scaled,Derivation.leibniz]
  simp only [smul_eq_mul]
  ring
end Aster71.Pole
end

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {E F : Type} [Field E] [Field F] {d : Derivation ℤ E E} {δ : Derivation ℤ F F}
  {φ : MvPolynomial Coord E →+* F} {M N : Motion E Coord}
  {T : Finset K} {f : Family} {ι : K →+* E} {u : E}
  {j : K → Coord → E} {B : Box Coord}
  {s v l n y : ℕ} {a : ℚ} {P Q : Ideal (MvPolynomial Coord E)}

theorem Heavy.graph_parallel (h : Heavy B P T j s v l a 34000) (hs : Speeds B l s v)
    (hu : s ≤ 492) (hM : M.Small B.S s) (hN : N.Small B.S 492)
    (hm : ∀ z ∈ T, M.Regular d (j z)) (hn : ∀ z ∈ T, N.Regular d (j z)) :
    Parallel d P M N := by
  rw [hs.first] at hM hN
  have hh (i : Coord) : N.D * M.v i - M.D * N.v i ∈ P := by
    refine h.contains (hs.ordinary_charge _) (t:=1) (by decide) ?_ ?_
    · have h₀ := total_of_cap (hN.denom.mul (hM.velocity i))
      have h₁ := total_of_cap (hM.denom.mul (hN.velocity i))
      have h₂ := (totalDegree_sub ..).trans (max_le_max h₀ h₁)
      omega
    intro z hz
    rw [thick_one,aeval_eq_eval,map_sub,map_mul,map_mul,(hm z hz).velocity,(hn z hz).velocity,
      mul_left_comm,sub_self]
  intro A
  unfold Motion.differential
  rw [dr_apply,dr_apply,mul_add,mul_add,mul_sum,mul_sum,mul_left_comm N.D M.D,
    add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply Ideal.sum_mem
  intro i _
  rw [← mul_assoc,← mul_assoc,← sub_mul]
  exact Ideal.mul_mem_right _ _ (hh i)

end Aster71
end

set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

variable {b₀ w₀ w₁ : ℕ}

theorem Trace.graph_trim [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75084) (hl : l ≤ 34000) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 388 ≤ s) (hv : 165 ≤ v₀) (hs' : s ≤ 395)
    (graph : GraphCut B₀ j₀ l s v₀ d b ι (ν Polynomial.X) n r)
    (hh : Heavy B₀ G T j₀ s v₀ l ((r.c+1:ℚ)/l) 34000)
    (hU : Prime U) (hU' : U ∈ G) (hi : 3 ∈ U.vars)
    (hu : Law U 3 b₀ w₀) (hb' : b₀ ≤ 247) (hw : w₀ ≤ 106)
    {A₀ : Pole.Driver E} (hdata : Pole.Data A₀ (s/2) ((v₀+1)/2))
    (h₁ : (Pole.mover d A₀).Small B₀.S s) (h₂ : (Pole.mover d A₀).Small B₀.T v₀)
    (hm : ∀ z ∈ T, (Pole.mover d A₀).Regular d (j₀ z))
    (hV : V ∉ Ideal.span {U}) (hVd : V.totalDegree ≤ 7652) (hVw : WeightCap Fin.val 3284 V)
    (hVz : ∀ z ∈ T, eval (j₀ z) V = 0)
    (hR : R ∈ G) (hR' : pderiv 3 R ∉ G) (hreg : ∀ z ∈ T, eval (j₀ z) (pderiv 3 R) ≠ 0)
    {b₁ : ℕ} (hLaw : Law R 3 b₁ w₁) (hb₁ : b₁ ≤ 247) (ha₁ : w₁ ≤ 106)
    (hRk : ShortEq k R) (hUk : ShortEq k U) (hVk : ShortEq k V) :
    Cap (load G T j₀ (fun _ => 1)) 2 ((4119000000/(l:ℚ)^2)*coeff (B₀.chart E) G 2) := by
  have hc : r.c+1 ≤ 117500 := by have := hr.tight; omega
  let M := Pole.mover d A₀
  have hM : Normal d M := Pole.mover_normal d A₀
  have h₀ : M.value = 0 := rfl
  have hD (z : K) (hz : z ∈ T) : eval (j₀ z) (Pole.sep A₀) ≠ 0 := by
    intro he'
    apply (hm z hz).unit
    change eval _ (Pole.sep A₀ * Pole.sep A₀) = 0
    rw [map_mul,he',zero_mul]
  have hs₁ : (scalarMotion d R).Small B₀.S 492 := by
    rw [he.first];exact hLaw.first (by decide) (by omega)
  have hs₂ : (scalarMotion d R).Small B₀.T 207 := by
    rw [he.second];exact hLaw.second (by omega)
  have hreg' (z : K) (hz : z ∈ T) : (scalarMotion d R).Regular d (j₀ z) :=
    (hjet.aligned z hz).full_regular (by rw [←aeval_eq_eval];exact hh.sites z hz R hR) (hreg z hz)
  have hmem : V ∈ G := hh.contains (he.ordinary_charge V)
    (t:=1) (by decide) (by omega)
    (fun z hz => thick_one.mpr (by rw [aeval_eq_eval];exact hVz z hz))
  have hdeg := hu.ordinary.trans hb'
  have ht := hh.graph_implies_tangent he (p:=2130706433) (by decide) (by decide)
    hLaw h₁ h₂ hm hR hR' hb₁ hU' hU hdeg ⟨V,hV,hVd,hVz⟩
  have hpar := hh.graph_parallel he (by omega) h₁ hs₁ hm hreg'
  have ht₀ : T.Nonempty := by
    by_contra! h
    apply hh.excess
    apply load_unit hh.dim_eq
    rw [h,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨y,hy⟩ := ht₀
  have hmG : M.D ∉ G := fun h' => (hm y hy).unit (by rw [←aeval_eq_eval]; exact hh.sites y hy _ h')
  have hsG : (scalarMotion d R).D ∉ G := fun h' => (hreg' y hy).unit
    (by rw [←aeval_eq_eval]; exact hh.sites y hy _ h')
  have hst := hpar.tangent hh.prime (le_refl _) hmG ht
  have hsepD : Pole.sep A₀ ∉ G := fun he' => hD y hy (by rw [←aeval_eq_eval];exact hh.sites y hy _ he')
  have hcheck : (scalarMotion d R).check d b ι (ν Polynomial.X) n r.x ∉ G := by
    intro h'
    have hstable : GraphStable G T b ι (ν Polynomial.X) d j₀ n r B₀ l s v₀ R :=
      ⟨hh,hjet,hR,hR',hreg',hs₂,hst,h'⟩
    exact hstable.closed hι hd' hchar hr hn hn' (by omega) hl h3 he.second
      (by intro i;rwa [he.first,mul_one]) he.vertical hRk
      (chart_two hU' hUk hU hV hmem (Or.inl hVk))
  obtain ⟨hb₂,hx,_⟩ := hr.bounds
  have hnc : M.check d b ι (ν Polynomial.X) n r.x ∉ G := fun h' =>
    hcheck ((hpar.check hh.prime (le_refl _) hmG hsG ht hM (Aster71.scalar_rate d R)
      (show M.value = (scalarMotion d R).value from h₀)
      hjet.char b ι (ν Polynomial.X) (y:=r.x) (by omega) (by omega)).mp h')
  obtain ⟨L,hL,hcost,haux,hsep⟩ := Shadow.graph_separate hh.prime hh.dim_eq hR hR' hst he (by omega) hs' (by omega)
    hU hi hu hs hb' hw hv hV hVd hVw hU' hmem
  have hgd : affineDegree G ≤ 1891000 := by
    refine (joint_degree hh.dim_eq hU hU' hV hmem).trans ?_
    exact_mod_cast (Nat.mul_le_mul hdeg hVd).trans (by decide : 247*7652 ≤ 1891000)
  have hpd := active_partial (hdeg.trans_lt (by decide : 247 < 2130706433)) hi
  let Y₀ := T.filter (fun z => eval (j₀ z) L ≠ 0)
  have hy : Y₀ ⊆ T := filter_subset _ _
  have hj := hjet.sub hy (le_refl 3)
  have hreg₁ := fun z hz => hreg' z (hy hz)
  refine cap_mono ?_ (fun _ => le_rfl)
    (mul_le_mul_of_nonneg_right (graph_costs (l:=l) hc).2.1 (coeff_nonneg hh.dim_eq.le))
  refine hh.curves.discard (d:=2) hh.pos (by decide) le_rfl hh.prime hh.dim_eq hL
    (hcost.allowed he.pos he.horizontal he.vertical) ?_
  by_contra hex
  obtain ⟨P,hle,htrace,hstill⟩ := graph A₀ G Y₀ hdata hh.prime hh.dim_eq hsepD
    (fun z hz => hh.sites z (hy hz)) (fun z hz => hD z (hy hz)) (fun z hz => hm z (hy hz)) hj hnc hex
  exact Trace.graph_absurd hj he hι hd' hchar hr hn hn' hmax hl h3 ha (by omega) (by omega) hs' hh.prime hh.dim_eq hgd
    h₀ ht h₁ h₂ (fun z hz => hm z (hy hz)) hM hpar hs₂ hreg₁ hU hU' hpd (by omega) hR hR' hV hmem hRk hUk hVk
    (L:=L) (fun z hz => (mem_filter.mp hz).2) haux hsep hcheck hle htrace hnc hstill

end Aster71
end

-- SweepReduced

set_option maxHeartbeats 1900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71
open MvPolynomial Finset Koala73.Geometry Koala73.Protocol
open scoped Classical Pointwise

variable {E F : Type} [Field E] [Field F]
   {n m i j : ℕ}

variable {k H : Type} [Field k] [Field H] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] [Algebra (Polynomial F) H]
  [IsFractionRing (Polynomial F) H] {d : Derivation ℤ E E} {δ : Derivation ℤ H H} {v : F}
local notation "ν" => algebraMap (Polynomial k) E
local notation "κ" => algebraMap (Polynomial F) H

variable {P Q : Polynomial F} {δ₀ : Derivation ℤ F F}

local notation "Coord" => Fin 4
variable {N g : ℕ} {φ : MvPolynomial Coord E →+* F} {ψ : MvPolynomial Coord E →+* H}
  {M : Motion E Coord} {f : Family} {b : f.Basis} {ι : K →+* E} {u : E} {s y t : ℕ}

variable {A B : Polynomial H} {χ : K →+* H} {z w : H}

variable {r : Rate} {W : Coord → ℕ} {l : ℕ}

variable {D G : Ideal (MvPolynomial Coord E)} {R S : MvPolynomial Coord E}
  {κ₀ : K →+* k} {a e : ℚ}

variable {T : Finset K} {j₀ : K → Coord → E} {B₀ : Box Coord} {v₀ : ℕ}
  [Infinite E]

variable {U V : MvPolynomial Coord E}
variable {L : MvPolynomial Coord E}

variable {b₀ w₀ w₁ : ℕ}

open Contact.JointSeed.Fourth

variable {X₀ Y₀ : MvPolynomial Coord E} {c : ℚ} {w₂ : ℕ}

theorem Heavy.pick_fast [CharP E 2130706433]
    (hh : Heavy B₀ G T j₀ s v₀ l c 34000) (he : Speeds B₀ l s v₀)
    (hj : JetData f ι u d j₀ T 3 n)
    (hs : 388 ≤ s) (hv : 165 ≤ v₀) (hd : NaturalDeriv k d)
    (hu : Law U 3 b₀ w₀) (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 247) (hw' : w₀ ≤ 106)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000) (hUg : U ∈ G)
    (mode : (b₀ ≤ 195 ∧ w₀ ≤ 85) ∨ ∃ X₀ Y₀ w₂, Bounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧
      PolyBox k w₂ Y₀ ∧ w₂ ≤ 1100000000 ∧
      ∀ z ∈ T, 24 * eval (j₀ z) X₀ = eval (j₀ z) Y₀ * d (j₀ z 3)) :
    ∃ (A₀ : Pole.Driver E), ∃ R L b₁ a, Law R 3 b₁ a ∧ b₁ ≤ 247 ∧ a ≤ 106 ∧
      R ∈ G ∧ pderiv 3 R ∉ G ∧ ShortEq k R ∧
      Pole.Data A₀ (s/2) ((v₀+1)/2) ∧ (Pole.mover d A₀).Small B₀.S s ∧ (Pole.mover d A₀).Small B₀.T v₀ ∧
      L ∉ G ∧ Tariff B₀ s v₀ L 2 ∧
      ∀ z ∈ T, eval (j₀ z) L ≠ 0 → eval (j₀ z) (pderiv 3 R) ≠ 0 ∧ (Pole.mover d A₀).Regular d (j₀ z) := by
  have small (R : MvPolynomial Coord E) (b₁ a : ℕ) (hf : Law R 3 b₁ a)
      (hb₁ : b₁ ≤ 195) (ha₁ : a ≤ 85) (hmem : R ∈ G) (hunk : pderiv 3 R ∉ G)
      (hRk : ShortEq k R) :
      ∃ (A₀ : Pole.Driver E), ∃ R L b₁ a, Law R 3 b₁ a ∧ b₁ ≤ 247 ∧ a ≤ 106 ∧
      R ∈ G ∧ pderiv 3 R ∉ G ∧ ShortEq k R ∧
      Pole.Data A₀ (s/2) ((v₀+1)/2) ∧ (Pole.mover d A₀).Small B₀.S s ∧ (Pole.mover d A₀).Small B₀.T v₀ ∧
      L ∉ G ∧ Tariff B₀ s v₀ L 2 ∧
      ∀ z ∈ T, eval (j₀ z) L ≠ 0 → eval (j₀ z) (pderiv 3 R) ≠ 0 ∧ (Pole.mover d A₀).Regular d (j₀ z) := by
    refine ⟨Pole.implicitDriver R,R,pderiv 3 R,b₁,a,hf,by omega,by omega,hmem,hunk,hRk,
      Pole.from_law hf (by omega) (by omega) (by omega) (by omega),?_,?_,hunk,⟨?_,?_⟩,?_⟩
    · rw [he.first,Pole.implicit_mover];exact hf.first he.ordinary (by omega)
    · rw [he.second,Pole.implicit_mover];exact hf.second (by omega)
    · rw [he.first];exact ((WeightCap.of_total hf.ordinary).pd 3).mono (by omega)
    · rw [he.second];exact (hf.index.pd 3).mono (by omega)
    rw [Pole.implicit_mover]
    exact fun z hz hx => ⟨hx,(hj.aligned z hz).full_regular
      (by rw [←aeval_eq_eval];exact hh.sites z hz _ hmem) hx⟩
  rcases mode with ⟨hb,hw⟩ | ⟨X₀,Y₀,w₂,hh₁,hy,hy',hy'',hrel⟩
  · obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ :=
      hh.full he hj.aligned (by omega) hu hi (by omega : b₀<2130706433) hUg
    exact small R b₀ a hf hb (by omega) hmem hunk (hder.graph_short hd hU hu' (hu.ordinary.trans hb'))
  by_cases hY : Y₀ ∈ G
  · have hm := has_variable hh.prime.ne_top hY hy
    let i := Y₀.vars.max' hm
    have hi' : i ∈ Y₀.vars := max'_mem _ _
    have hlaw : Law Y₀ i 194 82 :=
      ⟨total_of_cap hh₁.lead,hh₁.endCap,fun _ ha => le_max' _ _ ha⟩
    obtain ⟨F,k',t,hF,_,h₁,h₂,h₃,h₄⟩ :=
      hlaw.trace hi' (Derived.base (d:=d) (H:=Y₀)) (by decide : 194 < 2130706433) hh.prime.ne_top hY
    obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ := hh.prolonged he hj.aligned (by decide) hF h₂ h₃ h₄
    exact small R 194 a hf (by decide) (by omega) hmem hunk
      (hder.graph_short hd hy' hy'' (hlaw.ordinary.trans (by decide)))
  obtain ⟨R,a,hf,hf',hder,hmem,hunk⟩ :=
    hh.full he hj.aligned (by omega) hu hi (by omega : b₀<2130706433) hUg
  refine ⟨driver X₀ Y₀,R,Y₀ * pderiv 3 R,b₀,a,hf,hb',by omega,hmem,hunk,
    hder.graph_short hd hU hu' (hu.ordinary.trans hb'),hh₁.data hs hv,
    ?_,?_,hh.prime.mul_notMem hY hunk,⟨?_,?_⟩,?_⟩
  · rw [he.first,driver_mover];exact hh₁.one d hs
  · rw [he.second,driver_mover];exact hh₁.idx d hv
  · rw [he.first];exact (hh₁.lead.mul ((WeightCap.of_total hf.ordinary).pd 3)).mono (by omega)
  · rw [he.second];exact (hh₁.endCap.mul (hf.index.pd 3)).mono (by omega)
  rw [driver_mover]
  intro z hz hx
  rw [map_mul] at hx
  exact ⟨right_ne_zero_of_mul hx,regular (hj.aligned z hz) (left_ne_zero_of_mul hx) (hrel z hz)⟩

theorem JetData.graph_reduced [CharP E 2130706433]
    (hjet : JetData f ι (ν Polynomial.X) d j₀ T 3 n)
    (he : Speeds B₀ l s v₀) (hι : ι = (lifted E).comp κ₀) (hd' : NaturalDeriv k d)
    (hchar : ∀ i : ℕ,i+1 < 2130706433 → (i+1:E) ≠ 0)
    (hr : r.Valid b.d) (hn : 2*r.x+1000000 ≤ n) (hn' : n ≤ 2130706433)
    (hmax : r.surface ≤ 75084) (hl : l ≤ 34000) (h3 : 3 ∣ l) (ha : l*v₀ ≤ B₀.a)
    (hs : 388 ≤ s) (hv : 165 ≤ v₀) (hs' : s ≤ 395)
    (hu : Law U 3 b₀ w₀) (mode : (b₀ ≤ 195 ∧ w₀ ≤ 85) ∨ ∃ X₀ Y₀ w₂, Bounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧
      PolyBox k w₂ Y₀ ∧ w₂ ≤ 1100000000 ∧
      ∀ z ∈ T, 24 * eval (j₀ z) X₀ = eval (j₀ z) Y₀ * d (j₀ z 3))
    (hi : 3 ∈ U.vars) (hb' : b₀ ≤ 247) (hw' : w₀ ≤ 106) (hq : Prime U)
    (hU : PolyBox k w₁ U) (hu' : w₁ ≤ 1100000000)
    (haux : ∃ V, V ∉ Ideal.span {U} ∧ V.totalDegree ≤ 7652 ∧ WeightCap Fin.val 3284 V ∧
      ShortEq k V ∧ ∀ z ∈ T, eval (j₀ z) V = 0) :
    RateCap (B₀.chart E) (Ideal.span {U}) T j₀ (fun _ => 1) 2 (4120000000/(l:ℚ)^2) := by
  obtain ⟨V,hV,hVd,hVw,hVk,hVz⟩ := haux
  have hc' := hr.bounds.2.2.2.1
  have hc : r.c+1 ≤ 117500 := by have := hr.tight; omega
  have hβ := hr.bounds.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hcost,_,hend⟩ := Trace.graph_costs (l:=l) hc
  intro P hP hprime hdim
  let W₀ := incident P T j₀
  let C₀ := (r.c+1:ℚ)/l
  let A₀ := C₀*(34000/l)
  let M₀ := coeff (B₀.chart E) P 2
  have hm : 0 ≤ M₀ := coeff_nonneg hdim.le
  have hC : 0 ≤ C₀ := by unfold C₀;positivity
  have hW : W₀ ⊆ T := incident_sub
  have hz (z : K) (hw : z ∈ W₀) : j₀ z ∈ zeroLocus E P := (mem_incident.mp hw).2
  have hj := hjet.sub hW (le_refl 3)
  have hcur : RateCap (B₀.chart E) P W₀ j₀ (fun _ => 1) 1 C₀ := by
    rcases mode with ⟨hb,hw⟩ | ⟨X₀,Y₀,w₂,hh₁,hy,hy',hy'',hrel⟩
    · exact ((hj.curve hu hi (by omega : b₀<2130706433) he (by omega) (by omega) hr
        (by omega) (by omega)).restrict hP)
    exact hh₁.curves (I₀:=P) hj he hs hv hy
      (fun z hz => hrel z (hW hz)) hr (by omega) (by omega)
  have hbase := hP (Ideal.mem_span_singleton_self U)
  rw [←load_incident]
  have hdir : 4119000000/(l:ℚ)^2 ≤ 4120000000/(l:ℚ)^2 :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  by_cases hh : Cap (load P W₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hh (fun _ => le_rfl) (mul_le_mul_of_nonneg_right (hcost.trans hdir) hm)
  have hh₀ : Heavy B₀ P W₀ j₀ s v₀ l C₀ 34000 :=
    ⟨hprime,hdim,hz,he.pos,he.horizontal,he.vertical,hC,hcur,by simpa [A₀,M₀] using hh⟩
  obtain ⟨A,R,L,b₁,a,hf,hb₁,ha₁,hmem,hunk,hRk,hdata,h₁,h₂,hL,hcostL,hreg⟩ :=
    hh₀.pick_fast he hj hs hv hd' hu hi hb' hw' hU hu' hbase
      (mode.imp_right (by
        rintro ⟨X₁,Y₁,w,h₁,h₂,h₃,h₄,h₅⟩
        exact ⟨X₁,Y₁,w,h₁,h₂,h₃,h₄,fun z hz => h₅ z (hW hz)⟩))
  let S₀ := W₀.filter (fun z => eval (j₀ z) L ≠ 0)
  have hS : S₀ ⊆ W₀ := filter_subset _ _
  refine cap_mono ?_ (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hend hm)
  refine hcur.discard (d:=2) hC (by decide) le_rfl hprime hdim hL
    (hcostL.allowed he.pos he.horizontal he.vertical) ?_
  by_cases hex : Cap (load P S₀ j₀ (fun _ => 1)) 2 (A₀*M₀)
  · exact cap_mono hex (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hcost hm)
  have hheavy : Heavy B₀ P S₀ j₀ s v₀ l C₀ 34000 :=
    ⟨hprime,hdim,fun z hz' => hz z (hS hz'),he.pos,he.horizontal,he.vertical,hC,hcur.sub hS,
      by simpa [A₀,M₀] using hex⟩
  exact Trace.graph_trim (hj.sub hS (le_refl 3)) he hι hd' hchar hr hn hn' hmax hl h3 ha hs hv hs'
    (Pole.graph_cut he (by omega) (by omega) hr hmax (by omega)) hheavy hq hbase hi hu hb' hw'
    hdata h₁ h₂ (fun z hz => (hreg z (hS hz) (mem_filter.mp hz).2).2)
    hV hVd hVw (fun z hz => hVz _ (hW (hS hz))) hmem hunk
    (fun z hz => (hreg z (hS hz) (mem_filter.mp hz).2).1) hf hb₁ ha₁
    hRk (hU.graph_short hu' (hu.ordinary.trans hb')) hVk

end Aster71
end
end UnitFourthSurface

section UnitFourthLaunch
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact.JointSeed.Fourth
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Koala73.Geometry.Halyard71
open scoped Classical Pointwise
open ProximityPrize.Benchmark Koala73.Protocol
local notation "Coord" => Fin 4
variable {E : Type} [Field E] {d : Derivation ℤ E E}
  {F G : MvPolynomial Coord E} {x : Coord → E} {w : Coord → ℕ}
  {T : Finset K} {f : Family} {ι : K →+* E} {u : E}
  {j : K → Coord → E} {B : Box Coord}
  {a b c s v l m n : ℕ}


section
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {ρ : K →+* k} {A Q : Form k}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ f

theorem Result.bounds (h : Result ρ f A Q) : Bounds (toE A) (toE Q) := by
  refine ⟨WeightCap.of_total ?_,?_,WeightCap.of_total ?_,?_⟩
  · rw [base_degree];exact h.left.1
  · have hh := h.left.2
    rw [←base_index (E:=E)] at hh
    exact fun a ha => (Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hh
  · rw [base_degree];exact h.right.1
  · have hh := h.right.2
    rw [←base_index (E:=E)] at hh
    exact fun a ha => (Finset.le_sup (f:=Finsupp.weight Fin.val) ha).trans hh

theorem Result.law (h : Result ρ f A Q) (hd : NaturalDeriv k d) :
    ∀ z ∈ f.labels, 24 * eval (jets z) (toE A) = eval (jets z) (toE Q) * d (jets z 3) := by
  intro z hz
  let L := (f.g z).map ρ
  change 24 * eval (point E L) (toE A) = eval (point E L) (toE Q) *
      d (algebraMap (Polynomial k) E (state L 3))
  rw [read_field,read_field,hd,←map_ofNat (algebraMap (Polynomial k) E),
    ←map_mul,←map_mul]
  exact congrArg _ ((h.hits z hz).trans (mul_comm ..))
end
end Aster71.Contact.JointSeed.Fourth
end

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Layers
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] [Infinite E] [CharP E 2130706433]
  {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {H F G D : MvPolynomial Coord E} {x : Coord → E}
  {B : Box Coord} {b u i j m n a w q r t z l v : ℕ}
  {f : Family} {T S : Finset K} {y : K → Coord → E} {e : K → ℕ}
  {A C₀ σ s : ℚ}

local notation "ν" => algebraMap (Polynomial k) E


open Tests Contact
namespace Full
variable (h : Full f y H b u T)
include h

open Contact.JointSeed.Fourth
theorem price_fast (mini : Supply f.labels y 7619 3284 7619 (brief k f.labels y 7619) tinySum) (new : Supply f.labels y 144500 63000 144500 (fun _ _ => True) freshSum) (g : Concrete k f y) (hp : Prior D f.labels y 144500 63000 0 0 0)
    (hd : ∀ x ∈ T,eval (y x) D ≠ 0)
    (ha : Accessible (Ideal.span {H})) (hR : PolyBox k m H)
    (hm : m ≤ 1100000000) (he : fastFee b u) (hu : u ≤ 106)
    (mode : (b ≤ 195 ∧ u ≤ 85) ∨ ∃ F G q, Bounds F G ∧ G ≠ 0 ∧ PolyBox k q G ∧
      q ≤ 1100000000 ∧ ∀ z ∈ f.labels, 24 * eval (y z) F = eval (y z) G * g.d (y z 3)) :
    T.card ≤ price7110 (enlarged b u) := by
  obtain ⟨n,h₀,hnn,hs₀,he⟩ := he
  refine le_trans (le_of_lt ?_) hnn
  have hx := mini.auxiliary (hp.narrow (by decide) (by decide) le_rfl le_rfl le_rfl)
    h.toTypeCap h.derivative (h.coprime hd) (by decide) hs₀
  by_contra! hn
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq hn
  refine FastLicensed.deny he new hp h.toTypeCap h.active h.derivative ha
    (by norm_num) (hS.trans h.inside) hs (card_pos.mp (hs.symm ▸ h₀))
    (fun x hx => hd x (hS hx)) (fun x hx => h.vanishes x (hS hx)) ?_
  intro B l s ht e ho hw
  have hj := g.jets_at (hS.trans h.inside)
  obtain ⟨V,hV,hdeg,hfw,hsf,hv⟩ := hx.subset (hS.trans h.inside)
  have he : Speeds B l 388 165 := ht.speed
  have ha := ht.scale
  have hc : g.rate.c+1 ≤ 117445 := by have := g.rates.tight;omega
  have hn' := g.properties.length
  have hx' := g.rates.bounds.2.2.1
  have hβ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have he' := g.rates.bounds.2.2.2.1
  have hs₁ := h.small
  obtain ⟨κ₀,hι⟩ := g.properties.inclusion
  refine ⟨h.prime,ht.toRoom.toStandard,ho,hw,?_,?_,by positivity,by positivity⟩
  · exact hj.graph_reduced he hι g.properties.deriv g.properties.char g.rates
      (by omega) g.properties.upper g.rates.ceiling ht.scale ht.multiple
      (he.vertical.trans ht.toRoom.flat.le) (by decide) (by decide) (by decide)
      (h.toTypeCap.model ht.toRoom).law
      (mode.imp_right (by
        rintro ⟨X₀,Y₀,w,h₁,h₂,h₃,h₄,h₅⟩
        exact ⟨X₀,Y₀,w,h₁,h₂,h₃,h₄,fun z hz => h₅ z (h.inside (hS hz))⟩))
      h.active h.small hu h.prime hR hm
      ⟨V,hV,hdeg.trans (by decide),hfw,hsf,hv⟩
  rcases mode with ⟨hb,hu'⟩ | ⟨X₀,Y₀,q,hb,hg,hG,hq,hlaw⟩
  · exact (hj.curve (h.toTypeCap.model ht.toRoom).law h.active (p:=2130706433)
      (by omega) he (by omega) (by omega) g.rates (by omega) (by omega)).mono
      (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))
  exact (hb.curves hj he (by decide) (by decide) hg
    (fun z hz => hlaw z (h.inside (hS hz))) g.rates (by omega) (by omega)).mono
    (div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity))

end Full
end Aster71.Layers
end

set_option maxHeartbeats 900000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Raw
open MvPolynomial Finset Koala73.Geometry Koala73.Loom Census
open scoped Classical

local notation "Coord" => Fin 4
variable {k E : Type} [Field k] [Field E] [Algebra (Polynomial k) E]
  [IsFractionRing (Polynomial k) E] {b u a w m n i j d : ℕ}
  {R S H F G Q : MvPolynomial Coord (Polynomial k)}
  {x : Coord → E}
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)

open Layers Koala73.Protocol
variable {f : Family} {y : K → Coord → E} {T S₀ : Finset K}
  {W : Trial} {D : MvPolynomial Coord (Polynomial k)}
  [CharP E 2130706433] [Infinite E]

open Tests

theorem credit_add (hF : F ≠ 0) (hG : G ≠ 0) :
    price7110 (enlarged F.totalDegree (index F)) + price7110 (enlarged G.totalDegree (index G)) ≤
    price7110 (enlarged (F*G).totalDegree (index (F*G))) := by
  rw [totalDegree_mul_of_isDomain hF hG, index_mul hF hG]
  have h₀ := index_le_degree F
  have h₁ := index_le_degree G
  unfold price7110 enlarged
  omega

theorem spread_fast (hr : R ≠ 0)
    (hj : Set.InjOn (fun z => y z 0) (T : Set K))
    (h : ∀ H, Atom R H → (locus y T H).card ≤ price7110 (enlarged H.totalDegree (index H))) :
    (locus y T R).card ≤ R.totalDegree + price7110 (enlarged R.totalDegree (index R)) := by
  induction R using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact False.elim (hr rfl)
  | h₂ F hF => simp [locus_unit hF]
  | h₃ F H hF hp ih =>
    have h₀ : (locus y T H).card ≤ H.totalDegree + price7110 (enlarged H.totalDegree (index H)) := by
      rcases Nat.eq_zero_or_pos (index H) with he|he
      · exact (locus_zero hp he hj).trans (Nat.le_add_right ..)
      exact (h H ⟨hp,dvd_mul_right ..,he⟩).trans (Nat.le_add_left ..)
    have h₁ := ih hF (fun G hG =>
      h G ⟨hG.prime,hG.divides.trans (dvd_mul_left ..),hG.positive⟩)
    rw [locus_mul]
    have h₃ := credit_add hp.ne_zero hF
    have h₄ := totalDegree_mul_of_isDomain hp.ne_zero hF
    exact (card_union_le ..).trans (by omega)

end Aster71.Raw
end

noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}

open JointSeed.Fourth

def MotionData (g : Concrete k fam jets) : Prop :=
  ∃ (X₀ Y₀ : MvPolynomial Coord E) (w : ℕ), Bounds X₀ Y₀ ∧ Y₀ ≠ 0 ∧ PolyBox k w Y₀ ∧
    w ≤ 1100000000 ∧ ∀ z ∈ fam.labels, 24 * eval (jets z) X₀ = eval (jets z) Y₀ * g.d (jets z 3)

set_option maxHeartbeats 3200000 in
theorem fast_launch (ρ : K →+* k) (fam : Family) (fit : Fits fam 132078) (g : Concrete k fam (fieldJet E ρ fam)) :
    ∃ F, Launch ρ fam F E ∧ ((F.totalDegree ≤ 195 ∧ Raw.index F ≤ 85) ∨ MotionData (ρ:=ρ) g) := by
  obtain ⟨A,Q,h⟩ := exists_equation ρ fam fit
  by_cases hQ : Q = 0
  · subst Q
    have hn : A ≠ 0 := h.live.resolve_right (by simp)
    refine ⟨A,⟨hn,h.left.1.trans (by decide),h.left.2.trans (by decide),h.fh.trans (by decide),?_⟩,
      Or.inl h.left⟩
    intro z hz
    have hh := h.law g.properties.deriv z hz
    rw [map_zero,map_zero,zero_mul] at hh
    have h₂ : (24:E) ≠ 0 := by
      simpa only [Nat.cast_ofNat] using (CharP.cast_eq_zero_iff E 2130706433 24).not.mpr (by decide)
    exact (mul_eq_zero.mp hh).resolve_left h₂
  obtain ⟨F,hF⟩ := launch (E:=E) ρ fam fit
  have hQ' : toE Q ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _
    (IsFractionRing.injective (Polynomial k) E))).mpr hQ
  exact ⟨F,hF,Or.inr ⟨toE A,toE Q,145*178344-132078,h.bounds,hQ',
    polyBox_map (altitude_iff.mp h.gh.le),by decide,h.law g.properties.deriv⟩⟩

theorem Launch.fast_first (h : Launch ρ fam F E) (hc : fam.labels.card = 250220000000000000)
    (fit : Fits fam 132078) (g : Concrete k fam jets)
    (mode : (F.totalDegree ≤ 195 ∧ Raw.index F ≤ 85) ∨ MotionData g) :
    ∃ H, Atom F H ∧ ((Raw.index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (Raw.index H)) ∨
      Edge H.totalDegree (Raw.index H)) ∧
      primary.price (Raw.index H) < (hits fam jets H).card := by
  by_contra! no
  have cap (H) (hH : Atom F H) : (locus jets fam.labels H).card ≤ price7110 (enlarged H.totalDegree (Raw.index H)) := by
    by_contra! hn
    have hl : primary.price (Raw.index H) < (hits fam jets H).card := by
      have hle : primary.price (Raw.index H) ≤ price7110 (enlarged H.totalDegree (Raw.index H)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_left ..))
      exact hle.trans_lt hn
    have hg : Excess fam jets F 1 H focusOnly := by
      refine ⟨hH,by simpa using hH.divides,?_⟩
      rw [sites_one]
      exact hl
    have hd := Reserve.one (W:=focusOnly) fam jets F rfl rfl
    have hq := fun x hx => (site_mem.mp (show x ∈ sites fam jets 1 H from hx)).1.2
    have hx := (degree_factor h.ne hH.divides).trans h.low
    have hi := (index_factor h.ne hH.divides).trans h.thin
    have hu : PolyBox k (183*178344) (toE H) :=
      polyBox_map (altitude_iff.mp ((altitude_factors _ h.ne hH.divides).trans h.head.le))
    obtain ⟨hf,ha,_⟩ := PassfocusOnly.valid.focus g hg.incidence hd.prior hq hg.positive
      (by change H.totalDegree+0≤247;omega) (by change Raw.index H+0≤106;omega)
      hu (by decide) hg.large.le
    have low := hf.low
    have he : broad.limit (Raw.index H) < H.totalDegree := by
      by_contra! hh
      have small : Raw.index H ≤ 12 := by
        by_contra! hbig
        have hu : broad.limit (Raw.index H) = 0 := by
          unfold broad Trial.limit
          rw [List.getElem?_eq_none (by simp;omega)]
          rfl
        exact hH.degree_pos.not_ge (hh.trans hu.le)
      exact (no H hH (Or.inl ⟨small,hh⟩)).not_gt hl
    by_cases hover : 65 ≤ Raw.index H
    · have htest := fastScan.sound fastReady hover hi (index_le_degree H) hx low
      have hh := hf.price_fast (tiny_supply ρ fam (fun {_} hz => fit _ hz))
        (early_supply Biv.launch_surplus ρ fam (fun {_} hz => fit _ hz))
        g hd.prior hq ha hu (by decide) htest hi
        (mode.imp_left (fun hsmall => ⟨(degree_factor h.ne hH.divides).trans hsmall.1,
          (index_factor h.ne hH.divides).trans hsmall.2⟩))
      rw [sites_one] at hh
      exact hn.not_ge hh
    by_cases hmid : 43 ≤ Raw.index H ∧ 198 ≤ H.totalDegree
    · have hh := hf.price_mid (tiny_supply ρ fam (fun {_} hz => fit _ hz))
        (early_supply Biv.launch_surplus ρ fam (fun {_} hz => fit _ hz))
        g hd.prior hq ha hu (by decide) hmid.1 (by omega) hmid.2 hx
      rw [sites_one] at hh
      exact hn.not_ge hh
    have clear : bottom7110 (Raw.index H) ≤ H.totalDegree ∧ H.totalDegree ≤ top7110 (Raw.index H) := by
      by_contra! hbad
      have hw := low_window low (by omega)
      split at hw <;> have hd := index_le_degree H
      all_goals exact (no H hH (Or.inr ⟨low,by omega,hd,he,by omega⟩)).not_gt hl
    obtain ⟨n₀,hpos,hle,Hstart⟩ := screenScan.sound screened low low hi clear.1 clear.2
    have hh := hf.price_start (tiny_supply ρ fam (fun {_} hz => fit _ hz))
      (early_supply Biv.launch_surplus ρ fam (fun {_} hz => fit _ hz))
      g hd.prior hq ha hu (by decide) hpos Hstart low
    rw [sites_one] at hh
    exact hn.not_ge (hh.le.trans hle)
  have ht := spread_fast h.ne g.jets.values cap
  have he : locus jets fam.labels F = fam.labels := filter_true_of_mem h.vanishes
  rw [he,hc] at ht
  change 250220000000000000 ≤ F.totalDegree+2360*enlarged F.totalDegree (Raw.index F)*1000000000000 at ht
  unfold enlarged at ht
  have := h.low
  have := h.thin
  omega

end Aster71.Contact
end
end UnitFourthLaunch

section UnitArc180
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}

variable {D : Polynomial k} {S : Banner.Axis k}

theorem entryGuard : limits broad (fun b u =>
    decide (Below b u (247+b) (106+u) (primary.price u))) = true := by decide +kernel

theorem entryPoint (ρ : K →+* k) (fam : Family) (fit : Fits fam 132078)
    (hc : fam.labels.card = 250220000000000000) (τ : Swell.Trace ρ fam D S) :
    ∃ f : Family, ∃ R : Form k, Source ρ f R E ∧ Fits f 132078 ∧ Swell.Trace ρ f D S ∧
      ∃ H, Excess f (fieldJet E ρ f) R 1 H primary ∧
        (Raw.index H ≤ 12 ∧ H.totalDegree ≤ broad.limit (Raw.index H)) := by
  obtain ⟨g⟩ := realized (E:=E) Biv.sources ρ fam (fun {_} hz => (fit _ hz).trans (by decide))
  obtain ⟨F,h,mode⟩ := fast_launch ρ fam fit g
  obtain ⟨H,hH,cap,large⟩ := h.fast_first hc fit g mode
  obtain ⟨sub,hs,hc'⟩ := exists_subset_card_eq (Nat.succ_le_of_lt large)
  have hi : sub ⊆ fam.labels := hs.trans (filter_subset _ _)
  have lim : sub.card ≤ 250220000000000000 := by
    rw [hc']
    have : Raw.index H ≤ 15 := cap.elim (fun h => h.1.trans (by decide)) (fun h => h.2.1)
    change 2360*Raw.index H*1000000000000+1 ≤ 250220000000000000
    omega
  obtain ⟨T,hsub,ht,ct⟩ := exists_subsuperset_card_eq hi lim (by omega)
  let f : Family := ⟨fam.r,fam.g,T,by omega,fun z hz => fam.mass z (ht hz),
    fun {_} hz => fam.degree (ht hz),fun _ hx _ hy he => fam.inj (ht hx) (ht hy) he⟩
  have fit' : Fits f 132078 := fun _ hz => (fit _ (ht hz)).trans (by decide)
  have trace : Swell.Trace ρ f D S := ⟨τ.positive,τ.tight,fun _ hz => τ.fits _ (ht hz),
    τ.sites,τ.clean,fun _ hz => τ.residue _ (ht hz)⟩
  have hf : Seed f (fieldJet E ρ f) F :=
    ⟨h.ne,h.low.trans (by decide),h.thin.trans (by decide),h.higher,
      fun _ hz => h.vanishes _ (ht hz),ct.symm⟩
  have hx : Excess f (fieldJet E ρ f) F 1 H primary := by
    refine ⟨hH,by simpa using hH.divides,?_⟩
    rw [sites_one]
    apply lt_of_lt_of_le (show primary.price (Raw.index H) < sub.card by omega)
    refine card_le_card (fun z hz => mem_filter.mpr ⟨hsub hz,?_⟩)
    exact (mem_filter.mp (hs hz)).2
  obtain ⟨R,hR,ha⟩ := new_seed (E:=E) ρ f (fun {_} hz => fit' _ hz) ct.symm
  obtain ⟨q⟩ := realized (E:=E) Biv.sources ρ f (fun {_} hz => fit' _ hz)
  obtain ⟨rich,_⟩ := (show Excess f (fieldJet E ρ f) F 1 H focusOnly from
    ⟨hx.toAtom,hx.joint,hx.large⟩).focus q hf PassfocusOnly.valid (Reserve.one _ _ _ rfl rfl)
  have src : Source ρ f R E := ⟨hR,ha,⟨q⟩⟩
  rcases cap with cap | cap
  · have safe := of_decide_eq_true (limits_sound entryGuard (rich.possible (W:=broad) hf cap.2))
    exact ⟨f,R,src,fit',trace,H,hx.return_to hR (one_dvd _) q.toSetup rich safe,cap⟩
  obtain ⟨safe,plan⟩ := edge_options cap
  have hr : Rich f (fieldJet E ρ f) R H (primary.price (Raw.index H)) :=
    ⟨(hx.return_to hR (one_dvd _) q.toSetup rich safe).toAtom,rich.full,rich.large⟩
  exfalso
  rcases plan with hc | ⟨n,he,hj,ho,hb,hc⟩
  · exact grid_reject src hr hc le_rfl fit'
  apply grid_reject src _ hc le_rfl fit'
  refine ⟨hr.toAtom,hr.full,lt_of_not_ge fun hn₀ => ?_⟩
  have hd := hr.reserve q.toSetup he hj ho.sound
  obtain ⟨G,hG⟩ := hR.retry (W:=edgeTry1212) q.toSetup hr.divides
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn₀ 247) _) hb)
  obtain ⟨hg,hk⟩ := hG.focus q hR PassedgeTry1212.valid hd
  exact hg.reject q hR (graph_sound (edge_small (hg.possible hR hk)))

end Aster71.Contact
end
end UnitArc180

section UnitPaid
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)

variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open ProximityPrize.Benchmark Koala73.Protocol
variable {fam : Family} {ρ : K →+* k} {z : K}

variable [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {δ : ℕ}

local notation "jets" => fieldJet E ρ fam

open Tests
variable {p q : ℕ}

variable {D : Polynomial k} {S : Banner.Axis k}


theorem wide_funded {b u : ℕ} (hg : wideGarden b u) : Funded b u := by
  unfold wideGarden narrow at hg
  have hl : 5 ≤ u := by omega
  have hu : u ≤ 12 := by omega
  interval_cases u
  · exact fund5 _ (by omega) (by omega)
  · exact fund6 _ (by omega) (by omega)
  · exact fund7 _ (by omega) (by omega)
  · exact fund8 _ (by omega) (by omega)
  · exact fund9 _ (by omega) (by omega)
  · exact fund10 _ (by omega) (by omega)
  · exact fund11 _ (by omega) (by omega)
  · exact fund12 _ (by omega) (by omega)

theorem settle (src : Source ρ fam R E) (fit : Fits fam 132078)
    (τ : Swell.Trace ρ fam D S)
    (h : First fam jets R H) (pick : ShortPick fam jets R H)
    (hg : wideGarden H.totalDegree (Raw.index H)) :
    ∃ G, PrimeCase fam jets R G := by
  have g : Inlet ρ fam R E := ⟨src.seed,fit,src.table⟩
  by_contra halt
  have six : ∀ {G : Form k} {n : ℕ}, Rich fam jets R G n →
      (Raw.index G=6 ∧ 2 ≤ G.totalDegree ∧ G.totalDegree ≤ 21 ∨
       Raw.index G=5 ∧ 15 ≤ G.totalDegree ∧ G.totalDegree ≤ 19) →
      (hits fam jets G).card ≤ income G.totalDegree (Raw.index G) := by
    intro G n he hcase
    by_contra! hi
    have hn : narrow G.totalDegree (Raw.index G) := by unfold narrow;omega
    obtain ⟨n₀,_,rule₀,gr₀,hp⟩ := wide_funded (Or.inl hn)
    have hh : Rich fam jets R G (income G.totalDegree (Raw.index G)) := ⟨he.toAtom,he.full,hi⟩
    refine halt ⟨G,hh,⟨Or.inl hn,by omega⟩,?_,hp.sound⟩
    intro hfive
    by_contra hm
    have heq : n₀=income G.totalDegree (Raw.index G) := rule₀.resolve_left (by omega)
    have hgr := gr₀ hfive
    rw [decide_eq_false (by omega : ¬G.totalDegree ≤ 14),heq] at hgr
    obtain ⟨q⟩ := src.table
    exact hi.not_ge (hh.graph q src.seed (graph_sound hgr) (fun h => (hm h).elim))
  obtain ⟨n,bill,rule,gr,ht⟩ := wide_funded hg
  have hr := climbRich src fit τ h.toRich pick
    (fun hx => g.early_bound40 hx) (fun hx => six hx) bill
  obtain ⟨q⟩ := src.table
  have htall : Raw.index H = 5 → 15 ≤ H.totalDegree := by
    intro hu
    by_contra! hs
    have hv := gr hu
    rw [decide_eq_true (by omega : H.totalDegree ≤ 14)] at hv
    exact hr.reject q src.seed (graph_sound hv)
  have he : n=income H.totalDegree (Raw.index H) := rule.resolve_left (by omega)
  have hm : Raw.index H = 5 → mixedLead E H := by
    intro hu
    by_contra hx
    exact hr.large.not_ge (hr.graph q src.seed (graph_sound (gr hu)) (fun he => (hx he).elim))
  rw [he] at hr
  exact halt ⟨H,hr,⟨hg,htall⟩,hm,ht.sound⟩

end Aster71.Contact
end
end UnitPaid
