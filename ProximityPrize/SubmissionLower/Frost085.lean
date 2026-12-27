-- Adapted from the Koala 71.00 proof for Koala 71.01. This file incorporates selected, revised and regrouped proofs.
import ProximityPrize.SubmissionLower.Frost084
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedSectionVars false
/- AtlasDewShift71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset Polynomial ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
theorem locator_simple {E J : Type} [Field E] (x : J → E) (s : Finset J)
    (hx : Function.Injective x) {i : J} (hi : i ∈ s) :
    ¬ (Polynomial.X-C (x i))*(Polynomial.X-C (x i)) ∣ locator x s := by
  intro hd
  have dec : locator x s = (Polynomial.X-C (x i))*locator x (s.erase i) :=
    (Finset.mul_prod_erase _ (fun j => Polynomial.X-C (x j)) hi).symm
  rw [dec,mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
  exact notMem_erase i s ((locator_eval x (s.erase i) hx i).mp (dvd_iff_isRoot.mp hd))
namespace Family
variable (f : Family) {z y : K}
theorem fits (hz : z ∈ f.labels) :
    Fit (94582+2*f.gap) (178363+2*f.gap) (f.g z*f.missLoc z) (f.missLoc z) := by
  have h := f.miss_degree hz
  refine ⟨natDegree_mul_le.trans ?_, .inr (by omega)⟩
  have := f.degree hz
  omega
theorem fits_matches (z : K) :
    Matches P1.node f.r univ (f.g z*f.missLoc z) (f.missLoc z) :=
  fun i _ => f.interpolate z i
theorem independent (hz : z ∈ f.labels) (hy : y ∈ f.labels) (hne : z ≠ y) :
    f.g z*f.missLoc z * f.missLoc y - f.missLoc z * (f.g y*f.missLoc y) ≠ 0 := by
  rw [show f.g z*f.missLoc z * f.missLoc y - f.missLoc z * (f.g y*f.missLoc y) =
    (f.g z - f.g y)*f.missLoc z*f.missLoc y by ring]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (f.distinct hz hy hne)) (f.miss_ne z))
    (f.miss_ne y)
structure Basis extends Duo P1.node f.r univ (94582+2*f.gap) where
  d : ℕ
  leftSize : a + d = (178363+f.gap)
  rightSize : b = (178363+f.gap) + d
  range : d ≤ f.gap
theorem basis : Nonempty f.Basis := by
  obtain ⟨b,hle⟩ := Duo.ordered P1.node f.r univ (94582+2*f.gap)
  obtain ⟨z,hz,y,hy,hne⟩ := f.pair
  have bound := b.bound P1.node.injective (f.fits_matches z) (f.fits hz)
    (f.fits_matches y) (f.fits hy) (f.independent hz hy hne)
  have ht := b.sum
  rw [card_univ, IRSProfile.card_index] at ht
  exact ⟨⟨b,b.b-(178363+f.gap),by omega,by omega, by omega⟩⟩
theorem one_simple_root {i : I} (hi : i ∈ f.misses z) :
    ¬ (Polynomial.X-C (P1.node i))*(Polynomial.X-C (P1.node i)) ∣ f.missLoc z := by
  exact locator_simple P1.node _ P1.node.injective hi
theorem simple_defect {i : I} (hi : i ∈ f.misses z) :
    ¬ (Polynomial.X-C (P1.node i))*(Polynomial.X-C (P1.node i)) ∣
      f.g z * f.missLoc z - C (f.r i) * f.missLoc z := by
  intro hd
  rw [← sub_mul] at hd
  have hpr := prime_X_sub_C (P1.node i)
  have hn : ¬ Polynomial.X-C (P1.node i) ∣ f.g z-C (f.r i) := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_C, sub_eq_zero]
    exact f.mem_misses.mp hi
  obtain ⟨T,hT⟩ := dvd_iff_isRoot.mpr ((f.miss_eval z i).mpr hi)
  rw [hT, mul_left_comm, mul_dvd_mul_iff_left (X_sub_C_ne_zero _)] at hd
  have hc := (hpr.dvd_or_dvd hd).resolve_left hn
  apply f.one_simple_root hi
  rw [hT]
  exact mul_dvd_mul_left _ hc
end Family
namespace Family.Basis
variable {f : Family} (b : f.Basis) {z : K}
structure Locator (z : K) where
  L : Polynomial K
  M : Polynomial K
  smallL : Small b.a (178363+2*f.gap) L
  smallM : Small b.b (178363+2*f.gap) M
  numerator : f.g z * f.missLoc z = L*b.P + M*b.R
  denominator : f.missLoc z = L*b.Q + M*b.S
theorem exists_locator (hz : z ∈ f.labels) : Nonempty (b.Locator z) := by
  obtain ⟨L,M,hL,hM,hp,hq⟩ :=
    b.solve P1.node.injective (f.fits_matches z) (f.fits hz)
  exact ⟨⟨L,M,hL,hM,hp,hq⟩⟩
namespace Locator
variable {b} (h : b.Locator z)
theorem ne : h.L ≠ 0 ∨ h.M ≠ 0 := by
  by_contra! hn
  exact f.miss_ne z (by rw [h.denominator, hn.1,hn.2,zero_mul,zero_add,zero_mul])
theorem at_miss {i : I} (hi : i ∈ f.misses z) :
    eval (P1.node i) h.L ≠ 0 ∨ eval (P1.node i) h.M ≠ 0 := by
  by_contra! hn
  have hl := dvd_iff_isRoot.mpr (show IsRoot h.L (P1.node i) from hn.1)
  have hm := dvd_iff_isRoot.mpr (show IsRoot h.M (P1.node i) from hn.2)
  have hb (P Q : Polynomial K) (hv : Matches P1.node f.r univ P Q) :
      (Polynomial.X-C (P1.node i)) ∣ P-C (f.r i)*Q := by
    rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_mul, eval_C, hv i (mem_univ _), sub_self]
  apply f.simple_defect hi
  rw [h.numerator,h.denominator, show h.L*b.P + h.M*b.R -
      C (f.r i)*(h.L*b.Q + h.M*b.S) =
      h.L*(b.P-C (f.r i)*b.Q)+h.M*(b.R-C (f.r i)*b.S) by ring]
  exact dvd_add (mul_dvd_mul hl (hb _ _ b.left)) (mul_dvd_mul hm (hb _ _ b.right))
end Locator
end Family.Basis
end Dew71
end
end

/- AtlasDewSplit71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {E : Type} [Field E] {f : Family} {z : K} {b : f.Basis}
def translate (ρ : K →+* E) (u : E) (P : Polynomial K) :=
  taylor u (P.map ρ)
variable (ρ : K →+* E) (u : E) (P Q : Polynomial K)
theorem translate_degree : (translate ρ u P).natDegree = P.natDegree := by
  rw [translate,natDegree_taylor,natDegree_map]
theorem translate_mul : translate ρ u (P*Q) = translate ρ u P * translate ρ u Q := by
  rw [translate,Polynomial.map_mul,taylor_mul]
  rfl
theorem translate_sub : translate ρ u (P-Q) = translate ρ u P - translate ρ u Q := by
  rw [translate,Polynomial.map_sub,map_sub]
  rfl
theorem translate_neg : translate ρ u (-P) = -translate ρ u P := by
  rw [translate,Polynomial.map_neg,map_neg]
  rfl
theorem translate_eval (v : K) :
    eval (ρ v-u) (translate ρ u P) = ρ (eval v P) := by
  rw [translate,taylor_apply, eval_comp,eval_add,eval_X,eval_C,sub_add_cancel,
    eval_map_apply]
namespace Family
def hitLoc (f : Family) (z : K) := locator P1.node (f.hits z)
theorem cover (f : Family) (z : K) :
    f.missLoc z * f.hitLoc z = locator P1.node univ := by
  unfold missLoc hitLoc locator misses
  rw [mul_comm]
  exact prod_mul_prod_compl _ _
namespace Basis.Locator
variable (l : b.Locator z)
theorem splitL : b.P - f.g z * b.Q = f.hitLoc z * l.M := by
  apply mul_left_cancel₀ (f.miss_ne z)
  rw [← mul_assoc,f.cover,← b.det]
  linear_combination b.P * l.denominator - b.Q * l.numerator
theorem splitR : b.R - f.g z * b.S = f.hitLoc z * (-l.L) := by
  apply mul_left_cancel₀ (f.miss_ne z)
  rw [← mul_assoc,f.cover,← b.det]
  linear_combination b.R * l.denominator - b.S * l.numerator
theorem heightM : l.M.natDegree + b.d ≤ f.gap := by
  have := b.rightSize
  rcases l.smallM with h|h
  · rw [h,natDegree_zero,zero_add]
    exact b.range
  omega
theorem heightL : l.L.natDegree ≤ f.gap + b.d := by
  have := b.leftSize
  rcases l.smallL with h|h
  · rw [h,natDegree_zero]
    omega
  omega
theorem miss_proportional {i : I} (hi : i ∈ f.misses z) :
    ∃ c : K, c ≠ 0 ∧ eval (P1.node i) l.M = c * eval (P1.node i) b.Q ∧
      -eval (P1.node i) l.L = c * eval (P1.node i) b.S := by
  let a := P1.node i
  have hid : eval a l.L * eval a b.Q + eval a l.M * eval a b.S = 0 := by
    have h := (f.miss_eval z i).mpr hi
    rw [l.denominator,eval_add,eval_mul,eval_mul] at h
    exact h
  have hne := l.at_miss hi
  rcases b.clean P1.node.injective (mem_univ i) with h|h
  · have hm : eval a l.M ≠ 0 := by
      intro h0
      rw [h0,zero_mul,add_zero] at hid
      exact hne.elim (fun h' => h' ((mul_eq_zero.mp hid).resolve_right h)) (fun h' => h' h0)
    refine ⟨eval a l.M / eval a b.Q,div_ne_zero hm h,(div_mul_cancel₀ _ h).symm,?_⟩
    rw [div_mul_eq_mul_div,eq_div_iff h]
    rw [neg_mul]
    exact (eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)).symm
  · have hl : eval a l.L ≠ 0 := by
      intro h0
      rw [h0,zero_mul,zero_add] at hid
      exact hne.elim (fun h' => h' h0) (fun h' => h' ((mul_eq_zero.mp hid).resolve_right h))
    refine ⟨-eval a l.L / eval a b.S,div_ne_zero (neg_ne_zero.mpr hl) h,?_,
      (div_mul_cancel₀ _ h).symm⟩
    rw [div_mul_eq_mul_div,eq_div_iff h,neg_mul]
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hid)
end Basis.Locator
end Family
end Dew71
end
end

/- AtlasDewTaylor71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Koala73.Protocol
open scoped Classical
variable {E : Type} [Field E] {d : Derivation ℤ E E} {ι : K →+* E} {u : E}
theorem translate_add (ι : K →+* E) (u : E) (p q : Polynomial K) :
    translate ι u (p+q) = translate ι u p + translate ι u q := by
  rw [translate,Polynomial.map_add,map_add];rfl
theorem translate_const (ι : K →+* E) (u : E) (a : K) :
    translate ι u (C a) = C (ι a) := by rw [translate,Polynomial.map_C,taylor_C]
theorem translate_variable (ι : K →+* E) (u : E) :
    translate ι u Polynomial.X = Polynomial.X+C u := by
  rw [translate,Polynomial.map_X,taylor_X]
theorem mono_next {A : Type} [Field A] (a : A) (n : ℕ) :
    monomial (n+1) a = monomial n a * Polynomial.X := by
  rw [←C_mul_X_pow_eq_monomial,pow_succ,←mul_assoc,C_mul_X_pow_eq_monomial]
theorem translated_derivative (hd : ∀ c, d (ι c) = 0) (hu : d u = 1)
    (p : Polynomial K) (i : ℕ) :
    d ((translate ι u p).coeff i) =
      (i+1:E)*(translate ι u p).coeff (i+1) := by
  induction p using Polynomial.induction_on' generalizing i with
  | add p q hp hq =>
    rw [translate_add,coeff_add,coeff_add,map_add,hp,hq,mul_add]
  | monomial n a =>
    induction n generalizing i with
    | zero =>
      rw [←C_mul_X_pow_eq_monomial,pow_zero,mul_one,translate_const]
      cases i <;> simp [hd]
    | succ n ih =>
      rw [mono_next,
        translate_mul,translate_variable,mul_add,coeff_add,coeff_add,coeff_mul_C,
        coeff_mul_C,coeff_mul_X]
      cases i with
      | zero =>
        rw [coeff_mul_X_zero,zero_add,d.leibniz,smul_eq_mul,smul_eq_mul,ih,hu]
        simp;ring
      | succ i =>
        rw [coeff_mul_X,map_add,d.leibniz,smul_eq_mul,smul_eq_mul,ih,ih,hu]
        push_cast
        ring
theorem advance (d : Derivation ℤ E E) (a z y : E) (i : ℕ)
    (hi : (i+1:E) ≠ 0) (hd : d z = (i+1:E)*y) :
    (i+1:E)⁻¹ * (a*d (a^i*z) - (i:E)*(d a)*(a^i*z)) = a^(i+1)*y := by
  rw [d.leibniz,smul_eq_mul,smul_eq_mul,d.leibniz_pow,nsmul_eq_mul,smul_eq_mul,hd]
  apply mul_left_cancel₀ hi
  rw [←mul_assoc,mul_inv_cancel₀ hi,one_mul]
  cases i with
  | zero => simp
  | succ i =>
    rw [Nat.succ_sub_one,pow_succ,pow_succ]
    ring
end Dew71
end
end

/- AtlasDewFrame71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset ProximityPrize.Benchmark Koala73.Protocol
open scoped Classical
variable {E F J : Type} [Field E] [Field F] {x w : J → E} {s : Finset J}
  {D a b n : ℕ} {P Q R S : Polynomial E}
def nodeAt (ρ : K →+* E) (u : E) (i : I) := ρ (P1.node i)-u
theorem nodeAt_inj (ρ : K →+* E) (u : E) : Function.Injective (nodeAt ρ u) :=
  fun _ _ h => P1.node.injective (ρ.injective (sub_left_inj.mp h))
def move (ρ : K →+* E) (u : E) : Polynomial K →+* Polynomial E :=
  (taylorAlgHom u).toRingHom.comp (Polynomial.mapRingHom ρ)
theorem move_line (ρ : K →+* E) (u : E) (a : K) :
    move ρ u (Polynomial.X-C a) = Polynomial.X-C (ρ a-u) := by
  have hm : ∀ P, move ρ u P = translate ρ u P := fun _ => rfl
  rw [hm,translate,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,map_sub,
    taylor_X,taylor_C,map_sub]
  ring
namespace Duo
def rebase (d : Duo x w s D) (T : Polynomial E →+* Polynomial F)
    (ρ : E →+* F) (y : J → F)
    (hdeg : ∀ U, (T U).natDegree = U.natDegree)
    (hline : ∀ i, T (Polynomial.X-C (x i)) = Polynomial.X-C (y i))
    (heval : ∀ i U, eval (y i) (T U) = ρ (eval (x i) U)) :
    Duo y (ρ ∘ w) s D where
  P := T d.P
  Q := T d.Q
  R := T d.R
  S := T d.S
  a := d.a
  b := d.b
  fitL := by
    refine ⟨by rw [hdeg];exact d.fitL.num,?_⟩
    rw [hdeg]
    exact d.fitL.den.imp_left fun h => by rw [h,map_zero]
  fitR := by
    refine ⟨by rw [hdeg];exact d.fitR.num,?_⟩
    rw [hdeg]
    exact d.fitR.den.imp_left fun h => by rw [h,map_zero]
  sum := d.sum
  det := by
    rw [←map_mul,←map_mul,←map_sub,d.det,locator,locator,map_prod]
    exact prod_congr rfl fun i _ => hline i
  left := fun i hi => by rw [heval,heval,d.left i hi,map_mul,Function.comp_apply]
  right := fun i hi => by rw [heval,heval,d.right i hi,map_mul,Function.comp_apply]
def lift (d : Duo x w s D) (ρ : E →+* F) : Duo (ρ ∘ x) (ρ ∘ w) s D :=
  d.rebase (Polynomial.mapRingHom ρ) ρ (ρ ∘ x) (fun _ => natDegree_map ρ)
    (fun i => by
      change (Polynomial.X-C (x i)).map ρ = _
      rw [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,Function.comp_apply])
    (fun i _ => eval_map_apply ρ (x i))
def shift {w : I → K} {s : Finset I} (d : Duo P1.node w s D)
    (ρ : K →+* E) (u : E) : Duo (nodeAt ρ u) (ρ ∘ w) s D :=
  d.rebase (move ρ u) ρ (nodeAt ρ u) (translate_degree ρ u)
    (fun i => move_line ρ u (P1.node i)) (fun i U => translate_eval ρ u U (P1.node i))
end Duo
theorem Fit.combine (h : Fit D a P Q) (g : Fit D b R S) (A B : Polynomial E)
    (ha : a+A.natDegree ≤ n) (hb : b+B.natDegree ≤ n) :
    Fit D n (P*A+R*B) (Q*A+S*B) := by
  simpa only [sub_neg_eq_add] using ((h.mul A).mono ha).sub ((g.mul B).mono hb).neg
theorem Matches.combine (h : Matches x w s P Q) (g : Matches x w s R S)
    (A B : Polynomial E) :
    Matches x w s (P*A+R*B) (Q*A+S*B) := by
  intro i hi
  simp only [eval_add,eval_mul,h i hi,g i hi]
  ring
variable [Fintype J] [DecidableEq J]
theorem drop_sites (hx : Function.Injective x) (h : Matches x w univ P Q)
    (hg : Fit D n P Q) (hq : Q ≠ 0) (hs : ∀ i, i ∈ s ↔ eval (x i) Q ≠ 0) :
    ∃ U V, P = locator x sᶜ * U ∧ Q = locator x sᶜ * V ∧
      Matches x w s U V ∧ Fit D (n-sᶜ.card) U V ∧ sᶜ.card ≤ n := by
  obtain ⟨V,hV⟩ := (locator_dvd x sᶜ hx (P:=Q)).mpr (fun i hi =>
    not_not.mp (mt (hs i).mpr (mem_compl.mp hi)))
  obtain ⟨U,hU⟩ := (locator_dvd x sᶜ hx (P:=P)).mpr (fun i hi => by
    rw [h i (mem_univ i),hV,eval_mul,(locator_eval x sᶜ hx i).mpr hi,zero_mul,mul_zero])
  have hne : V ≠ 0 := fun hh => hq (by rw [hV,hh,mul_zero])
  have hb := hg.den.resolve_left hq
  rw [hV,natDegree_mul (locator_ne _ _) hne,locator_degree] at hb
  refine ⟨U,V,hU,hV,?_,⟨?_,.inr (by omega)⟩,by omega⟩
  · intro i hi
    have hn : eval (x i) (locator x sᶜ) ≠ 0 := fun e =>
      (mem_compl.mp ((locator_eval x sᶜ hx i).mp e)) hi
    apply mul_left_cancel₀ hn
    rw [←eval_mul,←hU,h i (mem_univ i),hV,eval_mul,mul_left_comm]
  · by_cases hu : U = 0
    · rw [hu,natDegree_zero];omega
    have h' := hg.num
    rw [hU,natDegree_mul (locator_ne _ _) hu,locator_degree] at h'
    omega
end Dew71
end
end

/- AtlasDewResidual71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset
open scoped Classical
variable {E F J : Type} [Field E] [Field F] [Fintype J] [DecidableEq J] {x w : J → E}
  {s : Finset J} {D n t k : ℕ}
namespace Duo
variable (d : Duo x w univ D) (g : Duo x w s D) (ρ : E →+* F) (A B : Polynomial F)
def mixP : Polynomial F := d.P.map ρ*A+d.R.map ρ*B
def mixQ : Polynomial F := d.Q.map ρ*A+d.S.map ρ*B
def retained : Finset J := univ.filter fun i => eval (ρ (x i)) (d.mixQ ρ A B) ≠ 0
theorem mem_retained (i : J) : i ∈ d.retained ρ A B ↔
    eval (ρ (x i)) (d.mixQ ρ A B) ≠ 0 := by simp only [retained,mem_filter,mem_univ,true_and]
structure Residual (d : Duo x w univ D) (g : Duo x w s D) (ρ : E →+* F)
    (A B : Polynomial F) (t : ℕ) where
  L : Polynomial F
  M : Polynomial F
  capL : L.natDegree ≤ t
  capM : M.natDegree ≤ t
  num : d.mixP ρ A B = locator (ρ ∘ x) sᶜ * (L*g.P.map ρ + M*g.R.map ρ)
  den : d.mixQ ρ A B = locator (ρ ∘ x) sᶜ * (L*g.Q.map ρ + M*g.S.map ρ)
  sites : ∀ i ∈ s, eval (ρ (x i)) (d.mixQ ρ A B) ≠ 0
theorem residual (hx : Function.Injective x) (hg : g.a ≤ g.b)
    (ha : d.a+A.natDegree ≤ n) (hb : d.b+B.natDegree ≤ n)
    (hq : d.mixQ ρ A B ≠ 0) (hs : s = d.retained ρ A B) :
    ∃ t, t+g.a+sᶜ.card = n ∧ Nonempty (d.Residual g ρ A B t) := by
  have hin := ρ.injective.comp hx
  have htm : Matches (ρ ∘ x) (ρ ∘ w) univ (d.mixP ρ A B) (d.mixQ ρ A B) :=
    (d.lift ρ).left.combine (d.lift ρ).right A B
  have htf : Fit D n (d.mixP ρ A B) (d.mixQ ρ A B) :=
    (d.lift ρ).fitL.combine (d.lift ρ).fitR A B ha hb
  have hmem : ∀ i, i ∈ s ↔ eval ((ρ ∘ x) i) (d.mixQ ρ A B) ≠ 0 :=
    fun i => hs.symm ▸ d.mem_retained ρ A B i
  obtain ⟨U,V,hU,hV,hm,hf,hc⟩ := drop_sites hin htm htf hq hmem
  obtain ⟨L,M,hL,hM,hu,hv⟩ := (g.lift ρ).solve hin hm hf
  change Small g.a (n-sᶜ.card) L at hL
  change Small g.b (n-sᶜ.card) M at hM
  have hne : L ≠ 0 ∨ M ≠ 0 := by
    by_contra! hh
    apply hq
    rw [hV,hv,hh.1,hh.2,zero_mul,zero_mul,zero_add,mul_zero]
  have hc' : g.a ≤ n-sᶜ.card := hne.elim (fun h => hL.le h) (fun h => hg.trans (hM.le h))
  refine ⟨n-sᶜ.card-g.a,by omega,⟨⟨L,M,?_,?_,?_,?_,fun i hi => (hmem i).mp hi⟩⟩⟩
  · rcases hL with h|h
    · rw [h,natDegree_zero];omega
    omega
  · rcases hM with h|h
    · rw [h,natDegree_zero];omega
    omega
  · rw [hU,hu]
    rfl
  · rw [hV,hv]
    rfl
end Duo
end Dew71
end
end

/- AtlasDewConsecutive71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial
open scoped Classical
variable {E : Type} [Field E] {a b d k m n y : ℕ}
variable {V W L M R S A B : Polynomial E}
def Approx (V W : Polynomial E) (d y : ℕ) (L M : Polynomial E) : Prop :=
  (L ≠ 0 ∨ M ≠ 0) ∧ L.natDegree < y+d ∧ M.natDegree+d < y ∧
    Polynomial.X^(2*y) ∣ V*L+W*M
theorem small_power {f : Polynomial E} (hd : f.natDegree < n)
    (h : Polynomial.X^n ∣ f) : f = 0 := by
  by_contra hn
  have he := Polynomial.natDegree_le_of_dvd h hn
  rw [natDegree_X_pow] at he
  exact hd.not_ge he
theorem order_cancel_degree {f g : Polynomial E} (hg : g ≠ 0)
    (hd : g.natDegree + m ≤ n) (h : Polynomial.X^n ∣ g*f) :
    Polynomial.X^m ∣ f := by
  by_cases hf : f = 0
  · rw [hf]; exact dvd_zero _
  have h₁ : n ≤ (g*f).rootMultiplicity 0 :=
    (le_rootMultiplicity_iff (mul_ne_zero hg hf)).mpr (by simpa using h)
  rw [rootMultiplicity_mul (mul_ne_zero hg hf)] at h₁
  have h₂ : g.rootMultiplicity 0 ≤ g.natDegree := by
    have hx : (Polynomial.X : Polynomial E)^(g.rootMultiplicity 0) ∣ g := by
      simpa using ((le_rootMultiplicity_iff hg (a := 0)).mp le_rfl)
    simpa only [natDegree_X_pow] using Polynomial.natDegree_le_of_dvd hx hg
  have h₃ : m ≤ f.rootMultiplicity 0 := by omega
  simpa using (le_rootMultiplicity_iff hf).mp h₃
theorem same_ray (hv : ¬ Polynomial.X ∣ V)
    (hL : Polynomial.X^n ∣ V*L+W*M) (hR : Polynomial.X^n ∣ V*R+W*S)
    (hs : L.natDegree+S.natDegree < n) (hr : M.natDegree+R.natDegree < n) :
    L*S = M*R := by
  apply sub_eq_zero.mp
  apply small_power (lt_of_le_of_lt (natDegree_sub_le _ _)
    (max_lt (natDegree_mul_le.trans_lt hs) (natDegree_mul_le.trans_lt hr)))
  apply prime_X.pow_dvd_of_dvd_mul_left n hv
  rw [show V * (L*S-M*R) = (V*L+W*M)*S-(V*R+W*S)*M by ring]
  exact dvd_sub (dvd_mul_of_dvd_left hL _) (dvd_mul_of_dvd_left hR _)
namespace Approx
theorem nonzero (h : Approx V W d y L M)
    (hv : ¬Polynomial.X ∣ V) (hw : ¬Polynomial.X ∣ W) :
    L ≠ 0 ∧ M ≠ 0 := by
  obtain ⟨hne,hl,hm,hf⟩ := h
  constructor
  · intro h
    have hM := hne.resolve_left (not_not.mpr h)
    rw [h,mul_zero,zero_add] at hf
    exact hM (small_power (by omega : M.natDegree < 2*y)
      (prime_X.pow_dvd_of_dvd_mul_left _ hw hf))
  · intro h
    have hL := hne.resolve_right (not_not.mpr h)
    rw [h,mul_zero,add_zero] at hf
    exact hL (small_power (by omega : L.natDegree < 2*y)
      (prime_X.pow_dvd_of_dvd_mul_left _ hv hf))
theorem next_ray (h : Approx V W d y L M) (h' : Approx V W d (y+1) R S)
    (hv : ¬Polynomial.X ∣ V) : L*S=M*R := by
  obtain ⟨_,hl,hm,h₀⟩ := h
  obtain ⟨_,hr,hs,h₁⟩ := h'
  exact same_ray hv h₀ ((pow_dvd_pow _ (by omega : 2*y ≤ 2*(y+1))).trans h₁)
    (by omega) (by omega)
theorem walk (h : Approx V W d a L M) (hv : ¬Polynomial.X ∣ V) (hw : ¬Polynomial.X ∣ W)
    (hab : a ≤ b) (all : ∀ y, a ≤ y → y ≤ b → ∃ U T, Approx V W d y U T) :
    ∃ U T, Approx V W d b U T ∧ L*T=M*U := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨L,M,h,mul_comm ..⟩
  | succ k ha ih =>
    obtain ⟨U,T,hk,he⟩ := ih (fun y hy hy' => all y hy (Nat.le_succ_of_le hy'))
    obtain ⟨U',T',h'⟩ := all (k+1) (Nat.le_succ_of_le ha) le_rfl
    have hf := hk.next_ray h' hv
    refine ⟨U',T',h',?_⟩
    apply mul_left_cancel₀ (hk.nonzero hv hw).1
    linear_combination L * hf + U' * he
end Approx
theorem coprime_pair {L M : Polynomial E} (hl : L ≠ 0) (hm : M ≠ 0) :
    ∃ C A B : Polynomial E, C ≠ 0 ∧ A ≠ 0 ∧ B ≠ 0 ∧
      IsCoprime A B ∧ L=C*A ∧ M=C*B := by
  let C := GCDMonoid.gcd L M
  have hc : C ≠ 0 := gcd_ne_zero_of_right hm
  refine ⟨C,L/C,M/C,hc,left_div_gcd_ne_zero hl,right_div_gcd_ne_zero hm,
    isCoprime_div_gcd_div_gcd hm,?_,?_⟩
  · exact (EuclideanDomain.mul_div_cancel' hc (GCDMonoid.gcd_dvd_left L M)).symm
  · exact (EuclideanDomain.mul_div_cancel' hc (GCDMonoid.gcd_dvd_right L M)).symm
theorem coprime_ray (hc : IsCoprime A B) (ha : A ≠ 0) (h : A*M=B*L) :
    ∃ C : Polynomial E, L=C*A ∧ M=C*B := by
  have hd : A ∣ L := hc.dvd_of_dvd_mul_left (by rw [← h]; exact dvd_mul_right _ _)
  obtain ⟨C,hC⟩ := hd
  refine ⟨C,hC.trans (mul_comm _ _),?_⟩
  apply mul_left_cancel₀ ha
  rw [h,hC]
  ring
structure Primitive (V W : Polynomial E) (d x n : ℕ) where
  A : Polynomial E
  B : Polynomial E
  nonzeroA : A ≠ 0
  nonzeroB : B ≠ 0
  gcd : IsCoprime A B
  capA : A.natDegree ≤ x+d
  capB : B.natDegree+d ≤ x
  full : A.natDegree = x+d ∨ B.natDegree+d = x
  contact : Polynomial.X^n ∣ V*A+W*B
theorem consecutive (hv : ¬Polynomial.X ∣ V) (hw : ¬Polynomial.X ∣ W)
    (hab : a ≤ b) (all : ∀ y, a ≤ y → y ≤ b → ∃ U T, Approx V W d y U T) :
    ∃ x, d ≤ x ∧ x < a ∧ Nonempty (Primitive V W d x (b+x)) := by
  obtain ⟨L,M,h⟩ := all a le_rfl hab
  obtain ⟨R,S,hb,he⟩ := h.walk hv hw hab all
  obtain ⟨hl,hm⟩ := h.nonzero hv hw
  obtain ⟨hr,hs⟩ := hb.nonzero hv hw
  obtain ⟨C,A,B,hc,ha,hb',cop,hL,hM⟩ := coprime_pair hl hm
  have h' : A*S=B*R := by
    apply mul_left_cancel₀ hc
    rw [← mul_assoc, ← mul_assoc, ← hL, ← hM]
    exact he
  obtain ⟨C',hR,hS⟩ := coprime_ray cop ha h'
  have hc' : C' ≠ 0 := by
    intro h0
    apply hr
    rw [hR,h0,zero_mul]
  obtain ⟨_,h₁,h₂,_⟩ := h
  obtain ⟨_,h₃,h₄,h₅⟩ := hb
  rw [hL,natDegree_mul hc ha] at h₁
  rw [hM,natDegree_mul hc hb'] at h₂
  rw [hR,natDegree_mul hc' ha] at h₃
  rw [hS,natDegree_mul hc' hb'] at h₄
  let x := max (A.natDegree-d) (B.natDegree+d)
  have hx : x = max (A.natDegree-d) (B.natDegree+d) := rfl
  refine ⟨x,by omega,by omega,⟨⟨A,B,ha,hb',cop,by omega,by omega,by omega,?_⟩⟩⟩
  apply order_cancel_degree hc' (by omega : C'.natDegree+(b+x) ≤ 2*b)
  rw [show C'*(V*A+W*B) = V*R+W*S by rw [hR,hS]; ring]
  exact h₅
namespace Primitive
variable {x : ℕ} (p : Primitive V W d x n)
theorem kernel (hv : ¬Polynomial.X ∣ V) (hprec : 2*x+k ≤ n) (hk : 0 < k) :
    (L.natDegree < x+d+k ∧ M.natDegree+d < x+k ∧
      Polynomial.X^(2*x+k) ∣ V*L+W*M) ↔
    ∃ C : Polynomial E, C.natDegree < k ∧ L=C*p.A ∧ M=C*p.B := by
  have hd := p.capB
  have ha := p.capA
  have hc := (pow_dvd_pow Polynomial.X hprec).trans p.contact
  constructor
  · rintro ⟨hl,hm,hf⟩
    have ray : p.A*M = p.B*L := same_ray hv hc hf (by omega) (by omega)
    obtain ⟨C,hL,hM⟩ := coprime_ray p.gcd p.nonzeroA ray
    refine ⟨C,?_,hL,hM⟩
    by_cases hC : C = 0
    · simpa [hC] using hk
    rw [hL,natDegree_mul hC p.nonzeroA] at hl
    rw [hM,natDegree_mul hC p.nonzeroB] at hm
    have := p.full
    omega
  · rintro ⟨C,hC,rfl,rfl⟩
    refine ⟨natDegree_mul_le.trans_lt (by omega),?_,?_⟩
    · have h' : (C*p.B).natDegree ≤ C.natDegree+p.B.natDegree := natDegree_mul_le
      omega
    · rw [show V*(C*p.A)+W*(C*p.B) = C*(V*p.A+W*p.B) by ring]
      exact dvd_mul_of_dvd_right hc _
end Primitive
end Dew71
end
end

/- AtlasDewTable71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Matrix Finset
open scoped Classical
abbrev Col (a b : ℕ) := Fin a ⊕ Fin b
def index {a b : ℕ} : Col a b → ℕ := Sum.elim Fin.val Fin.val
variable {R : Type} [CommRing R] {a b m k d n x : ℕ}
def shiftRow (V W : Polynomial R) (i : ℕ) : Col a b → R :=
  Sum.elim (fun j => (V * Polynomial.X^(j:ℕ)).coeff i)
    (fun j => (W * Polynomial.X^(j:ℕ)).coeff i)
def tableau (V W : Polynomial R) (a b m : ℕ) : Matrix (Fin m) (Col a b) R :=
  Matrix.of fun i => shiftRow V W i
def square (V W : Polynomial R) (a b : ℕ) : Matrix (Col a b) (Col a b) R :=
  Matrix.of fun i => shiftRow V W (finSumFinEquiv i)
def leftPoly (v : Col a b → R) := Polynomial.ofFn a (v ∘ Sum.inl)
def rightPoly (v : Col a b → R) := Polynomial.ofFn b (v ∘ Sum.inr)
theorem row_sum (V : Polynomial R) (i : ℕ) (v : Fin a → R) :
    ∑ j : Fin a, (V * Polynomial.X^(j:ℕ)).coeff i * v j =
      (V * Polynomial.ofFn a v).coeff i := by
  rw [ofFn_eq_sum_monomial, mul_sum, finsetSum_coeff]
  apply sum_congr rfl
  intro j _
  rw [← C_mul_X_pow_eq_monomial, mul_comm (C _), ← mul_assoc, coeff_mul_C]
theorem dot_row (V W : Polynomial R) (i : ℕ) (v : Col a b → R) :
    shiftRow V W i ⬝ᵥ v = (V*leftPoly v + W*rightPoly v).coeff i := by
  rw [dotProduct, Fintype.sum_sum_type, coeff_add]
  exact congrArg₂ (· + ·) (row_sum V i (v ∘ Sum.inl)) (row_sum W i (v ∘ Sum.inr))
theorem zero_pair {v : Col a b → R} (hl : leftPoly v = 0) (hr : rightPoly v = 0) :
    v = 0 := by
  have h₁ : v ∘ Sum.inl = 0 := injective_ofFn a (hl.trans (ofFn_zero a).symm)
  have h₂ : v ∘ Sum.inr = 0 := injective_ofFn b (hr.trans (ofFn_zero b).symm)
  funext j
  cases j with
  | inl j => exact congrFun h₁ j
  | inr j => exact congrFun h₂ j
theorem tableau_kernel (V W : Polynomial R) (v : Col a b → R) :
    tableau V W a b m *ᵥ v = 0 ↔
      Polynomial.X^m ∣ V*leftPoly v + W*rightPoly v := by
  rw [ X_pow_dvd_iff]
  constructor
  · intro h j hj
    rw [← dot_row]
    exact congrFun h (⟨j,hj⟩ : Fin m)
  intro h
  funext i
  exact (dot_row _ _ i _).trans (h i i.isLt)
theorem square_kernel (V W : Polynomial R) (v : Col a b → R) :
    square V W a b *ᵥ v = 0 ↔
      Polynomial.X^(a+b) ∣ V*leftPoly v + W*rightPoly v := by
  rw [ X_pow_dvd_iff]
  constructor
  · intro h j hj
    obtain ⟨i,hi⟩ := (finSumFinEquiv (m := a) (n := b)).surjective ⟨j,hj⟩
    have hh : shiftRow V W (finSumFinEquiv i) ⬝ᵥ v = 0 := congrFun h i
    rw [dot_row,hi] at hh
    exact hh
  intro h
  funext i
  exact (dot_row _ _ (finSumFinEquiv i) _).trans (h _ (finSumFinEquiv i).isLt)
theorem shifted_product (V : Polynomial R) (v : Fin k → R) :
    (Matrix.of (fun i : Fin a => fun j : Fin k =>
      (V * Polynomial.X^(j:ℕ)).coeff i)) *ᵥ v = toFn a (V*Polynomial.ofFn k v) := by
  funext i
  exact row_sum V i v
def shifts (A B : Polynomial R) (a b k : ℕ) : Matrix (Col a b) (Fin k) R :=
  Matrix.of (Sum.elim
    (fun i j => (A*Polynomial.X^(j:ℕ)).coeff i)
    (fun i j => (B*Polynomial.X^(j:ℕ)).coeff i))
theorem read_left (A B : Polynomial R) (v : Fin k → R) (h : A.natDegree+k ≤ a) :
    leftPoly (shifts A B a b k *ᵥ v) = A*Polynomial.ofFn k v := by
  by_cases hk : k = 0
  · subst k
    have hh : v = 0 := Subsingleton.elim _ _
    simp [hh,leftPoly]
  unfold leftPoly
  change Polynomial.ofFn a ((Matrix.of fun i : Fin a => fun j : Fin k =>
    (A * Polynomial.X^(j:ℕ)).coeff i) *ᵥ v) = _
  rw [shifted_product]
  apply ofFn_comp_toFn_eq_id_of_natDegree_lt
  exact natDegree_mul_le.trans_lt (lt_of_lt_of_le
    (Nat.add_lt_add_left (ofFn_natDegree_lt (by omega) v) _) h)
theorem read_right (A B : Polynomial R) (v : Fin k → R) (h : B.natDegree+k ≤ b) :
    rightPoly (shifts A B a b k *ᵥ v) = B*Polynomial.ofFn k v := by
  by_cases hk : k = 0
  · subst k
    have hh : v = 0 := Subsingleton.elim _ _
    simp [hh,rightPoly]
  unfold rightPoly
  change Polynomial.ofFn b ((Matrix.of fun i : Fin b => fun j : Fin k =>
    (B * Polynomial.X^(j:ℕ)).coeff i) *ᵥ v) = _
  rw [shifted_product]
  apply ofFn_comp_toFn_eq_id_of_natDegree_lt
  exact natDegree_mul_le.trans_lt (lt_of_lt_of_le
    (Nat.add_lt_add_left (ofFn_natDegree_lt (by omega) v) _) h)
section
variable {E : Type} [Field E] {V W : Polynomial E} {y : ℕ}
theorem approx_of_singular (hy : d < y) (hs : (square V W (y+d) (y-d)).det = 0) :
    ∃ L M, Approx V W d y L M := by
  obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hs
  rw [square_kernel, show y+d+(y-d)=2*y by omega] at h
  refine ⟨leftPoly v,rightPoly v,?_,ofFn_natDegree_lt (by omega) _,?_,h⟩
  · by_contra! hn
    exact hv (zero_pair hn.1 hn.2)
  · have he : (rightPoly v).natDegree < y-d := ofFn_natDegree_lt (by omega) _
    omega
theorem jet_of_square_run {l u : ℕ} (hd : d < l) (h : l ≤ u)
    (hv : ¬Polynomial.X ∣ V) (hw : ¬Polynomial.X ∣ W)
    (hs : ∀ y, l ≤ y → y ≤ u → (square V W (y+d) (y-d)).det = 0) :
    ∃ x, d ≤ x ∧ x < l ∧ Nonempty (Primitive V W d x (u+x)) :=
  consecutive hv hw h (fun y hl hu =>
    approx_of_singular (hd.trans_le hl) (hs y hl hu))
end
end Dew71
end
end

/- AtlasDewStack71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 13000
noncomputable section
namespace Dew71
open Matrix Module
open scoped Classical
variable {I J U E R : Type} [Fintype I] [Fintype J] [Fintype U]
  [DecidableEq I] [DecidableEq J] [CommRing R] [Field E]
def stackDet (e : (I ⊕ J) ≃ U) (M : Matrix I U R) (N : Matrix J U R) : R :=
  ((fromRows M N).submatrix id e).det
theorem stack_factor (e : (I ⊕ J) ≃ U)
    (M : Matrix I U E) (A : Matrix U J E)
    (H : ∀ v, M *ᵥ v = 0 ↔ ∃ w, A *ᵥ w = v)
    (Hin : ∀ v, A *ᵥ v = 0 → v = 0) :
    ∃ c : E, c ≠ 0 ∧ ∀ N : Matrix J U E, stackDet e M N = c * (N*A).det := by
  have ker : LinearMap.ker M.mulVecLin = LinearMap.range A.mulVecLin := by
    ext v
    exact H v
  have surj : Function.Surjective M.mulVec := by
    change Function.Surjective M.mulVecLin
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    have hd := M.mulVecLin.finrank_range_add_finrank_ker
    have hp := A.mulVecLin.finrank_range_le
    have ht := Submodule.finrank_le (LinearMap.range M.mulVecLin)
    rw [ker,Module.finrank_pi] at hd
    rw [Module.finrank_pi] at hp ht ⊢
    have he := Fintype.card_congr e
    rw [Fintype.card_sum] at he
    omega
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp surj
  have hA : M * A = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [zero_mulVec,←mulVec_mulVec]
    exact (H _).mpr ⟨_,rfl⟩
  let T := (fromCols B A).submatrix e id
  have hT : T.det ≠ 0 := by
    intro hd
    obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have hx : fromCols B A *ᵥ v = 0 := by
      funext i
      obtain ⟨j,rfl⟩ := e.surjective i
      exact congrFun h j
    rw [fromCols_mulVec] at hx
    have h1 := congrArg (fun z => M *ᵥ z) hx
    change M *ᵥ (_ + _) = M *ᵥ 0 at h1
    rw [mulVec_add, mulVec_mulVec, mulVec_mulVec, hA, hB, one_mulVec,
      zero_mulVec, add_zero, mulVec_zero] at h1
    rw [h1,mulVec_zero,zero_add] at hx
    have h2 := Hin _ hx
    apply hv
    funext i
    cases i with
    | inl i => exact congrFun h1 i
    | inr j => exact congrFun h2 j
  refine ⟨T.det⁻¹,inv_ne_zero hT,fun N => ?_⟩
  apply mul_left_cancel₀ hT
  rw [← mul_assoc, mul_inv_cancel₀ hT, one_mul]
  rw [mul_comm,stackDet,← Matrix.det_mul]
  unfold T
  rw [submatrix_mul_equiv,submatrix_id_id,fromRows_mul_fromCols,hB,hA,
    det_fromBlocks_zero₁₂,det_one,one_mul]
end Dew71
end
end

/- AtlasDewRect71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Matrix
open scoped Classical
variable {E : Type} [Field E] {V W : Polynomial E} {x d a b m k n : ℕ}
theorem same_pair {v w : Col a b → E} (l : leftPoly v = leftPoly w)
    (r : rightPoly v = rightPoly w) : v = w := by
  have hl : v ∘ Sum.inl = w ∘ Sum.inl := injective_ofFn a l
  have hr : v ∘ Sum.inr = w ∘ Sum.inr := injective_ofFn b r
  funext j
  cases j with
  | inl j => exact congrFun hl j
  | inr j => exact congrFun hr j
namespace Primitive
variable (p : Primitive V W d x n)
theorem shift_injective (ha : a=x+d+k) (v : Fin k → E)
    (h : shifts p.A p.B a b k *ᵥ v = 0) : v = 0 := by
  have h' : p.A * ofFn k v = 0 := by
    rw [← read_left (b := b) p.A p.B v
      (show p.A.natDegree+k ≤ a from by have := p.capA; omega),h]
    exact ofFn_zero _
  exact injective_ofFn _ ((mul_eq_zero.mp h').resolve_left p.nonzeroA |>.trans
    (ofFn_zero _).symm)
theorem rectangular (hv : ¬Polynomial.X ∣ V) (ha : a=x+d+k) (hb : b+d=x+k)
    (hm : m=2*x+k) (hp : m ≤ n) (hk : 0 < k) (v : Col a b → E) :
    tableau V W a b m *ᵥ v = 0 ↔ ∃ w, shifts p.A p.B a b k *ᵥ w = v := by
  have hd := p.capB
  have hl : p.A.natDegree+k ≤ a := by have := p.capA; omega
  have hr : p.B.natDegree+k ≤ b := by omega
  rw [tableau_kernel,hm]
  have H := p.kernel (L := leftPoly v) (M := rightPoly v) hv (by omega) hk
  constructor
  · intro h
    have h₁ : (leftPoly v).natDegree < a := ofFn_natDegree_lt (by omega) _
    have h₂ : (rightPoly v).natDegree < b := ofFn_natDegree_lt (by omega) _
    obtain ⟨C,hc,hA,hB⟩ := H.mp ⟨by omega,by omega,h⟩
    refine ⟨toFn k C, same_pair ?_ ?_⟩
    · rw [read_left _ _ _ hl, ofFn_comp_toFn_eq_id_of_natDegree_lt hc, hA,mul_comm]
    · rw [read_right _ _ _ hr, ofFn_comp_toFn_eq_id_of_natDegree_lt hc, hB,mul_comm]
  rintro ⟨w,hw⟩
  refine (H.mpr ⟨ofFn k w,ofFn_natDegree_lt hk _,?_,?_⟩).2.2
  · rw [← hw, read_left _ _ _ hl,mul_comm]
  · rw [← hw, read_right _ _ _ hr,mul_comm]
theorem multiplier (hv : ¬Polynomial.X ∣ V) (ha : a=x+d+k) (hb : b+d=x+k)
    (hm : m=2*x+k) (hp : m ≤ n) (hk : 0 < k) (e : (Fin m ⊕ Fin k) ≃ Col a b) :
    ∃ c : E, c ≠ 0 ∧ ∀ N : Matrix (Fin k) (Col a b) E,
      stackDet e (tableau V W a b m) N = c * (N*shifts p.A p.B a b k).det :=
  stack_factor e _ _ (p.rectangular hv ha hb hm hp hk) (p.shift_injective ha)
end Primitive
end Dew71
end
end

/- AtlasDewDen71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Finset
open scoped Classical
variable {E F J : Type} [Field E] [Field F] [Fintype J] [DecidableEq J]
  {x w : J → E} {D n t d k : ℕ} {ρ : E →+* F}
  {V W A B : Polynomial F}
namespace Duo
variable (g : Duo x w univ D)
theorem unit_at_zero (hx : ∀ i, x i ≠ 0) :
    eval 0 g.P*eval 0 g.S-eval 0 g.Q*eval 0 g.R ≠ 0 := by
  rw [←eval_mul,←eval_mul,←eval_sub,g.det,locator,eval_prod]
  exact prod_ne_zero_iff.mpr fun i _ => by
    rw [eval_sub,eval_X,eval_C,zero_sub]
    exact neg_ne_zero.mpr (hx _)
theorem mix_independent (hx : ∀ i, x i ≠ 0)
    (hp : eval 0 (g.mixP ρ A B) = 0) (hq : eval 0 (g.mixQ ρ A B) = 0) :
    eval 0 A = 0 ∧ eval 0 B = 0 := by
  let D := g.lift ρ
  have hh := D.unit_at_zero (fun i => (map_ne_zero_iff ρ ρ.injective).mpr (hx i))
  change eval 0 (D.P*A+D.R*B) = 0 at hp
  change eval 0 (D.Q*A+D.S*B) = 0 at hq
  rw [eval_add,eval_mul,eval_mul] at hp hq
  constructor
  · apply mul_left_cancel₀ hh
    rw [mul_zero]
    linear_combination eval 0 D.S * hp - eval 0 D.R * hq
  · apply mul_left_cancel₀ hh
    rw [mul_zero]
    linear_combination eval 0 D.P * hq - eval 0 D.Q * hp
theorem mix_degree (ρ : E →+* F) (A B : Polynomial F)
    (ha : g.a+A.natDegree ≤ n) (hb : g.b+B.natDegree ≤ n)
    (hq : g.mixQ ρ A B ≠ 0) :
    (g.mixQ ρ A B).natDegree + D ≤ n := by
  have H : Fit D n (g.mixP ρ A B) (g.mixQ ρ A B) :=
    (g.lift ρ).fitL.combine (g.lift ρ).fitR A B ha hb
  exact H.den.resolve_left hq
theorem active (hx : Function.Injective x)
    (ha : g.a+A.natDegree ≤ n) (hb : g.b+B.natDegree ≤ n)
    (hq : g.mixQ ρ A B ≠ 0) (hn : n < Fintype.card J + D) :
    (g.retained ρ A B).Nonempty := by
  by_contra hempty
  have hall (i : J) (_ : i ∈ (univ : Finset J)) : eval ((ρ ∘ x) i) (g.mixQ ρ A B) = 0 :=
    not_not.mp fun h => hempty ⟨i,(g.mem_retained _ _ _ _).mpr h⟩
  have hh := Polynomial.card_le_natDegree_of_injOn_of_eval_eq_zero hq
    (ρ.injective.comp hx).injOn hall
  rw [card_univ] at hh
  have := g.mix_degree _ _ _ ha hb hq
  omega
end Duo
theorem Primitive.mix_nonzero (p : Primitive V W d t n) (g : Duo x w univ D)
    (ρ : E →+* F) (u : F) (hx : ∀ i, x i ≠ 0) (hn : 0 < n)
    (hv : eval 0 V = eval 0 (g.P.map ρ) - u*eval 0 (g.Q.map ρ))
    (hw : eval 0 W = eval 0 (g.R.map ρ) - u*eval 0 (g.S.map ρ)) :
    g.mixQ ρ p.A p.B ≠ 0 := by
  have hc : eval 0 (V*p.A+W*p.B) = 0 := by
    obtain ⟨G,hG⟩ := p.contact
    rw [hG,eval_mul,eval_pow,eval_X,zero_pow hn.ne',zero_mul]
  rw [eval_add,eval_mul,eval_mul,hv,hw] at hc
  intro h
  have hq : eval 0 (g.mixQ ρ p.A p.B) = 0 := by rw [h,eval_zero]
  have hp : eval 0 (g.mixP ρ p.A p.B) = 0 := by
    unfold Duo.mixQ at hq
    unfold Duo.mixP
    rw [eval_add,eval_mul,eval_mul] at hq ⊢
    linear_combination hc + u*hq
  obtain ⟨hA,hB⟩ := g.mix_independent hx hp hq
  obtain ⟨L,M,hLM⟩ := p.gcd
  have he := congrArg (eval (0:F)) hLM
  rw [eval_add,eval_mul,eval_mul,hA,hB,mul_zero,mul_zero,zero_add,eval_one] at he
  exact zero_ne_one he
end Dew71
end
end

/- AtlasDewPrice71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Finset
open scoped Classical
variable {x d m a b k e : ℕ}
def ladder (m : ℕ) := ∑ i : Fin m, i.val
def baseWeight (a b : ℕ) := ∑ j : Col a b, index j
def tailWeight (e k : ℕ) := k*e+ladder k
def tariff (d x k e : ℕ) := x*x-d*d+k*e
theorem ladder_eq (m : ℕ) : 2*ladder m + m = m*m := by
  rw [ladder,Fin.sum_univ_eq_sum_range (fun i => i),mul_comm,sum_range_id_mul_two]
  cases m <;> simp only [Nat.succ_sub_one,Nat.zero_sub] <;> ring
theorem base_eq (a b : ℕ) : baseWeight a b = ladder a+ladder b := by
  rw [baseWeight,Fintype.sum_sum_type]
  rfl
theorem sum_lower (s : Finset ℕ) :
    s.card*s.card ≤ 2*(∑ i ∈ s, i)+s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s h ih =>
    have hn : i ∉ s := fun hi => (h _ hi).false
    have hs : s ⊆ range i := fun j hj => mem_range.mpr (h j hj)
    have hc : s.card ≤ i := by simpa using card_le_card hs
    rw [card_insert_of_notMem hn,sum_insert hn]
    nlinarith only [hc,ih]
theorem tail_le (f : Fin k → Fin (e+k)) (hf : Function.Injective f) :
    (∑ i, (f i).val) ≤ tailWeight e k := by
  let g := fun i => e+k-1-(f i).val
  have hg : Function.Injective g := by
    intro i j h
    apply hf
    apply Fin.ext
    unfold g at h
    have := (f i).isLt
    have := (f j).isLt
    omega
  have hlo := sum_lower (univ.image g)
  rw [card_image_of_injective _ hg,card_univ,Fintype.card_fin,sum_image hg.injOn] at hlo
  have ht : (∑ i, (f i).val)+(∑ i, g i)+k = k*(e+k) := by
    have ht : (∑ i, ((f i).val+g i+1)) = ∑ _ : Fin k, (e+k) := by
      exact sum_congr rfl fun i _ => by unfold g; have := (f i).isLt; omega
    simpa [sum_add_distrib] using ht
  unfold tailWeight
  nlinarith only [hlo,ht,ladder_eq k]
theorem price_identity (ha : a=x+d+k) (hb : b+d=x+k)
    (hm : m=2*x+k) (hd : d ≤ x) (e : ℕ) :
    ladder m + tailWeight e k = baseWeight a b + tariff d x k e := by
  rw [base_eq,tailWeight,tariff]
  have hx : x*x-d*d+d*d=x*x := Nat.sub_add_cancel (Nat.mul_le_mul hd hd)
  have ha₂ := congrArg (fun i : ℕ => i*i) ha
  have hm₂ := congrArg (fun i : ℕ => i*i) hm
  have hb' : b*b + 2*d*(x+k) = (x+k)*(x+k)+d*d := by
    rw [←hb]
    ring
  nlinarith only [hx,ha,hb,hm,ha₂,hm₂,hb',ladder_eq a,ladder_eq b,
    ladder_eq m,ladder_eq k]
theorem square_identity (hd : d ≤ x) :
    ladder (x+d+(x-d)) = baseWeight (x+d) (x-d) + (x*x-d*d) := by
  have h := price_identity (a:=x+d) (b:=x-d) (k:=0) (m:=x+d+(x-d))
    (by omega) (by omega) (by omega) hd 0
  simpa [tailWeight,tariff,show ladder 0 = 0 by simp [ladder]] using h
end Dew71
end
end

/- AtlasDewWeight71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Matrix Polynomial Finset Koala73.Geometry
open scoped Classical
variable {E σ I : Type} [Field E] [Fintype I] [DecidableEq I] {w : σ → ℕ}
  {c s n d x a b r q i j : ℕ}
def Priced (w : σ → ℕ) (c s i j : ℕ) (p : MvPolynomial σ E) : Prop :=
  p ≠ 0 → j ≤ i ∧ WeightCap w ((i-j)*c+s) p
theorem price_det {M : Matrix I I (MvPolynomial σ E)} (u v h : I → ℕ)
    (hh : ∀ i j, Priced w c (h i) (u i) (v j) (M i j))
    (hu : (∑ i,u i) ≤ r + ∑ i,v i) (ht : (∑ i,h i) ≤ q) :
    WeightCap w (r*c+q) M.det := by
  rw [det_apply']
  refine WeightCap.sum fun π _ => ?_
  rw [←map_intCast (MvPolynomial.C (σ:=σ) (R:=E))]
  refine WeightCap.scal ?_ _
  by_cases he : ∏ i, M (π i) i = 0
  · rw [he]
    exact WeightCap.zero
  have hc (i : I) := hh (π i) i (prod_ne_zero_iff.mp he i (mem_univ i))
  apply (WeightCap.prod (fun i _ => (hc i).2)).mono
  rw [sum_add_distrib,←sum_mul,Equiv.sum_comp π h]
  refine Nat.add_le_add (Nat.mul_le_mul_right c ?_) ht
  have hu' : (∑ i,(u (π i)-v i))+(∑ i,v i) ≤ r + ∑ i,v i := by
    rw [←sum_add_distrib]
    simp_rw [fun i => Nat.sub_add_cancel (hc i).1]
    rwa [Equiv.sum_comp π u]
  omega
structure Budget (w : σ → ℕ) (c s n : ℕ) (V W : Polynomial (MvPolynomial σ E)) : Prop where
  left : ∀ i < n, WeightCap w (i*c+s) (V.coeff i)
  right : ∀ i < n, WeightCap w (i*c+s) (W.coeff i)
variable {V W : Polynomial (MvPolynomial σ E)}
theorem price_shift (h : ∀ i < n, WeightCap w (i*c+s) (V.coeff i)) (hi : i < n) :
    Priced w c s i j ((V*Polynomial.X^j).coeff i) := by
  rw [coeff_mul_X_pow']
  split_ifs with hj
  · exact fun _ => ⟨hj,h _ (by omega)⟩
  exact fun hn => (hn rfl).elim
theorem Budget.row (h : Budget w c s n V W) (hi : i < n) (j : Col a b) :
    Priced w c s i (index j) (shiftRow V W i j) := by
  cases j with
  | inl j => exact price_shift h.left hi
  | inr j => exact price_shift h.right hi
theorem Budget.square (h : Budget w c s n V W) (hd : d ≤ x) (hn : 2*x ≤ n) :
    WeightCap w ((x*x-d*d)*c+2*x*s) (Dew71.square V W (x+d) (x-d)).det := by
  refine price_det (fun i => (finSumFinEquiv i).val) index (fun _ => s)
    (fun i j => h.row ((finSumFinEquiv i).isLt.trans_le (by omega)) j) ?_ ?_
  · rw [Equiv.sum_comp finSumFinEquiv Fin.val]
    exact le_of_eq ((square_identity hd).trans (add_comm _ _))
  · rw [sum_const,card_univ,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
      smul_eq_mul,show x+d+(x-d)=2*x by omega]
end Dew71
end
end

/- AtlasDewPanel71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Matrix Finset
open scoped Classical
variable {R E : Type} [CommRing R] [Field E] {m n a b k : ℕ}
  {φ : R →+* E} {D : R} {V W : Polynomial R} {P Q : Polynomial E}
structure Presents (φ : R →+* E) (D : R) (V W : Polynomial R)
    (P Q : Polynomial E) (m : ℕ) : Prop where
  unit : φ D ≠ 0
  left : ∀ i < m, φ (V.coeff i) = (φ D)^i * P.coeff i
  right : ∀ i < m, φ (W.coeff i) = (φ D)^i * Q.coeff i
def panel (D : R) (V W : Polynomial R) (a b m : ℕ) :
    Matrix (Fin m) (Col a b) R :=
  Matrix.of fun i j => D^index j * shiftRow V W i j
def weighed (D : R) (V W : Polynomial R) (a b : ℕ) :
    Matrix (Col a b) (Col a b) R :=
  Matrix.of fun i j => D^index j * square V W a b i j
theorem det_weighed :
    (weighed D V W a b).det =
      (∏ j : Col a b, D^index j) * (square V W a b).det :=
  Matrix.det_mul_row _ _
theorem short_shift (h : ∀ i < m, φ (V.coeff i) = (φ D)^i * P.coeff i)
    {i : ℕ} (hi : i < m) (j : ℕ) :
    φ (D^j * (V * Polynomial.X^j).coeff i) =
      (φ D)^i * (P * Polynomial.X^j).coeff i := by
  rw [coeff_mul_X_pow', coeff_mul_X_pow',map_mul,map_pow]
  by_cases hh : j ≤ i
  · rw [ite_eq_left hh,ite_eq_left hh,h _ (by omega),← mul_assoc,← pow_add,Nat.add_sub_of_le hh]
  rw [ite_eq_right hh,ite_eq_right hh,map_zero,mul_zero,mul_zero]
namespace Presents
variable (h : Presents φ D V W P Q n)
include h in
theorem row {i : ℕ} (hi : i < n) (j : Col a b) :
    φ (D^index j * shiftRow V W i j) = (φ D)^i * shiftRow P Q i j := by
  cases j with
  | inl j => exact short_shift h.left hi j
  | inr j => exact short_shift h.right hi j
include h in
theorem square_det (hn : a+b ≤ n) :
    φ (∏ j : Col a b, D^index j) * φ (square V W a b).det =
      (∏ i : Col a b, (φ D)^(finSumFinEquiv i).val) * (square P Q a b).det := by
  rw [← map_mul, ← det_weighed, RingHom.map_det,← det_mul_column]
  congr 1
  ext i j
  exact h.row ((finSumFinEquiv i).isLt.trans_le hn) j
include h in
theorem square_zero (hn : a+b ≤ n) :
    φ (square V W a b).det = 0 ↔ (square P Q a b).det = 0 := by
  have hd₁ : φ (∏ j : Col a b, D^index j) ≠ 0 := by
    rw [map_prod]
    exact prod_ne_zero_iff.mpr fun i _ => by rw [map_pow]; exact pow_ne_zero _ h.unit
  have hd₂ : (∏ i : Col a b, (φ D)^(finSumFinEquiv i).val) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ h.unit
  have hc := congrArg (· = 0) (h.square_det hn)
  simpa only [mul_eq_zero,hd₁,hd₂,false_or] using Iff.of_eq hc
include h in
theorem stack_det (hn : m ≤ n) (e : (Fin m ⊕ Fin k) ≃ Col a b)
    (N : Matrix (Fin k) (Col a b) R) :
    φ (stackDet e (panel D V W a b m) N) =
      (∏ i : Fin m, (φ D)^i.val) * stackDet e (tableau P Q a b m) (N.map φ) := by
  let v : Fin m ⊕ Fin k → E := Sum.elim (fun i => (φ D)^i.val) (fun _ => 1)
  have hp : (∏ i : Fin m, (φ D)^i.val) = ∏ i, v i := by
    simp [Fintype.prod_sum_type,v]
  rw [hp,stackDet,stackDet, RingHom.map_det, ← det_mul_column]
  congr 1
  ext i j
  cases i with
  | inl i => exact h.row (i.isLt.trans_le hn) (e j)
  | inr i =>
    change φ (N i (e j)) = 1 * φ (N i (e j))
    simp
end Presents
end Dew71
end
end

/- AtlasDewLaplace71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Matrix Finset
open scoped Classical
variable {R I J U V : Type} [CommRing R] [Fintype I] [Fintype J] [Fintype V]
  [DecidableEq I] [DecidableEq J]
theorem stack_transpose (e : (I ⊕ J) ≃ U) (M : Matrix I U R) (N : Matrix J U R) :
    stackDet e M N = ((fromRows M N).submatrix id e).transpose.det :=
  (det_transpose _).symm
theorem stack_sum (e : (I ⊕ J) ≃ U) (M : Matrix I U R)
    (B : Matrix J V R) (A : Matrix V U R) :
    stackDet e M (B*A) =
      ∑ f : J → V, (∏ i, B i (f i)) * stackDet e M (A.submatrix f id) := by
  simp only [stack_transpose,det_apply',transpose_apply,submatrix_apply,id_eq,
    Fintype.prod_sum_type,fromRows_apply_inl,fromRows_apply_inr,Matrix.mul_apply]
  simp_rw [prod_univ_sum (fun _ : J => (univ : Finset V)) (fun j v => B j v * A v _),
    Fintype.piFinset_univ,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  refine sum_congr rfl fun π _ => ?_
  rw [prod_mul_distrib]
  ring
omit [Fintype V] in
theorem stack_repeat (e : (I ⊕ J) ≃ U) (M : Matrix I U R)
    (A : Matrix V U R) {f : J → V} (h : ¬Function.Injective f) :
    stackDet e M (A.submatrix f id) = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,he,hij⟩ := h
  have hne : (Sum.inr i : I ⊕ J) ≠ Sum.inr j := fun hh => hij (Sum.inr.inj hh)
  unfold stackDet
  apply Matrix.det_zero_of_row_eq hne
  funext l
  simp only [submatrix_apply,id_eq,fromRows_apply_inr,he]
end Dew71
end
end

/- AtlasDewTail71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Matrix Finset
open scoped Classical
variable {E : Type} [Field E] {m n a b k : ℕ}
def pairColumns (U V : Polynomial E) {a b : ℕ} : Col a b → Polynomial E :=
  Sum.elim (fun j => U * Polynomial.X^(j:ℕ)) (fun j => V * Polynomial.X^(j:ℕ))
def completion (U V : Polynomial E) (L : Fin k → Polynomial E →ₗ[E] E) (a b : ℕ) :
    Matrix (Fin k) (Col a b) E :=
  Matrix.of fun i j => L i (pairColumns U V j)
def jetRow (c : E) (i : ℕ) : Polynomial E →ₗ[E] E :=
  lcoeff E i ∘ₗ taylor c
def jetBlock (P : Polynomial E) (c : E) (k : ℕ) : Matrix (Fin k) (Fin k) E :=
  Matrix.of fun i j => (taylor c (P * Polynomial.X^(j:ℕ))).coeff i
theorem block_det (P : Polynomial E) (c : E) (k : ℕ) :
    (jetBlock P c k).det = (eval c P)^k := by
  let L := Matrix.of fun i j : Fin k => (taylor c P * Polynomial.X^(j:ℕ)).coeff i
  let U := Matrix.of fun i j : Fin k => (taylor c (Polynomial.X^(j:ℕ) : Polynomial E)).coeff i
  have hL : L.IsLowerTriangular := by
    intro i j h
    change i.val < j.val at h
    rw [show L i j = _ from Matrix.of_apply _ _ _,coeff_mul_X_pow',ite_eq_right (by omega)]
  have hU : U.IsUpperTriangular := by
    intro i j h
    change j.val < i.val at h
    exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_taylor,natDegree_X_pow]; exact h)
  have mU (i : Fin k) : U i i = 1 := by
    have h := coeff_taylor_natDegree c (Polynomial.X^(i:ℕ) : Polynomial E)
    rw [natDegree_X_pow,leadingCoeff_X_pow] at h
    exact h
  have mL (i : Fin k) : L i i = eval c P := by
    dsimp only [L,Matrix.of_apply]
    rw [coeff_mul_X_pow',ite_eq_left le_rfl, Nat.sub_self,taylor_coeff_zero]
  have h : jetBlock P c k = L*U := by
    ext i j
    rw [Matrix.mul_apply,jetBlock,Matrix.of_apply,taylor_mul]
    change _ = ∑ r : Fin k, (taylor c P * Polynomial.X^(r:ℕ)).coeff i *
      toFn k (taylor c (Polynomial.X^(j:ℕ) : Polynomial E)) r
    rw [row_sum,ofFn_comp_toFn_eq_id_of_natDegree_lt
      (by rw [natDegree_taylor,natDegree_X_pow]; exact j.isLt)]
  rw [h,det_mul,det_of_isLowerTriangular L hL,det_of_isUpperTriangular hU]
  simp [mL,mU]
theorem functional_sum (L : Polynomial E →ₗ[E] E) (P : Polynomial E) (v : Fin a → E) :
    ∑ j : Fin a, L (P * Polynomial.X^(j:ℕ)) * v j =
      L (P * Polynomial.ofFn a v) := by
  rw [ofFn_eq_sum_monomial,mul_sum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← smul_eq_C_mul, map_smul, smul_eq_mul,mul_comm]
theorem functional_pair (L : Polynomial E →ₗ[E] E) (U V : Polynomial E)
    (v : Col a b → E) :
    (fun j => L (pairColumns U V j)) ⬝ᵥ v = L (U * leftPoly v + V * rightPoly v) := by
  rw [dotProduct,Fintype.sum_sum_type,map_add]
  exact congrArg₂ (· + ·) (functional_sum L U (v ∘ Sum.inl)) (functional_sum L V (v ∘ Sum.inr))
theorem completion_mul (A B U V : Polynomial E) (L : Fin k → Polynomial E →ₗ[E] E)
    (ha : A.natDegree+k ≤ a) (hb : B.natDegree+k ≤ b) (i j : Fin k) :
    (completion U V L a b * shifts A B a b k) i j =
      L i ((U*A+V*B)*Polynomial.X^(j:ℕ)) := by
  let v := (shifts A B a b k).col j
  have hA : leftPoly v = A*Polynomial.X^(j:ℕ) := by
    change ofFn a (toFn a (A*Polynomial.X^(j:ℕ))) = _
    apply ofFn_comp_toFn_eq_id_of_natDegree_lt
    exact natDegree_mul_le.trans_lt (by rw [natDegree_X_pow];omega)
  have hB : rightPoly v = B*Polynomial.X^(j:ℕ) := by
    change ofFn b (toFn b (B*Polynomial.X^(j:ℕ))) = _
    apply ofFn_comp_toFn_eq_id_of_natDegree_lt
    exact natDegree_mul_le.trans_lt (by rw [natDegree_X_pow];omega)
  change (fun j => L i (pairColumns U V j)) ⬝ᵥ v = _
  rw [functional_pair,hA,hB,add_mul,mul_assoc,mul_assoc V]
theorem jet_completion (A B U V : Polynomial E) (c : E)
    (ha : A.natDegree+k ≤ a) (hb : B.natDegree+k ≤ b) :
    (completion U V (fun i : Fin k => jetRow c i) a b * shifts A B a b k).det =
      (eval c (U*A+V*B))^k := by
  rw [←block_det]
  congr 1
  ext i j
  exact completion_mul A B U V _ ha hb i j
end Dew71
end
end

/- AtlasDewDefect71 -/
section
set_option maxHeartbeats 1250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Dew71
open Polynomial Matrix Finset Koala73.Geometry
open scoped Classical
variable {E σ I J U V : Type} [Field E] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype U] [Fintype V]
  {d m : ℕ} {a : σ → E}
local notation "R" => MvPolynomial σ E
theorem rank_defect {M : Matrix I I R} (P : U → I → E) (Q : U → I → E)
    (h : ∀ i j, MvPolynomial.eval a (M i j) = ∑ l, P l i * Q l j)
    (he : Fintype.card U + m ≤ Fintype.card I) :
    M.det ∈ thick a m := by
  let v := (Fintype.equivFin I).symm
  let u := (Fintype.equivFin U).symm
  rw [←det_submatrix_equiv_self v M]
  refine Koala73.Window.defect (fun l i => P (u l) (v i))
    (fun l j => Q (u l) (v j)) (fun i j => ?_) he
  rw [submatrix_apply,h]
  exact (Equiv.sum_comp u (fun l => P l (v i) * Q l (v j))).symm
theorem coefficient_identity (L : Polynomial E →ₗ[E] E) {P : Polynomial E}
    (h : P.natDegree < d) :
    L P = ∑ i : Fin d, L (Polynomial.X^(i:ℕ)) * P.coeff i := by
  conv => lhs; rw [← ofFn_comp_toFn_eq_id_of_natDegree_lt h,ofFn_eq_sum_monomial]
  rw [map_sum]
  apply sum_congr rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, smul_eq_mul,mul_comm]
  rfl
theorem row_defect {M : Matrix I I R} (L : I → Polynomial E →ₗ[E] E) (P : I → Polynomial E)
    (h : ∀ i j, MvPolynomial.eval a (M i j) = L i (P j))
    (hp : ∀ j, (P j).natDegree < d) (he : d+m ≤ Fintype.card I) :
    M.det ∈ thick a m := by
  refine rank_defect (fun (l : Fin d) i => L i (Polynomial.X^(l:ℕ)))
    (fun l j => (P j).coeff l) (fun i j => ?_) (by rwa [Fintype.card_fin])
  rw [h]
  exact coefficient_identity _ (hp _)
theorem stack_defect (e : (I ⊕ J) ≃ V) {M : Matrix I V R} (N : Matrix J V R)
    (L : I → Polynomial E →ₗ[E] E) (P : V → Polynomial E)
    (h : ∀ i j, MvPolynomial.eval a (M i j) = L i (P j))
    (hp : ∀ j, (P j).natDegree < d) (he : d+m ≤ Fintype.card I) :
    stackDet e M N ∈ thick a m := by
  let A : Fin d ⊕ J → I ⊕ J → E := Sum.elim
    (fun l => Sum.elim (fun i => L i (Polynomial.X^(l:ℕ))) (fun _ => 0))
    (fun l => Sum.elim (fun _ => 0) (fun j => if l=j then 1 else 0))
  let B : Fin d ⊕ J → I ⊕ J → E := Sum.elim (fun l j => (P (e j)).coeff l)
    (fun i j => MvPolynomial.eval a (N i (e j)))
  refine rank_defect A B (fun i j => ?_) (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)
  cases i with
  | inl i =>
    change MvPolynomial.eval a (M i (e j)) = _
    rw [h,Fintype.sum_sum_type]
    simp only [A,B,Sum.elim_inl,Sum.elim_inr,zero_mul,sum_const_zero,add_zero]
    exact coefficient_identity _ (hp _)
  | inr i =>
    change MvPolynomial.eval a (N i (e j)) = _
    simp [A,B,Fintype.sum_sum_type,ite_mul]
theorem stack_full_defect (e : (I ⊕ J) ≃ V) {M : Matrix I V R} {N : Matrix J V R}
    (L : I → Polynomial E →ₗ[E] E) (W : J → Polynomial E →ₗ[E] E) (P : V → Polynomial E)
    (h : ∀ i j, MvPolynomial.eval a (M i j) = L i (P j))
    (hw : ∀ i j, MvPolynomial.eval a (N i j) = W i (P j))
    (hp : ∀ j, (P j).natDegree < d) (he : d+m ≤ Fintype.card I+Fintype.card J) :
    stackDet e M N ∈ thick a m := by
  refine row_defect (Sum.elim L W) (P ∘ e) (fun i j => ?_) (fun j => hp _)
    (by rwa [Fintype.card_sum])
  cases i with
  | inl i => exact h i _
  | inr i => exact hw i _
end Dew71
end
end
