-- ArcHeight
import ProximityPrize.SubmissionLower.FS16Bentcrop6_14
set_option linter.all false
set_option Elab.async false
section
set_option autoImplicit false
set_option linter.unusedSectionVars false

/- AsterShift71 -/
section
/-! Fixing the basis and its true locator multipliers in a scalar family. -/

set_option maxHeartbeats 1100000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FS16Aster71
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
    Fit 132062 215891 (f.g z*f.missLoc z) (f.missLoc z) := by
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

structure Basis extends Duo P1.node f.r univ 132062 where
  d : ℕ
  leftSize : a + d = 197103
  rightSize : b = 197103 + d
  range : d ≤ 18788

theorem basis : Nonempty f.Basis := by
  obtain ⟨b,hle⟩ := Duo.ordered P1.node f.r univ 132062
  obtain ⟨z,hz,y,hy,hne⟩ := f.pair
  have bound := b.bound P1.node.injective (f.fits_matches z) (f.fits hz)
    (f.fits_matches y) (f.fits hy) (f.independent hz hy hne)
  have ht := b.sum
  rw [card_univ, IRSProfile.card_index] at ht
  exact ⟨⟨b,b.b-197103,by omega,by omega, by omega⟩⟩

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
  smallL : Small b.a 215891 L
  smallM : Small b.b 215891 M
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
end FS16Aster71
end
end

/- AsterSplit71 -/
section
/-! The true power-series defect factors into a common hit locator and a
short multiplier. At a miss the complementary linear combination is
proportional to the denominator row of the interpolation basis. -/

set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FS16Aster71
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

theorem heightM : l.M.natDegree + b.d ≤ 18788 := by
  have := b.rightSize
  rcases l.smallM with h|h
  · rw [h,natDegree_zero,zero_add]
    exact b.range
  omega

theorem heightL : l.L.natDegree ≤ 18788 + b.d := by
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
end FS16Aster71
end
end

/- AsterFrame71 -/
section
/-! Transport of order bases under coefficient embeddings and translation.
The zero set of a denominator may be removed without losing the interpolation
identity at any retained site. -/
set_option maxHeartbeats 850000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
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

end FS16Aster71
end
end

/- AsterResidual71 -/
section
/-! Reduction of the interpolation pair at sites whose denominators vanish
identically on the prime. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FS16Aster71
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
end FS16Aster71
end
end

end
